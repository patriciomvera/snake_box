import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s29841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 532529) (lf 864793394579767354) (lf 532529) (lf 532529)) (node (lf 123709085556937) (lf 1071971069651173384) (lf 123709085556937) (lf 123709085556937)) (lf 132507192074449)) (node (node (lf 10403029131) (lf 123158389325854) (lf 10403029131) (lf 10403029131)) (node (lf 105015911276715) (lf 9298077847537477845046) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 140750105313300) (lf 761883) (lf 761883)) (lf 66528306077753)) (node (node (lf 12282159239) (lf 1080971125435793466) (lf 12282159239) (lf 12282159239)) (node (lf 869299194305052832) (lf 8855365002464456196160) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906709733) (lf 1062963872409681958) (lf 15906709733) (lf 15906709733)) (lf 17249018049)) (node (node (lf 15637733513) (lf 131952938975262) (lf 15637733513) (lf 15637733513)) (node (lf 8560262138234951729288) (lf 950362884863918092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 8707908141265799938108) (lf 15906726059) (lf 15906726059)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 8929061901273685835922) (lf 1008916279237279816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 7231970430594467725324) (lf 1744981) (lf 1744981)) (lf 9445818464106941382832)) (node (node (lf 11610988677) (lf 112161730093132) (lf 11610988677) (lf 11610988677)) (node (lf 173731159212093) (lf 7600923351756606799930) (lf 173731159212093) (lf 173731159212093)) (node (lf 6241820749) (lf 140749300826160) (lf 6241820749) (lf 6241820749)) (lf 8389615731)) (node (node (lf 12550627475) (lf 1080971125838446656) (lf 12550627475) (lf 12550627475)) (node (lf 46734412128261) (lf 9298077857433082495048) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 114361020907568) (lf 7449927719) (lf 7449927719)) (lf 3285391)) (node (node (lf 837764100167843978) (lf 1008908577555300382) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 950362887414054962) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 140753059315816) (lf 139104396091627) (lf 139104396091627)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407757334) (lf 1117015864433901664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974871) (lf 936838891976294414) (lf 974871) (lf 974871)) (lf 13724936101522781798484)) (node (node (lf 113259295359110) (lf 918834384642531382) (lf 113259295359110) (lf 113259295359110)) (node (lf 2072765) (lf 8855355991966666555450) (lf 2072765) (lf 2072765)) (node (lf 140752589619360) (lf 114362363936836) (lf 140752589619360) (lf 140752589619360)) (lf 14020088513050675347516)) (node (node (lf 1843361) (lf 954875284275494988) (lf 1843361) (lf 1843361)) (node (lf 8412670172895966150788) (lf 7822347340931912024140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 1062963873080770608) (lf 66528037642313) (lf 66528037642313)) (lf 3490065)) (node (node (lf 130304812916909) (lf 1080973869248479262) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 1099008065611399276) (lf 114912724033677) (lf 114912724033677)) (lf 9298240007368016167084) (lf 3457353))) (node (node (node (lf 13356032135) (lf 13087637534) (lf 13356032135) (lf 13356032135)) (node (lf 1405189058732695606) (lf 7600923349557583544374) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8120901717) (lf 1153025967741452302) (lf 8120901717) (lf 8120901717)) (lf 9298276040563618513108)) (node (node (lf 1812111379) (lf 864793387331960867) (lf 1812111379) (lf 1812111379)) (node (lf 12819325111) (lf 9298276008120105762874) (lf 12819325111) (lf 12819325111)) (node (lf 1892515) (lf 936856485638996004) (lf 1892515) (lf 1892515)) (lf 17249001663)) (node (node (lf 1417381) (lf 1135023667417153620) (lf 1417381) (lf 1417381)) (node (lf 12101532535098123534344) (lf 9298167932724164952142) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16712016101) (lf 114362363183160) (lf 16712016101) (lf 16712016101)) (lf 3260709)) (node (node (lf 7449600049) (lf 1135023662652096542) (lf 7449600049) (lf 7449600049)) (node (lf 114912858267791) (lf 936842190108573704) (lf 114912858267791) (lf 114912858267791)) (lf 16040943823) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 12953460909) (lf 1008908582655885370) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906966728) (lf 936826797213990924) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507191877809)) (node (node (lf 11476787339) (lf 136352529055774) (lf 11476787339) (lf 11476787339)) (node (lf 138001528610987) (lf 9298086854736732602422) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 140753058463764) (lf 1007643) (lf 1007643)) (lf 13872496543862660726840)) (node (node (lf 118757994446984) (lf 1135009371618508858) (lf 118757994446984) (lf 118757994446984)) (node (lf 1597507) (lf 8855392024062220468288) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 936845490925207594) (lf 16443613413) (lf 16443613413)) (lf 141304224751857)) (node (node (lf 15637815433) (lf 864791188308672542) (lf 15637815433) (lf 15637815433)) (node (lf 5302231115) (lf 116012436537358) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 1153052359107919932) (lf 16846250155) (lf 16846250155)) (lf 3211577))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 16443220133) (lf 954875282731991116) (lf 16443220133) (lf 16443220133)) (node (lf 134704738771141) (lf 9002857861673805905932) (lf 134704738771141) (lf 134704738771141)) (lf 111830139851395719213236274)) (node (node (lf 918828891447050372) (lf 123156846370912) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12685107373) (lf 9150449853951027707962) (lf 12685107373) (lf 12685107373)) (node (lf 778319) (lf 134151156957240) (lf 778319) (lf 778319)) (lf 2072827)) (node (node (lf 12684894349) (lf 1135014321366990912) (lf 12684894349) (lf 12684894349)) (node (lf 117111747322053) (lf 9150512912042392404040) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 936852088397725744) (lf 15638257863) (lf 15638257863)) (lf 3514795)) (node (node (lf 1053944578863022218) (lf 900825483422728222) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124504285601153092) (lf 1071972722408276028) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307900154029) (lf 140753461969006) (lf 130307900154029) (lf 130307900154029)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 100617327796375) (lf 1135043457082949752) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023641) (lf 936842190511226894) (lf 2023641) (lf 2023641)) (lf 16712114419)) (node (node (lf 1006739465) (lf 954870335600754742) (lf 1006739465) (lf 1006739465)) (node (lf 4362592315) (lf 8855364999165921312826) (lf 4362592315) (lf 4362592315)) (node (lf 876647) (lf 130855843659886) (lf 876647) (lf 876647)) (lf 141304224768237)) (node (node (lf 319523) (lf 1117004870861127756) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 8855392030659290234956) (lf 13893181639) (lf 13893181639)) (node (lf 13282196226605860044872) (lf 8707908134668730171440) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3277077)) (node (node (lf 8707709976289488486564) (lf 954875276826345502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936861435992506508) (lf 936825697433911304) (lf 936861435992506508) (lf 936861435992506508)) (lf 9298240007367613317292) (lf 3391821))) (node (node (node (lf 1188989884648439812) (lf 102259078152222) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 34638710399019) (lf 9150449851752004452406) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 1071971070053826574) (lf 15101272277) (lf 15101272277)) (lf 8121147447)) (node (node (lf 151734014066692) (lf 900822190994817082) (lf 151734014066692) (lf 151734014066692)) (node (lf 35738356260913) (lf 8265042170506912530496) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990851) (lf 1153052357497307172) (lf 1990851) (lf 1990851)) (lf 16577847487)) (node (node (lf 11611185285) (lf 1135030264486920288) (lf 11611185285) (lf 11611185285)) (node (lf 110514274869385) (lf 9150593983432754987092) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145161) (lf 140753326932024) (lf 16175145161) (lf 16175145161)) (lf 3211559)) (node (node (lf 7449436199) (lf 1117024657037197342) (lf 7449436199) (lf 7449436199)) (node (lf 131405532684431) (lf 114358336552968) (lf 131405532684431) (lf 131405532684431)) (lf 62129856946281) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 900825490133680192) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670280) (lf 936839991353720844) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507057660081)) (node (node (lf 7453250302387237781643) (lf 107214598930486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150620029082) (lf 8855446061760190873654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728667) (lf 855775199403425830) (lf 1728667) (lf 1728667)) (lf 141303956185305)) (node (node (lf 1269787) (lf 918839888039215168) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 9150593972437638709312) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 8707709972986590625834) (lf 16443547813) (lf 16443547813)) (lf 9482761497348356702400)) (node (node (lf 127554490237064) (lf 1008906378532012062) (lf 127554490237064) (lf 127554490237064)) (node (lf 15772262603) (lf 116011228725310) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 1062963874020294718) (lf 68727060930667) (lf 68727060930667)) (lf 3391803))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 16376021156) (lf 954876382243618894) (lf 16376021156) (lf 16376021156)) (node (lf 134154714497220) (lf 1062963870664851468) (lf 134154714497220) (lf 134154714497220)) (lf 16846315699)) (node (node (lf 122887) (lf 138551552737404) (lf 122887) (lf 122887)) (node (lf 12953559213) (lf 7822320309438543102010) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 1062952876890751036) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2056435)) (node (node (lf 12617728140) (lf 1008916278633300040) (lf 12617728140) (lf 12617728140)) (node (lf 117111478853765) (lf 9150539933640156676168) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 936853187909369904) (lf 16577781927) (lf 16577781927)) (lf 3293449)) (node (node (lf 130304007577771) (lf 1008911876090232862) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285601103884) (lf 140750105600060) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 139104396091597) (lf 3227973))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 855784546461073558) (lf 7600896327959819272246) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728663) (lf 1153018271159943182) (lf 1728663) (lf 1728663)) (lf 139104933028053)) (node (node (lf 1225005487863463944) (lf 1080963977066709046) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 4362592287) (lf 8855392020763685584954) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 6936741473815424745508) (lf 1892581) (lf 1892581)) (lf 1153060609606975724)) (node (node (lf 1368227) (lf 1008919579315667022) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 9150593979034708475980) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 936852088531943474) (lf 16175145191) (lf 16175145191)) (lf 3408159)) (node (node (lf 3288686631) (lf 1135019264605519902) (lf 3288686631) (lf 3288686631)) (node (lf 1695823) (lf 114358336258056) (lf 1695823) (lf 1695823)) (lf 7584211023) (lf 3457359))) (node (node (node (lf 1122437) (lf 109955994902558) (lf 1122437) (lf 1122437)) (node (lf 34638576115755) (lf 8265042165009354391606) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 846767993437601812) (lf 15101272265) (lf 15101272265)) (lf 16712130743)) (node (node (lf 1237015) (lf 918841538850160698) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702576) (lf 7600977398250670227520) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 936845490656772134) (lf 7047258181) (lf 7047258181)) (lf 140753999085758)) (node (node (lf 12282290311) (lf 1135043458626453624) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 9298276022413756923988) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 936856487249608764) (lf 7449976939) (lf 7449976939)) (lf 3309867)) (node (node (lf 4228177935) (lf 864791195556511798) (lf 4228177935) (lf 4228177935)) (node (lf 1071971074416623758) (lf 8781496930589865377800) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13577312605488510992432) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 1008911881190768704) (lf 12282388627) (lf 12282388627)) (node (lf 1745107) (lf 936845488911941644) (lf 1745107) (lf 1745107)) (lf 141303419117745)) (node (node (lf 1207006482449645572) (lf 105564659515427) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 68723839311931) (lf 9298239977124063477814) (lf 68723839311931) (lf 68723839311931)) (node (lf 137453047988378) (lf 1071950180540858410) (lf 137453047988378) (lf 137453047988378)) (lf 1121531563521933528)) (node (node (lf 3959644179) (lf 954870336271843392) (lf 3959644179) (lf 3959644179)) (node (lf 46734412161093) (lf 9298276011418640646208) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1153025969620500522) (lf 7449944167) (lf 7449944167)) (lf 3219847)) (node (node (lf 10994736881380117200906) (lf 864793387331960862) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772246155) (lf 950362886877184042) (lf 15772246155) (lf 15772246155)) (node (lf 13429788193594314408036) (lf 140751448604740) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244349))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 65424767508531) (lf 1008922876307046484) (lf 65424767508531) (lf 65424767508531)) (node (lf 680007) (lf 87970460139534) (lf 680007) (lf 680007)) (lf 68727597867093)) (node (node (lf 2080497675) (lf 878307492667850806) (lf 2080497675) (lf 2080497675)) (node (lf 139101174472877) (lf 9298059835337991585850) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345441441) (lf 1044939577892864062) (lf 141302345441441) (lf 141302345441441)) (lf 16846250171)) (node (node (lf 10551960982613777399822) (lf 1117002671837872200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172896167502018) (lf 9298167929425630068808) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642343) (lf 9002866888664269963312) (lf 66528037642343) (lf 66528037642343)) (lf 3293453)) (node (node (lf 103915728511141) (lf 918844280247222302) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 129756533751916) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590573) (lf 3211591))) (node (node (node (lf 10134610055) (lf 136352529055779) (lf 10134610055) (lf 10134610055)) (node (lf 1107989974220062870) (lf 9150422830154240180278) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108004269683425430) (lf 936852086116024334) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16712114389)) (node (node (lf 149536802717704) (lf 1116992771199623222) (lf 149536802717704) (lf 149536802717704)) (node (lf 4228309023) (lf 9150593969139103825978) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 8707709969688055742500) (lf 1876131) (lf 1876131)) (lf 1153060609204256956)) (node (node (lf 160535408844834) (lf 1080980471888609364) (lf 160535408844834) (lf 160535408844834)) (node (lf 57729259970569) (lf 9298276018015710412876) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 1153025970157371442) (lf 136905372803301) (lf 136905372803301)) (lf 3522847)) (node (node (lf 4228259879) (lf 1135020364117164062) (lf 4228259879) (lf 4228259879)) (node (lf 12322920488879339913230) (lf 936838891573641224) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 132507192090831) (lf 3391829))) (node (node (node (lf 1006739467) (lf 112163272884254) (lf 1006739467) (lf 1006739467)) (node (lf 105016045559987) (lf 7822338321638029361206) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777865) (lf 13959102484) (lf 1777865) (lf 1777865)) (lf 2023607)) (node (node (lf 1237139) (lf 954870335869190202) (lf 1237139) (lf 1237139)) (node (lf 141300197744817) (lf 9150503900445091135552) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693605) (lf 8707709970787567370278) (lf 7315693605) (lf 7315693605)) (lf 17249050849)) (node (node (lf 11208532105) (lf 109962706092062) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035209) (lf 9298276037806919712880) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 1062963873886076988) (lf 7449960491) (lf 7449960491)) (lf 3162419)) (node (node (lf 11142112670088564097038) (lf 1008906383632629814) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 132505178595533) (lf 936856483759947784) (lf 132505178595533) (lf 132505178595533)) (lf 132507192107241) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 7583834161) (lf 900822191598796858) (lf 7583834161) (lf 7583834161)) (node (lf 132505178579145) (lf 1098992667415445512) (lf 132505178579145) (lf 132505178579145)) (lf 132507192074417)) (node (node (lf 11476770955) (lf 131952334995486) (lf 11476770955) (lf 11476770955)) (node (lf 105015911276699) (lf 7822347328837284118582) (lf 105015911276699) (lf 105015911276699)) (node (lf 680011) (lf 114362363183124) (lf 680011) (lf 680011)) (lf 13872496543863466164312)) (node (node (lf 10805764233) (lf 1116994970222805027) (lf 10805764233) (lf 10805764233)) (node (lf 1153027620231151792) (lf 9150512907644345892928) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443580645) (lf 140751448358950) (lf 16443580645) (lf 16443580645)) (lf 17248952545)) (node (node (lf 11879620745) (lf 136350985551902) (lf 11879620745) (lf 11879620745)) (node (lf 8560262142083443769480) (lf 140751649472524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 1153049060572987452) (lf 16846282987) (lf 16846282987)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685041829) (lf 1117002670294368328) (lf 12685041829) (lf 12685041829)) (node (lf 64327135043605) (lf 936852085981806604) (lf 64327135043605) (lf 64327135043605)) (lf 9445818463007429755056)) (node (node (lf 13758472325) (lf 112163273670732) (lf 13758472325) (lf 13758472325)) (node (lf 12953559227) (lf 7822284280641524072506) (lf 12953559227) (lf 12953559227)) (node (lf 8389369941) (lf 114361155977266) (lf 8389369941) (lf 8389369941)) (lf 8389615723)) (node (node (lf 12550627467) (lf 1116998271643877440) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 7822347338732888768584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1062946276330897456) (lf 6912794663) (lf 6912794663)) (lf 3293443)) (node (node (lf 1053944578930204834) (lf 1080966172666970142) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59929625468997) (lf 14161674296) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 1071986467645800556) (lf 132507057873069) (lf 132507057873069)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730988573316399126) (lf 1135030262943416416) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038938879508502) (lf 7010510423617259749390) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13724936103172250566740)) (node (node (lf 13825597578) (lf 918841538581725238) (lf 13825597578) (lf 13825597578)) (node (lf 16980091053) (lf 9150503897146556252218) (lf 16980091053) (lf 16980091053)) (node (lf 140752589553824) (lf 140750643003460) (lf 140752589553824) (lf 140752589553824)) (lf 14020088513050675216444)) (node (node (lf 15101075617) (lf 1008918477656555596) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 8265069198701746569292) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 1071971072335527984) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522833)) (node (node (lf 130304007577741) (lf 1117002666804314142) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 140753327775852) (lf 130306155323533) (lf 130306155323533)) (lf 8855504637150434525356) (lf 3490121))) (node (node (node (lf 7305658333200028598407) (lf 100066497314846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 171531867463734) (lf 7822284278442500816950) (lf 171531867463734) (lf 171531867463734)) (node (lf 6510288969) (lf 936856484162600974) (lf 6510288969) (lf 6510288969)) (lf 2023543)) (node (node (lf 3422724115) (lf 864793393975787578) (lf 3422724115) (lf 3422724115)) (node (lf 105565935583414) (lf 7527172407557188288576) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990891) (lf 1153029267752779812) (lf 1990891) (lf 1990891)) (lf 17248936127)) (node (node (lf 15369347237) (lf 1080987068958376032) (lf 15369347237) (lf 15369347237)) (node (lf 12101532535098123517960) (lf 9150666037728258162766) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638241481) (lf 140750642249784) (lf 15638241481) (lf 15638241481)) (lf 3309861)) (node (node (lf 7449485327) (lf 1080987063388209182) (lf 7449485327) (lf 7449485327)) (node (lf 131405666967695) (lf 936845488643506184) (lf 131405666967695) (lf 131405666967695)) (lf 16040911055) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 16174686381) (lf 1080966176693944378) (lf 16174686381) (lf 16174686381)) (node (lf 1008921229322191048) (lf 1152999579327774732) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507057856689)) (node (node (lf 13624270987) (lf 138549404860446) (lf 13624270987) (lf 13624270987)) (node (lf 138001260109995) (lf 8265096208204882935862) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 855774099891798052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13872496542763149099064)) (node (node (lf 14496825494) (lf 1135014320964337722) (lf 14496825494) (lf 14496825494)) (node (lf 565315) (lf 9150539929242110165056) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 9002803834970951778346) (lf 15906676933) (lf 15906676933)) (lf 141304224555201)) (node (node (lf 96768164659336) (lf 900819985864507422) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214667) (lf 140751649488910) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 1153055657642852412) (lf 15772246187) (lf 15772246187)) (lf 3277113))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (node (lf 12617924772) (lf 1008918478260535372) (lf 12617924772) (lf 12617924772)) (node (lf 1098997070630109380) (lf 1153024868095590412) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16577896691)) (node (node (lf 1171471) (lf 123158389948512) (lf 1171471) (lf 1171471)) (node (lf 1548475) (lf 9298023806540972556346) (lf 1548475) (lf 1548475)) (node (lf 778271) (lf 17181179960) (lf 778271) (lf 778271)) (lf 16980599027)) (node (node (lf 10738679948) (lf 918844288233209928) (lf 10738679948) (lf 10738679948)) (node (lf 125907840344261) (lf 9298086864632337252424) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 8707709976285125509168) (lf 15638257831) (lf 15638257831)) (lf 3178761)) (node (node (lf 97318390292645) (lf 918839882200645662) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052438445024641036) (lf 1098994320172548156) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091621) (lf 140753864622196) (lf 139104396091621) (lf 139104396091621)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 135801968418983) (lf 7084387493895012302902) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777815) (lf 7010555459613533536270) (lf 1777815) (lf 1777815)) (lf 16980549875)) (node (node (lf 3288457229) (lf 1008906383028650038) (lf 3288457229) (lf 3288457229)) (node (lf 35738356244511) (lf 9150512904345811009594) (lf 35738356244511) (lf 35738356244511)) (node (lf 942187) (lf 134154378543220) (lf 942187) (lf 942187)) (lf 139105067245805)) (node (node (lf 352291) (lf 1135019267223158860) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 9150539935839179931724) (lf 15503794375) (lf 15503794375)) (node (lf 13282196226605860028488) (lf 8781713125362212110384) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3293461)) (node (node (lf 8707709976289488486540) (lf 1008918473160097822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697804) (lf 1152998479547695112) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1957999) (lf 3457357))) (node (node (node (lf 1122439) (lf 107214866432030) (lf 1122439) (lf 1122439)) (node (lf 33539064487979) (lf 9298023804341949300790) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 140751448162318) (lf 14564368585) (lf 14564368585)) (lf 16712130803)) (node (node (lf 151738241949714) (lf 900827140340645946) (lf 151738241949714) (lf 151738241949714)) (node (lf 35738356228145) (lf 8855337980866691924032) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 6936741474914936373286) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 140754267586798)) (node (node (lf 15369347237) (lf 1117024659922944112) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035271) (lf 9298167936022699835476) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016073) (lf 936853188714676284) (lf 16712016073) (lf 16712016073)) (lf 3162411)) (node (node (lf 4228210703) (lf 1135039055815114782) (lf 4228210703) (lf 4228210703)) (node (lf 1071971074416656582) (lf 7231970428395444469768) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 62129856946225) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 11289668611578869858322) (lf 918839888643194944) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080987069898653896) (lf 1153012773467504652) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 141303419314385)) (node (node (lf 1155085) (lf 102266124582947) (lf 1155085) (lf 1155085)) (node (lf 9224227824150619963546) (lf 9150593966940080570422) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056395) (lf 114360350670886) (lf 2056395) (lf 2056395)) (lf 9445854497302812360920)) (node (node (lf 2080595987) (lf 918841539252813888) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 9298167925027583557696) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 8781496949281563050026) (lf 15369543845) (lf 15369543845)) (lf 3162371)) (node (node (lf 127555161325704) (lf 1080963973643681822) (lf 127555161325704) (lf 127555161325704)) (node (lf 13758980235) (lf 14161674400) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662989) (lf 140751448555582) (lf 62129722662989) (lf 62129722662989)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 3228021) (lf 2483200005) (lf 2483200005)) (node (lf 16376103076) (lf 1008919577772163150) (lf 16376103076) (lf 16376103076)) (node (lf 729159) (lf 1071971069919608844) (lf 729159) (lf 729159)) (lf 9224480056519836713138)) (node (node (lf 253967) (lf 837769597188259894) (lf 253967) (lf 253967)) (node (lf 1581245) (lf 8265042167208377647162) (lf 1581245) (lf 1581245)) (node (lf 193520556818524) (lf 140750106132540) (lf 193520556818524) (lf 193520556818524)) (lf 2056427)) (node (node (lf 12617777292) (lf 1008916280780783688) (lf 12617777292) (lf 12617777292)) (node (lf 125908377247941) (lf 9298113886230101524552) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 8560145030894435418160) (lf 15503777959) (lf 15503777959)) (lf 3326217)) (node (node (lf 95119232770189) (lf 1080969471201902622) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 116012436930622) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091565) (lf 3260741))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 1107989974220161190) (lf 7822257256844736544822) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023623) (lf 7010564466812788293646) (lf 2023623) (lf 2023623)) (lf 16980582645)) (node (node (lf 149534520999944) (lf 1080963973643788342) (lf 149534520999944) (lf 149534520999944)) (node (lf 4228341815) (lf 9150539925943575281722) (lf 4228341815) (lf 4228341815)) (node (lf 1925349) (lf 936845490522554404) (lf 1925349) (lf 1925349)) (lf 1153060609606975676)) (node (node (lf 1400995) (lf 1117005970372755534) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 9298167931624653324364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 8707709977384637136946) (lf 136904835915977) (lf 136904835915977)) (lf 3440927)) (node (node (lf 4228259883) (lf 1008919572671741982) (lf 4228259883) (lf 4228259883)) (node (lf 12322920488879339946054) (lf 855771899257929736) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 7449927759) (lf 3490127))) (node (node (node (lf 13490004101) (lf 109962102112286) (lf 13490004101) (lf 13490004101)) (node (lf 94905178124558541550665754) (lf 8855337975369133785142) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950553) (lf 855780690384781332) (lf 16711950553) (lf 16711950553)) (lf 2023667)) (node (node (lf 2080563219) (lf 927843788759089210) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047669808) (lf 7822338327135587500096) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 8707655927592038826022) (lf 7047258149) (lf 7047258149)) (lf 137455464202430)) (node (node (lf 15503646887) (lf 100067101294622) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906181) (lf 9150666047623862812768) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255283307) (lf 8707746011679214305340) (lf 8255283307) (lf 8255283307)) (lf 3359023)) (node (node (lf 7449600039) (lf 918834391085056054) (lf 7449600039) (lf 7449600039)) (node (lf 1071970524325265550) (lf 1153024867827154952) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1657386792662171696) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 16308953267) (lf 1080969475228827712) (lf 16308953267) (lf 16308953267)) (node (lf 1728707) (lf 1153018271025725452) (lf 1728707) (lf 1728707)) (lf 9445818464107210014928)) (node (node (lf 11610988683) (lf 105564660326464) (lf 11610988683) (lf 11610988683)) (node (lf 173727132655674) (lf 9298276005921082507318) (lf 173727132655674) (lf 173727132655674)) (node (lf 6510321749) (lf 96767761121328) (lf 6510321749) (lf 6510321749)) (lf 1153058410315186392)) (node (node (lf 1269907) (lf 1008911880586788928) (lf 1269907) (lf 1269907)) (node (lf 55531042054213) (lf 7600977402648716738632) (lf 55531042054213) (lf 55531042054213)) (node (lf 7986815079) (lf 936856486041649194) (lf 7986815079) (lf 7986815079)) (lf 3227907)) (node (node (lf 129205167038635) (lf 900822184887795742) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 116012436815920) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144652) (lf 1153049061109858372) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3277117))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 34638441930791) (lf 1117009267364134996) (lf 34638441930791) (lf 34638441930791)) (node (lf 679959) (lf 855771899660582926) (lf 679959) (lf 679959)) (lf 66528306045013)) (node (node (lf 5301854223) (lf 900819991971561526) (lf 5301854223) (lf 5301854223)) (node (lf 16980123837) (lf 7600977394952135344186) (lf 16980123837) (lf 16980123837)) (node (lf 141302345375905) (lf 1062953976402378814) (lf 141302345375905) (lf 141302345375905)) (lf 2072701)) (node (node (lf 10551960982613777367054) (lf 1135017068199903304) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7822338331541218279556) (lf 9150666034429723279432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243913) (lf 936856486444302384) (lf 62129454243913) (lf 62129454243913)) (lf 3375377)) (node (node (lf 97318390243469) (lf 927851479636181022) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 17181573203) (lf 112713566560397) (lf 112713566560397)) (lf 130307497500845) (lf 3375433))) (node (node (node (lf 11208351879) (lf 11543011358) (lf 11208351879) (lf 11208351879)) (node (lf 9076653868811560468630) (lf 9297996782744185028662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 8707709957593427836942) (lf 1777753) (lf 1777753)) (lf 16980549861)) (node (node (lf 149536802701320) (lf 1116999922186387510) (lf 149536802701320) (lf 149536802701320)) (node (lf 106115691405495) (lf 9298167921729048674362) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 8781496945983028166692) (lf 1925351) (lf 1925351)) (lf 17249034487)) (node (node (lf 1315106069256880132) (lf 1117009266760155220) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12101532535098123534404) (lf 9150539936938691559502) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789388489) (lf 114361826246712) (lf 132506789388489) (lf 132506789388489)) (lf 3178789)) (node (node (lf 3288653839) (lf 1008922871206674462) (lf 3288653839) (lf 3288653839)) (node (lf 131405666967755) (lf 6936723444023752441864) (lf 131405666967755) (lf 131405666967755)) (lf 16175194343) (lf 3424597))) (node (node (node (lf 2885787659) (lf 113262784528414) (lf 2885787659) (lf 2885787659)) (node (lf 105016045559979) (lf 8265060179407863906358) (lf 105016045559979) (lf 105016045559979)) (node (lf 2040025) (lf 882808885621522452) (lf 2040025) (lf 2040025)) (lf 16577781943)) (node (node (lf 1237127) (lf 1008908582051905594) (lf 1237127) (lf 1237127)) (node (lf 141300197744801) (lf 9298077853035035983936) (lf 141300197744801) (lf 141300197744801)) (node (lf 7852564549) (lf 8781496947082539794470) (lf 7852564549) (lf 7852564549)) (lf 17249050817)) (node (node (lf 15637733541) (lf 112161729380382) (lf 15637733541) (lf 15637733541)) (node (lf 8560262142083443769540) (lf 950362884595482632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 1071971073140834364) (lf 16040960235) (lf 16040960235)) (lf 3195187)) (node (node (lf 11142328850567661961230) (lf 1080963977670688822) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 123709085573321) (lf 1153029265873731592) (lf 123709085573321) (lf 123709085573321)) (lf 141303419363565) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3309923) (lf 155659) (lf 155659)) (node (lf 925745) (lf 927843789363068986) (lf 925745) (lf 925745)) (node (lf 132506252353741) (lf 140751448113160) (lf 132506252353741) (lf 132506252353741)) (lf 141303419363537)) (node (node (lf 13624254603) (lf 131954482479134) (lf 13624254603) (lf 13624254603)) (node (lf 138001528610995) (lf 8855364996966898057270) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007691) (lf 129756331606036) (lf 1007691) (lf 1007691)) (lf 13872496543863466164280)) (node (node (lf 14563942537) (lf 1116994970222878778) (lf 14563942537) (lf 14563942537)) (node (lf 1153027620231151776) (lf 9298086860234290741312) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638241477) (lf 8781713119864653971494) (lf 15638241477) (lf 15638241477)) (lf 17248952513)) (node (node (lf 15637815461) (lf 138550008840222) (lf 15637815461) (lf 15637815461)) (node (lf 8560262142083443753096) (lf 950356287928270862) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 8781713131959281877052) (lf 16040943819) (lf 16040943819)) (lf 3506487))) (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (node (lf 16443220147) (lf 1135017068803883080) (lf 16443220147) (lf 16443220147)) (node (lf 102762974726248130400632900) (lf 8707709956493916209164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1990771)) (node (node (lf 112711552835717) (lf 116559776604244) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115557187757) (lf 8265006138411358617658) (lf 106115557187757) (lf 106115557187757)) (node (lf 8389369933) (lf 103364830920760) (lf 8389369933) (lf 8389369933)) (lf 8389615675)) (node (node (lf 10805797005) (lf 1116999922857476160) (lf 10805797005) (lf 10805797005)) (node (lf 97926681115941660810297348) (lf 8265069196502723313736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 140749299974192) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 1053936882281627786) (lf 1116994970222805022) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 51132458639373) (lf 116012436914236) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639757) (lf 1099008065410072684) (lf 139104127639757) (lf 139104127639757)) (lf 3473729))) (node (node (node (lf 882795696314450053) (lf 3539321) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 105015642841255) (lf 1117024660526923888) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 936839991487938574) (lf 1777875) (lf 1777875)) (lf 139104933028083)) (node (node (lf 13825597574) (lf 927848737836482614) (lf 13825597574) (lf 13825597574)) (node (lf 1564735) (lf 9298077849736501100602) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 127557308776552) (lf 843877) (lf 843877)) (lf 14020088513050138345532)) (node (node (lf 15101075617) (lf 1008918479804039244) (lf 15101075617) (lf 15101075617)) (node (lf 5302198343) (lf 8855365009061525962828) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040712) (lf 1098992670099800112) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178773)) (node (node (lf 130303739076749) (lf 1135017065582231582) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 140753864646772) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007368015970476) (lf 3293515))) (node (node (node (lf 1122313) (lf 107214597963806) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 8265006136212335362102) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 1044949472289554446) (lf 8120967257) (lf 8120967257)) (lf 8121147507)) (node (node (lf 12013723795) (lf 864793387533336634) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 7600959383852160712768) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1062963872275464228) (lf 1925315) (lf 1925315)) (lf 16846348479)) (node (node (lf 1351813) (lf 1117015863829921888) (lf 1351813) (lf 1351813)) (node (lf 114912455614661) (lf 9298276019115222040654) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 129756331606072) (lf 136905372803273) (lf 136905372803273)) (lf 3326245)) (node (node (lf 4228210727) (lf 1117015860944044062) (lf 4228210727) (lf 4228210727)) (node (lf 113813078204559) (lf 1153018270757289992) (lf 113813078204559) (lf 113813078204559)) (lf 1080995317913796814) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (node (lf 16174817457) (lf 1116994973712973882) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360118984) (lf 114359947853836) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 141303419347153)) (node (node (lf 11476885643) (lf 138551552344094) (lf 11476885643) (lf 11476885643)) (node (lf 7010609527555859234970) (lf 8855392018564662329398) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728715) (lf 114360216453156) (lf 1728715) (lf 1728715)) (lf 141303956283625)) (node (node (lf 14496743560) (lf 900825489529700416) (lf 14496743560) (lf 14496743560)) (node (lf 581699) (lf 9298113881832055013440) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1153019372550635562) (lf 15906676901) (lf 15906676901)) (lf 141303956250849)) (node (node (lf 127555161342116) (lf 918834384642424862) (lf 127555161342116) (lf 127555161342116)) (node (lf 99740291179273090748661770) (lf 116011093688340) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 936856487383826494) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309881))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1409392645) (lf 1409392645)) (node (lf 134153036513444) (lf 1117004869317623884) (lf 134153036513444) (lf 134153036513444)) (node (lf 118761551708356) (lf 936853185493450764) (lf 118761551708356) (lf 118761551708356)) (lf 16846332147)) (node (node (lf 2080497675) (lf 131954482970736) (lf 2080497675) (lf 2080497675)) (node (lf 12685107373) (lf 7527172404258653405242) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 855787294031331388) (lf 1843297) (lf 1843297)) (lf 16980599019)) (node (node (lf 12617777306) (lf 927851485340483656) (lf 12617777306) (lf 12617777306)) (node (lf 112713432342661) (lf 8265096218100487585864) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 1153024870511509552) (lf 16040911047) (lf 16040911047)) (lf 3211529)) (node (node (lf 103915728511147) (lf 927847081589604382) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 140750105501756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057823949) (lf 1153055660595642472) (lf 132507057823949) (lf 132507057823949)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 105015642742935) (lf 7379535399074901999670) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 936845489046159374) (lf 1728711) (lf 1728711)) (lf 16443662549)) (node (node (lf 3288457225) (lf 1008913531129298998) (lf 3288457225) (lf 3288457225)) (node (lf 4362592311) (lf 9298086856935755857978) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 17181573280) (lf 942147) (lf 942147)) (lf 139105067245757)) (node (node (lf 417827) (lf 1135019269370642508) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 9298113888429124780108) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803303) (lf 9003074054247129382960) (lf 136905372803303) (lf 136905372803303)) (lf 3326229)) (node (node (lf 8707709974640019669132) (lf 1080976068271767582) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 936826796945555464) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584211051) (lf 3359055))) (node (node (node (lf 13490004103) (lf 105564055535646) (lf 13490004103) (lf 13490004103)) (node (lf 33539064422427) (lf 7600959378354602573878) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 8781713106670514438158) (lf 16711885013) (lf 16711885013)) (lf 2040055)) (node (node (lf 1243039678052057092) (lf 918836583665713187) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738222010417) (lf 9150485886046581620800) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315726437) (lf 8707628905994274553894) (lf 7315726437) (lf 7315726437)) (lf 140754267586750)) (node (node (lf 1368103) (lf 1117024662070427760) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 9150666041026793046100) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150666052579048063176) (lf 8707718990081450033212) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195179)) (node (node (lf 7449600043) (lf 1135043453861691422) (lf 7449600043) (lf 7449600043)) (node (lf 936862535504150670) (lf 936852085713371144) (lf 936862535504150670) (lf 936862535504150670)) (lf 62129856913457) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 11289920813158002606098) (lf 927847087897952320) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 696403) (lf 6936741460621285212172) (lf 696403) (lf 696403)) (lf 141303419314353)) (node (node (lf 5167489035) (lf 102266124656698) (lf 5167489035) (lf 5167489035)) (node (lf 9224218816401005428890) (lf 9298167919530025418806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1663131) (lf 855777398426681386) (lf 1663131) (lf 1663131)) (lf 1153058410315284712)) (node (node (lf 2080595979) (lf 927848738507571264) (lf 2080595979) (lf 2080595979)) (node (lf 1663171) (lf 9150666030031676768320) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 1153024870108856362) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3187075)) (node (node (lf 1400875) (lf 1116992771199516702) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 950362886474530852) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930637) (lf 1044949475913433156) (lf 68727060930637) (lf 68727060930637)) (lf 3178813))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 1117005968829251662) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 140751448145932) (lf 974937) (lf 974937)) (lf 2007157)) (node (node (lf 5301854223) (lf 878304194132918326) (lf 5301854223) (lf 5301854223)) (node (lf 16980123837) (lf 8855337977568157040698) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818520) (lf 882809991307231294) (lf 193520556818520) (lf 193520556818520)) (lf 2056379)) (node (node (lf 10551960965571011592206) (lf 1080973872671359048) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 8855446071655795523656) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 8707718983484380266544) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178765)) (node (node (lf 130303739125925) (lf 1116998268757737502) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 1062965523287736382) (lf 130306155323595) (lf 130306155323595)) (lf 132507057627309) (lf 3293509))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 1107989974220161174) (lf 8264979114614571089974) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1630359) (lf 855761998687174670) (lf 1630359) (lf 1630359)) (lf 136905641205973)) (node (node (lf 1225005487863463944) (lf 1080971125167358006) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 34638576148511) (lf 9298113878533520130106) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 7231970443788607258660) (lf 1990885) (lf 1990885)) (lf 1153060609606910140)) (node (node (lf 1466531) (lf 1135020368882270286) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 9150666036628746534988) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 1153024870645727282) (lf 16712016103) (lf 16712016103)) (lf 3473695)) (node (node (lf 3288686607) (lf 1080977167783411742) (lf 3288686607) (lf 3288686607)) (node (lf 12322848423038629232654) (lf 114359947821064) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 13503521126143666995278) (lf 3539279))) (node (node (node (lf 1646729) (lf 109955995164702) (lf 1646729) (lf 1646729)) (node (lf 94905178124558541550600218) (lf 9150485880549023481910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843417) (lf 114361020842004) (lf 1843417) (lf 1843417)) (lf 16577880247)) (node (node (lf 2080563207) (lf 927848738104918074) (lf 2080563207) (lf 2080563207)) (node (lf 1441187618913452080) (lf 8265060184905422045248) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852630117) (lf 9002803832771928522790) (lf 7852630117) (lf 7852630117)) (lf 17249050873)) (node (node (lf 1035927981061849222) (lf 102266124582942) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 9298240000213807661152) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 1153029269363392572) (lf 7315742795) (lf 7315742795)) (lf 3457327)) (node (node (lf 7449403407) (lf 927841590339813430) (lf 7449403407) (lf 7449403407)) (node (lf 114912858317001) (lf 936853185225015304) (lf 114912858317001) (lf 114912858317001)) (lf 1657386792662138928) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 12550824083) (lf 1116998272247857216) (lf 12550824083) (lf 12550824083)) (node (lf 1990867) (lf 6936777489418304241676) (lf 1990867) (lf 1990867)) (lf 9445818464107210014896)) (node (node (lf 13758472331) (lf 105564659540032) (lf 13758472331) (lf 13758472331)) (node (lf 1423205656265465914) (lf 7379562422871689527354) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321741) (lf 855780696961564720) (lf 6510321741) (lf 6510321741)) (lf 1153058410180968664)) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 46734143692805) (lf 8265060189303468556360) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274567) (lf 140751448391722) (lf 7047274567) (lf 7047274567)) (lf 3252619)) (node (node (lf 129204227498123) (lf 918836583665713182) (lf 129204227498123) (lf 129204227498123)) (node (lf 1679437) (lf 1062965522348212272) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 1062977069367787624) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407855638) (lf 1135023665873649748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974919) (lf 114359947870222) (lf 974919) (lf 974919)) (lf 68727329300565)) (node (node (lf 9597698182) (lf 918834384642424867) (lf 9597698182) (lf 9597698182)) (node (lf 1548461) (lf 7822338323837052616762) (lf 1548461) (lf 1548461)) (node (lf 140752589619408) (lf 1071961175657136190) (lf 140752589619408) (lf 140752589619408)) (lf 68727329366077)) (node (node (lf 86441664369572064459407374) (lf 1135017070347386952) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 9298239987019668127816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1153029268558086192) (lf 66528037642341) (lf 66528037642341)) (lf 3440913)) (node (node (lf 130304007577765) (lf 954873077803057182) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 17181597904) (lf 130305886871693) (lf 130305886871693)) (lf 139104127393965) (lf 3408201))) (node (node (node (lf 13355835527) (lf 11544059934) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023607) (lf 7379562420672666271798) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288981) (lf 1153024868229808142) (lf 6510288981) (lf 6510288981)) (lf 16980549845)) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 12953575611) (lf 9150666026733141884986) (lf 12953575611) (lf 12953575611)) (node (lf 1990887) (lf 1153024869706203172) (lf 1990887) (lf 1990887)) (lf 17249034479)) (node (node (lf 1315106069256880132) (lf 1117009268907638868) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12101460469257547055112) (lf 9298113889528636407886) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175145189) (lf 1062952873400696888) (lf 16175145189) (lf 16175145189)) (lf 3195173)) (node (node (lf 7449485351) (lf 1080980466318344222) (lf 7449485351) (lf 7449485351)) (node (lf 114912858300559) (lf 936839991085285384) (lf 114912858300559) (lf 114912858300559)) (lf 132507192058063) (lf 3473749))) (node (node (node (lf 2885804043) (lf 116561319460894) (lf 2885804043) (lf 2885804043)) (node (lf 138001528627387) (lf 8855355989767643299894) (lf 138001528627387) (lf 138001528627387)) (node (lf 761931) (lf 1062952873400696852) (lf 761931) (lf 761931)) (lf 2039929)) (node (node (lf 1499287) (lf 1008913531397734458) (lf 1499287) (lf 1499287)) (node (lf 141300197728433) (lf 7822347334334842257472) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564517) (lf 1153024869840420902) (lf 7852564517) (lf 7852564517)) (lf 17249018097)) (node (node (lf 11879637129) (lf 116559775957022) (lf 11879637129) (lf 11879637129)) (node (lf 7969930299079227113608) (lf 116012436488200) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 1098992670905106492) (lf 16846266603) (lf 16846266603)) (lf 3227955)) (node (node (lf 11142328850567661928462) (lf 1116992774689718326) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 132505178595529) (lf 1044949471886901256) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107217) (lf 3539297))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583834161) (lf 954865387127341114) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353737) (lf 1153051256106614792) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363505)) (node (node (lf 10403045515) (lf 136350381572126) (lf 10403045515) (lf 10403045515)) (node (lf 105015911211163) (lf 9150512902146787754038) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 17181573140) (lf 614427) (lf 614427)) (lf 13872496543863466033208)) (node (node (lf 10738647176) (lf 1116999922454822970) (lf 10738647176) (lf 10738647176)) (node (lf 1153027620096835744) (lf 8265096213702441074752) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15638241445) (lf 7231916403891613597738) (lf 15638241445) (lf 15638241445)) (lf 17248821441)) (node (node (lf 15637717129) (lf 837769590141796382) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 950363984509779982) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1153051259596275772) (lf 16040943787) (lf 16040943787)) (lf 3178809))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 16443138213) (lf 927853684967718988) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632852) (lf 8781496932788888633356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679219)) (node (node (lf 13758734477) (lf 116561320181844) (lf 13758734477) (lf 13758734477)) (node (lf 12953559227) (lf 8855301948771138011194) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 104464342564920) (lf 794719) (lf 794719)) (lf 8255266875)) (node (node (lf 12684845197) (lf 1135012670153392192) (lf 12684845197) (lf 12684845197)) (node (lf 97926681115943859833552900) (lf 8855365006862502707272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 7010609521500759752752) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 8633913990596238000266) (lf 1135009369000722462) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 1062965523153518652) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 140753327751276) (lf 139104127639725) (lf 139104127639725)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 105015642841239) (lf 1135039059036438640) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777863) (lf 8707610878401625505806) (lf 1777863) (lf 1777863)) (lf 136905641320661)) (node (node (lf 113259295359110) (lf 954863187500105782) (lf 113259295359110) (lf 113259295359110)) (node (lf 35738356244535) (lf 7822347331036307374138) (lf 35738356244535) (lf 35738356244535)) (node (lf 876645) (lf 129756332032108) (lf 876645) (lf 876645)) (lf 14020088509751603462204)) (node (node (lf 303139) (lf 1080976073842098252) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 8265096220299510841420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 140751448440880) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195157)) (node (node (lf 6936768500368374268044) (lf 927853678659469342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697860) (lf 6936606350433440595976) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9298226494919463764140) (lf 3375437))) (node (node (node (lf 4899020805) (lf 102258473984030) (lf 4899020805) (lf 4899020805)) (node (lf 34638710399027) (lf 8855301946572114755638) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 1062963870799069198) (lf 8120901705) (lf 8120901705)) (lf 8121147495)) (node (node (lf 945853788618670227) (lf 878307492936286266) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738356260921) (lf 7822320312737077985344) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925283) (lf 140751448342564) (lf 1925283) (lf 1925283)) (lf 16846282943)) (node (node (lf 1876133) (lf 1117015865977405536) (lf 1876133) (lf 1876133)) (node (lf 128106595147973) (lf 8855446078252865290324) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712081641) (lf 17181573176) (lf 16712081641) (lf 16712081641)) (lf 3162407)) (node (node (lf 2886000655) (lf 1135030259721961502) (lf 2886000655) (lf 2886000655)) (node (lf 131405532717199) (lf 936846588155150344) (lf 131405532717199) (lf 131405532717199)) (lf 1974385) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 131954281685164) (lf 1135009372222488634) (lf 131954281685164) (lf 131954281685164)) (node (lf 1080987069898670284) (lf 6936723446222775697420) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 141303419347121)) (node (node (lf 13624500363) (lf 100067102187574) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150620029098) (lf 9298113876334496874550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056403) (lf 140748495519780) (lf 2056403) (lf 2056403)) (lf 141303956283609)) (node (node (lf 14496825480) (lf 900827140743299136) (lf 14496825480) (lf 14496825480)) (node (lf 614467) (lf 8855446067257749012544) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 936852087995072554) (lf 16443547845) (lf 16443547845)) (lf 141303956119745)) (node (node (lf 1044931881714614408) (lf 954863182198259742) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13893214411) (lf 129756532932628) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1044949475510779966) (lf 1941613) (lf 1941613)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 16376103090) (lf 1135019267827138636) (lf 16376103090) (lf 16376103090)) (node (lf 134154915848402) (lf 1153025967607234572) (lf 134154915848402) (lf 134154915848402)) (lf 16443662515)) (node (node (lf 2080497671) (lf 136352529481848) (lf 2080497671) (lf 2080497671)) (node (lf 16980091067) (lf 7600959380553625829434) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401457348696) (lf 114361827065916) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16980598971)) (node (node (lf 103364831690892) (lf 954873085252239432) (lf 103364831690892) (lf 103364831690892)) (node (lf 125908377215173) (lf 8855392028460266979400) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 7231979457584931782704) (lf 16040911015) (lf 16040911015)) (lf 3227913)) (node (node (lf 97318390292621) (lf 954868679756480542) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601153036) (lf 140751649865788) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 132507057823917) (lf 3195205))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 135802505322663) (lf 7527109351664846848054) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023635) (lf 8707655914397899292686) (lf 2023635) (lf 2023635)) (lf 139104933028069)) (node (node (lf 3288440841) (lf 1080963973643681827) (lf 3288440841) (lf 3288440841)) (node (lf 35738356211743) (lf 8265096210403906191418) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 6936723459416915230756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224719085)) (node (node (lf 1351843) (lf 954876383787122766) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 8855446073854818779212) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404873) (lf 1153051258790969392) (lf 132506789404873) (lf 132506789404873)) (lf 3359007)) (node (node (lf 8707709976289488437388) (lf 1117004865827602462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027648652) (lf 1152999579059339272) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7584211047) (lf 3440975))) (node (node (node (lf 13490004103) (lf 107215269134366) (lf 13490004103) (lf 13490004103)) (node (lf 67624059232299) (lf 7822320307239519846454) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777877) (lf 846766893925957652) (lf 1777877) (lf 1777877)) (lf 16712130791)) (node (node (lf 151738241949700) (lf 918836583665786938) (lf 151738241949700) (lf 151738241949700)) (node (lf 1441187619047702584) (lf 9298059838636526469184) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 7231916401692590342182) (lf 7852597349) (lf 7852597349)) (lf 140754267521214)) (node (node (lf 10847144912192639614982) (lf 1135039060579942512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035269) (lf 9298239993616737894484) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1153025970828460092) (lf 1925227) (lf 1925227)) (lf 3244331)) (node (node (lf 7449436175) (lf 837769597792239670) (lf 7449436175) (lf 7449436175)) (node (lf 1071971074416656526) (lf 8707709954294892953608) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 62129722695729) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 12550856883) (lf 954868685662224448) (lf 12550856883) (lf 12550856883)) (node (lf 942163) (lf 936842190377009164) (lf 942163) (lf 942163)) (lf 132506789224625)) (node (node (lf 5167489029) (lf 107214867365946) (lf 5167489029) (lf 5167489029)) (node (lf 1548349) (lf 9150666024534118629430) (lf 1548349) (lf 1548349)) (node (lf 2056347) (lf 114360619106346) (lf 2056347) (lf 2056347)) (lf 1153058410315284696)) (node (node (lf 3959676955) (lf 954868685058244672) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 9298239982621621616704) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 936853187506716714) (lf 1892455) (lf 1892455)) (lf 3195139)) (node (node (lf 7181131819) (lf 1135007169977434142) (lf 7181131819) (lf 7181131819)) (node (lf 13893197963) (lf 950362886608748582) (lf 13893197963) (lf 13893197963)) (node (lf 110016824881924623630630988) (lf 1062963874422947908) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3195197))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 31339772796967) (lf 1135020367338766414) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 114358738911246) (lf 729111) (lf 729111)) (lf 68727329415253)) (node (node (lf 647183) (lf 864791194952532022) (lf 647183) (lf 647183)) (node (lf 12953559213) (lf 9150485882748046737466) (lf 12953559213) (lf 12953559213)) (node (lf 123709622460577) (lf 114361961283646) (lf 123709622460577) (lf 123709622460577)) (lf 16846315707)) (node (node (lf 10551960982613777399830) (lf 1080973874818842696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840311429) (lf 9150593976835685220424) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908841) (lf 8781505959779352690736) (lf 1908841) (lf 1908841)) (lf 3244301)) (node (node (lf 130303739125901) (lf 1135012667535654942) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 1062965523690389572) (lf 114912724082829) (lf 114912724082829)) (lf 139104127590605) (lf 3342661))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 1107986125593821334) (lf 8855274924974350483510) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023575) (lf 114358739206158) (lf 2023575) (lf 2023575)) (lf 16712114405)) (node (node (lf 149536802717708) (lf 1116992771199516707) (lf 149536802717708) (lf 149536802717708)) (node (lf 4228341791) (lf 8855446063959214129210) (lf 4228341791) (lf 4228341791)) (node (lf 1876163) (lf 936852087592419364) (lf 1876163) (lf 1876163)) (lf 1139548161054703804)) (node (node (lf 160531180961796) (lf 1008922877850550356) (lf 160531180961796) (lf 160531180961796)) (node (lf 57729259987013) (lf 9298239989218691383372) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 936853188043587634) (lf 15638257865) (lf 15638257865)) (lf 3490079)) (node (node (lf 7449485355) (lf 1117005965339246622) (lf 7449485355) (lf 7449485355)) (node (lf 12322920488879339945998) (lf 140748226887688) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16175194347) (lf 3375445))) (node (node (node (lf 1138699) (lf 109964249595934) (lf 1138699) (lf 1138699)) (node (lf 94905178124557991190806554) (lf 9298059833138968330294) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885001) (lf 1062946276330831892) (lf 16711885001) (lf 16711885001)) (lf 2023655)) (node (node (lf 3691241495) (lf 954865386523361338) (lf 3691241495) (lf 3691241495)) (node (lf 106115691323553) (lf 8855355995265201438784) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693637) (lf 936852087726637094) (lf 7315693637) (lf 7315693637)) (lf 17249050865)) (node (node (lf 11879637157) (lf 105564659515422) (lf 11879637157) (lf 11879637157)) (node (lf 128107668971721) (lf 9298276029010826690656) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 1044949475376562236) (lf 7315742763) (lf 7315742763)) (lf 3522863)) (node (node (lf 7449600015) (lf 954863188104085558) (lf 7449600015) (lf 7449600015)) (node (lf 123709085573325) (lf 1153025967338799112) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792527921200) (lf 3473761)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 16308986035) (lf 1135012670757371968) (lf 16308986035) (lf 16308986035)) (node (lf 1728659) (lf 846753699786588172) (lf 1728659) (lf 1728659)) (lf 8892402629997261095088)) (node (node (lf 112711552835723) (lf 107215270019136) (lf 112711552835723) (lf 112711552835723)) (node (lf 173731159187514) (lf 7527136375461634375738) (lf 173731159187514) (lf 173731159187514)) (node (lf 8389402717) (lf 114361021759536) (lf 8389402717) (lf 8389402717)) (lf 2056315)) (node (node (lf 1532059) (lf 1080969474624847936) (lf 1532059) (lf 1532059)) (node (lf 55531042086981) (lf 9150503904843137646664) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 8707664940288851722288) (lf 7047274535) (lf 7047274535)) (lf 3260675)) (node (node (lf 129205167022219) (lf 954865381221548062) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710789) (lf 140751649767472) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314358860) (lf 1071984268622545000) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 93696104703966975552176150) (lf 1080987067414872160) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 581655) (lf 140748226936846) (lf 581655) (lf 581655)) (lf 13724936103172250681444)) (node (node (lf 113259295359110) (lf 918834390481076278) (lf 113259295359110) (lf 113259295359110)) (node (lf 16980091053) (lf 8265060181606887161914) (lf 16980091053) (lf 16980091053)) (node (lf 123709555343520) (lf 140750240350270) (lf 123709555343520) (lf 123709555343520)) (lf 14020088513050675347548)) (node (node (lf 1581217) (lf 954875282128011340) (lf 1581217) (lf 1581217)) (node (lf 8412670170696942895236) (lf 9298276015816687157320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227529) (lf 1044949474571255856) (lf 62129454227529) (lf 62129454227529)) (lf 3457297)) (node (node (lf 103915728511117) (lf 1008916274136809502) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 17181573215) (lf 130306155323589) (lf 130306155323589)) (lf 9298240007368016167116) (lf 3424585))) (node (node (node (lf 11208417415) (lf 11543273502) (lf 11208417415) (lf 11208417415)) (node (lf 171528109367350) (lf 7527136373262611120182) (lf 171528109367350) (lf 171528109367350)) (node (lf 5973385289) (lf 936853185627668494) (lf 5973385289) (lf 5973385289)) (lf 16443547861)) (node (node (lf 1543675923) (lf 1135014320695902262) (lf 1543675923) (lf 1543675923)) (node (lf 12953575607) (lf 9298239979323086733370) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 936853187104063524) (lf 1892547) (lf 1892547)) (lf 17249034431)) (node (node (lf 1315106069256880132) (lf 1135023665269669972) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12101532526851584983048) (lf 9150593980134220103758) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136904835899593) (lf 140750105313336) (lf 136904835899593) (lf 136904835899593)) (lf 3227941)) (node (node (lf 4228259855) (lf 1117009263874179102) (lf 4228259855) (lf 4228259855)) (node (lf 131405666967751) (lf 6936741458422261956616) (lf 131405666967751) (lf 131405666967751)) (lf 16175194319) (lf 3490133))) (node (node (node (lf 9597722763) (lf 123156241842206) (lf 9597722763) (lf 9597722763)) (node (lf 103916399648939) (lf 9150503894947532996662) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007709) (lf 1071960072789655572) (lf 1007709) (lf 1007709)) (lf 66528440295481)) (node (node (lf 12282159251) (lf 1080966176089964602) (lf 12282159251) (lf 12282159251)) (node (lf 141300197630113) (lf 8265069192104676802624) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778560549) (lf 1153029267886997542) (lf 6778560549) (lf 6778560549)) (lf 17249018081)) (node (node (lf 15637815463) (lf 123156845821982) (lf 15637815463) (lf 15637815463)) (node (lf 8560226109437932765320) (lf 140751649439752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 140751448539196) (lf 15906726091) (lf 15906726091)) (lf 3309875)) (node (node (lf 1450033) (lf 1135007173199233078) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 1062963870396416008) (lf 132506252353743) (lf 132506252353743)) (lf 132507192107185) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p29841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f8c3cb858703c230023cbc1610f2d204e5e680cb1791203628685c0901320dc3cc480780022f8c0a781db03ba2f3460080890b0e05840d24797829e06923c5c58909311df641b88168ef704a45ea477986220f141a0476d908e1de2393c39d0e4d1d2e2678813108e1ffa393c42108461c861a08bf88e3b0c441a047198d6218ca38bc81f1069190e6008bcd01120a3a307c7271035165e4238766899b133c3938806870b16fc148c57d045315fc24c4223820209620f8c769037321243b6400182ee0002001c581034900060008c030006165a0cfc0e3042500b60f281f117c1000e0018bf50002300c0168267044500b60dc8003033e2f840008c0304522f745f4800317ea08ec0008c0302922f440448bcd030a089c0268bfd17ce0e14071802c8453053c14b81a11bc2089c08f829083e307cc0f88e08833f000c5fa81e517b900b670b821280070004601800304522fb45ff802d17c215dc5ee814917a22fa41138be701c608dc13582130efa1c743b78e13033100b60008c0300062f740a48bd103722fa40a7819f030a089c5fe8be701c608dc30780770112020c5e68bc9009a00b41c287690e321c5c3bd8007099a0852307cbd117ce038c0a48b7d034a0684272858b0b0e09941438c0104261dec38c8769070a07d40238bcd0046039c22a83eb018d067e5ff814f001600fc02181a517922fe41e78587074e067c600459784522fb2265c779108e1e1a001cc050372000a111c22717cd00065ee8001044606145fe4223837238745f38be904762fd41118bed09961af45ff8c0500070be400144cb9c3a2f9c1118be90d0213bc5e8851f0996151c1aa860f0c8620cc38e87990b2e150a38ac3110086144c19e459783722fa411d8bf50e2a165c5ff47158bd218fe60286e31801183e210842317f20c440218513067d132e0dc8be90d0213bc70e8be717a2202c38c8797102a20c4321863f0842108c2658bf90622010c2898341073a088c2cb859d17fd165e5f682a105ca3014001c60f041d00065ee8e1d17ce2f440dc8be9030a2ff427786810a3e0004210842317f20c44021851306820cfc1ce83550446151c5f6880b101a1c6439088150f1630146f385e70c1e181c5ff8c010d7a15c42cb400197ba06145fe851f17d21a042778e1d17ce18d45e8814f16fa1d2c5fc83110086144c11180010a86151c2f38355067e0cf42178447089211b4234800304c21e2438c88310c861aec6028bd505fe1c42001c5e717da0c445fe8be90d0218d41728c0505ce1c445fa86df0dc61b5c6008535077236fc1f5821b0ba22a1a000c1491012202c38a87190ece1d1c1c2800100051d2e0c28bfd0a3e2fa434084ef02922f4401a874b0bce150c404880b0e2a1c643b38747070a000e00180ec8e9706145fe81b917d21a042778de70f121c64418874b0c85379e5f4826105ca083a3a5c1b91c3a2f9c35d874b17fe1af41118bec8e9714346f347258e4a1d2a70fc8470ed538760dc8be9046e05243138bd101c608543bc871510121e1c0c28bfd09de1a0428f82610a860b942f3820e9bcf17042bd85811bcd385e3b488490ef51cd600981a489eb376409841b99c2e2fe428981bd17fe06e45f681bb179206ac5f081690aee2f4439a8be7044e300c27a8c030d7a2f44016807b0aee2df470e859d0132206439cc7ef0e713876188839d067a0d0470dc46b085d1cd6016831100f6052c13580e303321dac38a87350e8a0264076839d08420d0270bc1bb179206ac5f0807b037a2ffc2bb814b03722fb427b83a70062386c5f3826b0332385c3b54e1b80620c2c1138bd11806108c04c83270e6e386641b87b09c2f1c547054e1580f60262709c1e91802384c3038c049c2707945fa807b179206ec450c20f05ee2f520cfc8a103d207d45f08bcd033e02240d0419f8b0e30040cf8bdd03e62fd41408be71c260b844f94e13846e2fa2708c817144f20dc3af419f8b0e162c513819f1c1f016c05e4a27979a0fbc51380bb12f5383627c803302bd382e39a809890071c7440184ce9c132f3460080891c0f161c0d245c988d212fa2e2c5c509a61722702c73b1c07215c3a740c58d6a2a9a061c0c3002603126b3cd671afe0b9c6c94e018a8236726ffc56d030a14040e64dfd82d208ca6fdc11d1bf3023c24c4df78c5e140c3304df5888a021c04584989be702242c081a89be31a246f7c2f3107a20fc3d14ded897212dc6f5c6eb09260faa420c8410f8320a43e04de980320024287833e9bcf2f840f48c0086e7081450d436786e60d9c22c4de58b0e17926f1c2810442138c0d44de18b1206926efc6b90d6e13aa1c2c51f02dd0dfe1c2844706fd37762c285830931376e23c810c9bb3046c08e80229baf1fcc2a5c84f0fb115262a584c50a91375642787f287570e241d54dd3872e0fca6e8c14f02a2064236dc4590db612623e9c4590dca1262394c7290fa5373e37184bc9b9b0d241c783f507d9372e1a483f09b931ad43774dc78d5e1b5a6e2c38f078d0a3e2c381a8821f06840d2811f0b12162c24c4107821e112c083428d851e125c1464dc38bc203026e0c5030ad936fe2d285b709d536f62d385b909d536ee03a83809b730b3c6d84db788ae112403a810c9b6b129c22e849b096136ce24e84b29b6303dc09b4085893a0eaa040c081010a12626d7c14702b5) (ReplayFast.packedGroup 6 0x3b45f0827f17da379c41a41578a56201a076c02d17c601f40e98bf480fb00b45f1828110262f82016c00117b201f45e4802f005a03b40a3824b04ca0a045f0815700f61d6c423876b033215dc2bc8bff04f23002125c26117c2092c6024261805a03b40aa81a10346006c04485871bc62f3460081f517b9092e01682f90496181c60081e917ba0914171424b805a0be43cb41ad8ebe0e7441b8737013101f60aa80ed0496388c5f0807d0ef62fb203ec26117fe00b40aa807d050630040f48bdd048a016c0d64283805a03b413cc5ff114101f61308bff049620d43ad88470ed600b40768155179a01f40f38bdd048a0d040f78c010a5e17fc0ba85e5002a018411083ed09aa0ef42e14261805a055414e80ed04c209e4130802d01da05540f38bdd03de0914600852f02ea002405442618aee00045ec84f9106a1d7c41b8817005a03b4141424b805a03b40008bd9028e09941408be1106a1d6c3af8847106e1dac40b824b17fe13e42bb819900ee01f45e6826105070e742cd85e7114109e61308bcc84972df40168285050638ac1408be104f203b40aa824b053b004c03f8bcd03de079c6008bdd0a5e09140ba424b84c22f340f7824b0af63002130ce310151092e0f78c010bfe17142e186e31c690576404875e805b09845fa80ed02aa05740168bdc82bb092c5f0815d042e2fd40aa829d02ea14bc0f68c00853b2fd402d81eb1799092e0ae8bf501da2fa40aa827f05162fb4173821713e208ec5ee829d18021bcc0fb853104950a7629785870e6a05d20aecbf501da2fa40ae8bed05ce098450082d712ed05765fa82fd053a2fa45fe822518061a040008bd909e605743ae884910161e5c602800117b213cc2f386070a861464600479781da083a31fc581034505760008bd9028e38240ae42fd82fe2f740aa80ed00590a7617e8c0484c32f5417f8c048497201c5e6424988f607063368698837f07bc31f41ad838205d2076c15510622f743cb805b035a03b45f08be916fa06fc5f688350eba1d7c42488370f121e64104820b038205d411a82450492092c5fa82e704d207b4130829d180219f460286bb0bca1c441f4845909722f520e0c05b106a1d6c423876b09ba05cc2978c010af2070400d80bc838305540008bd9028e0884132819900ee02f20dfc0ed17c206fc5e4807b00022f6401781c117fe15dc27c883117ba051c0ad875b0eba211c424876b0f1206645e88bf505a60b240bf8bfd17d20894130868118052f460768be103822ffc2bb800117b2051c0df8bc900f61dac0cc8265103a20c45ee879700b60554122817502fe137428b852f17fa088460085e9003617541e880c08f2f03b45f08bcd03d607bc3cb483580022f640a38834906303b45f0883103ca2fd241ace1302ad20c60768be103d218fa3cdc08b07ca1d9e05e872780b21162390c447089237b2214c81f0f3506b60768be1035a2f740f48c0103ce2f342f080c2835b00045ec81ad1792070c5ff84f901da2f840a38159037e2fb42b7800117b2051c3ad88470ed610a40cc8265068110a626d815500ee01f45e6805b02ea09145fa81ed1b8630021a0c56f00022f640a3819904d20d045fa41ad8ade03b45f0800117b2051c017807b035a2ffc2bd8c0110621d6c423876b033207b413281e917ea2f741a0c2451c39091e3a4881f0ec106b6000809301da163c15e81cc82bf11dc2b5869881db05540008bd9028e06b40d881af17da2ffc5e484f9005e057c3af8761106e207c40b87491c722f441a082470442006c006802101ba08cc0d4828f01da134c2b78c01084210a42ce859b0d7617a43308c050d1a2ff2214c39d074e1c821a0c00117b2051c27c802f02be1d8440f88350ebe20dc39b815509aa138c27486250c5e06a4601800b00ee1af432087270131091e0d78bc9035a00045ec814703622ffc27c802f02be1d7c41b873702aa2df43b3800b003e01dc0ce809904660e741d38bf90a1e0d0419e84eb085219ec1a5838308b214ac292824717ba30040f98bf48ecf06bc5e4800117b2051c0d88bff09f200bc0af875b108e1d9c0aa81a9051e16246008e3b17ea38a45ee824b0de538a60aa8e289c7708d40008bd9028e09145ee852102de07d402380bd1799023604684989bc7055412282211bc6137400981749c7300045ec814709f200bc5f4815f0ebe20dc3cc826505022fd4173829a9c6f02240d24e358a121b4a719ce1f0eb538c600480bc8f6b1fbc3da4e2f8b2e1d6a716c75f106e1e6414f4e2b877a1262714c1e503e62f841478c009c4f0eec24c4e25835e388e04181a09c430c2c21183249c3b055426d84e302ea00541104e1782aa004c00d817509ba0882709c00117b238260198bd09bcf1d7c41b8799053537862f385be906711ac22c4831800220545ec481b805e20560a381568d3b00bc34ac14709e6057a13dc69508921a72000c00117c609ec5f081d317ea09ec5f0800117c6204e0eb863e900f016c0ba47978c7e2fd2389c713000d09ee5f4800117c61e5c1758bf505da2fb413d8161029e204c0d0479780022f8c409879717ea201c5ee817b02c200045f1814f103606840d285810b0e300430f8a1b05b6078c40a8bcc903705ec5fe816100022f8c0a785ef00062ffa40ac05b034a136c0ba47978f2e00045f188138106022440947978002)) (q (ReplayFast.packedGroup 6 0xc2c1934159828e05621eac4a907a9109e20a8426884b105421244b3894e12ca09ec4ab027904d62558134827712ac09d43d989520f621e9c4a907a50f5e25483d68f271eac3c947b98ff61ee23a0c7fb0e811f0e3fd87c28e3720dc38d472f906e1cba3f2c8490fc91ebe42487ae8e8f21243a3475d90921d723e5c8290f951cfe414873e888720fc22147eb907e20f2314c84f0c511f1642787c48f93213c3e4448b90ae122a3c7c8570f1d1dce42b87728f3b1e7440847b78f3a1eda1c6c7ef07191cc63f787308e93207c3a444cf908e133a389c8470e251fa6423881c8c5320bc31444cf8ffe133a3f3c805099d1f9640084ce89171fac24547c58fda122a221c7e708851ee63f484428e3f1f94221438d8f8a0e321a3c7b9068d001e38f80068e371c6c0034ed58a3e05be0a4816e895f129c2574ed381ee04de25581369b7312ac6dc4eab88f63aaa73cc1411cf1098620c826082af05440ab4e3782a638da0f0c15303c137ce0a98df29da314bc6f2428f82a60a3a19cc31106710cfe188833e8c67107431940e7883e039a0bac15102e906860a981a088631064218442d883210b21cdc31507350cee188833a867b0c4419e435386260d4a0d4c1530351068e0a981a2834f054c0d341a582a606925f3c02d17cd08860aa82209d6f11c475b4e8f8d523a3a740c2df1d011c6633987189d9f00f41e44ecd801602fa765c6fd0d3510be2368419085d3b261a584589d8f0c641ae4ec58b2a369a32cc135090e0f52217c659085d1f663f9884f0fb2105421286350dfa1a4a761c38f07953b0632982c10d521bd43694eb188060ff47588a128f630a5c15587b10d853afe31a842e8ebf19dc3af4dc38c96370a2d0c5a11cd13af62d5865b0db13aee1a484589d73042c083845700ca1a6429b83629d6f100425f47b18d4a28023bec77d0f613ad607e810c8a9b1a5c34d86490a9912c625384b09d6709fc4f84eb1875628523a7c4370e9d3abe35686ab09d53ab624b86d68f7f20fc3df4eab8ce21a6a754c41f08b13a9e33c82e29d4b0a5c2c786d49d4711bc74b47bb8f9a1eea73bc4ab1ced1d3e25582f30f3e1e8c42b883f0e9e20f409b84410d113a8605a8a149d1b11b47464e9f8dea3a7633686969d370c641ad4db1895636c41628e8e9d331bd40df4dcd9b9a2852391c0070fde1c8a13fc2e104fd3a5e32e8e3e9c0f054c7034e958cc619a422c80fd13e13a4e1a48e428fbf1fec3ef47438f561d0a3e6c8570f99000e0a980029d1b1064746424b8832092a17ac7fd0f520bd2413c829104d09fe10b827e9d23196c36b4e8f8dea19b43764e8d8ca210ba745c2fd02191dde3d587769b970ff46e5477590521dd214ec4ab053938e62558201016638e41784e8990261e82743ce6f0d0d3a161c784989d07024c0694e67870e1262288c4191ccd094e288822a84a3094422b82529c2f150470b86829d0319e472f4e7f81fa11bc0854e5f8df6397a73ec4150c72109a73dc29905dd06fe17081be9cf311d42984e77826e0a0e14182f29ceb0f8c0614e73842e08ba738cdd9025539be2a5883a8e6b129c232849f0e69386e20c8e1a8f23213c3c84e6d882a0c64212478190ae1e02735c11f1cc11f8e42b87e3088539a6339867709d5228616788a11c79399e237842e91431d3c14c88a09ccb11d472b47a98f561ea2731c20105e53986160812c8fa320a43e84e5f8d521bb272ec65d0da5396e1c783ea9cb30ad4183470b8e16130272bc6f90981395623385410d11394e04980d69ca30b6c15383009c9f107424c4e4d8102008a70bc43d06c112be23184ae8ff31e7c3d388570ff61d3c3fc8e17026d1d663d587588f0720fc3c14e4b8cde19ac2754e498d5e0abc369429d853a04da723c79f0f4e215c3fd874f0ff204dc24084b09c8b0e3c721c5df07d53006600874e97b31acc35884ea8e33107438c47578eae2f641784e41855604c271fc419085d38f607b88089c77127c25387f1096538e63d38341027138d665382ed193910ae20c842a9c531fec3fc4e2385821b4a2acc34d08b115362ac854c9c3b172c2fa4e17886e12c2709c6490cae13aa704c20305e5375637e866d0c8a193c3548dd49bdb085c1464de38d4a0a643614dd58dd6370e2eb85db09d5300e23d810a9803215c3f84bfd88f614c25fcc14102592f866da82ef17bb1fe45ecc7fb0f4d2f4623b85650d351c3e239870e979316c436a4b7d8fe236d2387c1430e1d228642b879f05dd213623986ff098120d61a483829063190c3614813909e2132404c4ab0596045c09b470f8e1e13023dec7d9109e1ef23edc83f0fb5201e20a845d084e1e5e6eb8db48ef71ad4336870105ba1bb23b5c7d9109e1d423afc5250dd51cd636184b10c873754426454d8cda153427586b30bae1baa298c0fd02150ef6170821704a90e6620c86551bba13aa1a0c7fb0ead0bf603280d885f31fe43fd8842853b0bbc141c74f10ae1e7a13fc0fd0cf2095213cc123073212620adc03702b50986235842c84970ca421641e18106381a0e9c5330a6211620dfc6b501db19e4376407d8a02170a016c001005a062c03e802d02aa00040768bf5048a387470b81d303522f340df8be083a7055c0c940ed805a2f8c07681d317c103b603e802d17c605540f081df0c8501f65f4802d17c6099403e8bf505d6) (ReplayFast.packedGroup 6 0x4325e1ca190806284450d8a1708ba126c25887f10f9a380c078845101fa3cbc4f88a011dd21ad424c838f142a02cc414c3451dbd200e44d889f1ea5100e50c880300ea100a3ecc22b1bee08ca201ca170ad21f6423c849b08ba226c44f89771052284c2018dcd07060dfc1a4834b0656285475784b117863d563e887f69dff10fc1ea482988ba126c25887f10f9a3bfc3f987c91c0611e441483fd142a0e2405a83d5087e04d4088811714020abc357813101260eac1d783170b1e0e0430986d49053117424d84b10fe21f3477f8e030fe611e444d889f06fa0e0c18b85050a9e3abc7968f57092a02ac05a88288fb3285c50f8479093611744bb87d9142612c43f887f50f9a1fac7aa8a1d0c723bc418b8eff06fa0e041fe8537142a1a0c05a8389087a0f5277fc3491d423bfa7aac7f30a96159477b47d9880611e424d845d09621f6450e8ef1062e3d941be47d988f215941c1837f08a60c5c3ec4f539bb23982797c0fd13e225dc74ac2d5022e3b4a733c49b08ba12c43f88e031ea9200e50b89771ea6200c7338f2f081e01d474a4f67874e17da74ac3491cce286450e845d093612c43fb88270fea1fac3f88e030fe602cc50984790d523d5c18b83810a6e3d9c3418e9508a2376a7b3c5370d52286c31a82c10dae163c7b1c2050bed3d5e7968111026a03c46ed4f2f942e399c50c845d093612c43f9854b0f921fc43e680751426285c23c849b08ba0dcc7b18eff06fa0e0c18b8505084a1c7431a8043058208ca733ca191436117424d84b10fe21f347018dcd1e5e01d47334f2f87ea28543548edf087e04d409d8111090e045c16283d71402172c15786f31e5e113c24c4e679432286c22e849b09621fdc41387f30a961fc43e6837308f2399c50a8349071e0e0c1f585371e57172c7954e678d52373423c889b113e2f0c29b8f6506fa0c5c196832b084a18d416086d70b1e16941e285f71cd204c427a80cf092215646044bc386fe0e0c1968343089a0d346ec8e6707a9200e50c8a1714363d4c50e845d093612c43fa87eb0fe6204c3f887cd1c0611e444e8899143e1c4431c8ef1062e3d5c50985c50b2a0c7c6d38bc30d7e1b1c20786a50d421a8c1a4829b1d2a1e64341853910053d5e03a89771b9a11e47ab83f5142a3d941c085370d06110421e86589ecb11546ed4f579eae31aa7a9ca1908ba126c25887f11c0625dc7aa8f529ec711e405580b5019228541a483ed06fa0e1c18b80849eab02cc7aa4f6187b20f5c21f8f5f890e04d27aace8f058a04e409d811701ee280474c89f09ea701d450c845d093612c43f9854b08f23d4c2b58f5b084a0c5c7aa83811ebb0d242074f5b8c6a07027aaca1b143e3d4c50985950b8a286422e849b09621fcc2a58f551b4d3d4e03a89771b9a286422e849b09621fc470184791136227c7a9866d1bb61a6c078855f0aa604ec5ec8f59858a1bb27a9ca1908ba126c25887f30a963d4a7abc37d1e0a0d341a480be9eab286424d845d1ea73d243468ef79dee376a7a8c57b0b85034603280d09e9f3a1c2134f4d8d521b5a7a5c04106793c4e1fe8f1284f718d431c8a1d0ace09ea7a4c4770ad607027a3c3af1e8b121435f4ef788ee115422b83811dee1a627a1c1730cf614d27a0c0930f6204c279fc0b302693cf62e883d69e7715ac2b0833c9e63047c15786af1e613ce605a86589e6f1ad43764f358dda1bac16285cb02760f5c799c7d10ea9156602c85589e631b5436984990a1215fc2e14f2f876e04c2796c54b0f92109431a82c10dae04c42c7809307613cae10285f49e5311043434f278cea086c3194f25810202a26e6c0ab016a3732791c4eb1e430e542ec83ea9e3f152c2124f1d8d6a12623dec4dd0cc108661b187bd084903fe07f82189e0b02747824f1b8112381a78cc6e318d11f3e3a987cf0cb13c5e2c785f29e2b37741f3839a9e270d241f64f1188d63a5a787c5d1016e31a2786c2c10dad3c2e04e80229e130c647784ecb8cda3b2a77fc34306923bfa783c175031909ee37e827a9def18d477b4f0587260f22781c2970b1e1b1a780c34507a91f963f2880a9dff3b7450a4efd8c72385a77dc3c9079e0e442e085611df3142434c4373841e0dcc5f14ef7862e1092403c101100d3bd670187f109613bce15786d69de3126c31c8dd79b6a375c2124eef8f961f72394c72910553bb62ca85f29dd701941ae4ee98222047c500897705aa04da773c5370d313b9601182198432039a771c50f06793b8673784249dbf17441ec4edd87120f5276dc48707a93b6605581349daf126c31c84b11bae109a75cc52f02e93a4e6ee85e49c8f289c40a47e78e461f9a000c02d000208b2706c5050679088e0b882229b6336c43414db38a820d8a6d8c43d06b5215e70187f10969213e2ef88498d521baa423c38907a520fe3548db0907b059c0b2871c906f1c6c39b482f86920dea414c3ed1429207e31a86be903b00f421648118202015e02b8458900f03fc011480588f63ae21ccc6470731153637e854c8cb312a432c4801894e36ca3ffc4a71c8d1fe625387f8821f054c08747fb8936201a3f7c3fd1d25056e27f815a8c7f054c31f437384020dca0cfc14d033d1fb60a38e0c8f5711bc0864139895604e225ac4a7096908560a6821484270534109419982960662191c30b06450c961858324864f))) (q (q (ReplayFast.packedGroup 6 0x2802797c14104f53bfe77f81349e3f3c7c3a8479384e61e4c42a4efb81663142774cdd9004602740954ebf9c5212c250cc74310a909ee13d8ea314313ac635a86f29433287c50c849f1d62284423184b10fea1efc3f988130fe21f34701827b08de106475f842d1c7e25dc2878efb01e203f4797867f13e2280450a8ee90d6a12643d8838f1e073d2c0984efb84f611bc71f842d0a1e0c5c50c8a1108c63c0c086806500e20d7419e8343068a2854722c3f91c893ac650c849f1df6287423284b10fe61f244098a1900ea3c0c2b4849f04f611bc20c889b113e098475f8317066237dc086838301f63ac46ec8f409e5b0d241f54f2b80d603ec0844f039e063a8c13d4f0b890a0eba781ca191436287c24f827b08de10b471f83170c6a3bec50e84651e06284c1258a11095e15043fa8f058fd61efc6d84f03893e12c43f987c910263bf62ca8f4507513bee217827a8b5701ac07d8dcc8b4316ac2d04ef380820cea772c45702153ace05180229d4312541e54d638a1e0cfa41fc47b0ace1a6a401c33f0a160f2a201c05b02e909ee13d840306e7041c038806b100509ee50f840306e6286450b849b08ba12c43f9881304f6041c038806b143e226c44f87b1100b3764096467f868a3ce2333c47b107d100e1b984031422286450b849b08ba36d43f987f50a961efc333867f143a358c18b831d0632284c2d88829142a0d147508a19093636d43f9854b08ba109c3f887cd1c0610542538977016a196422088049d4318d43684d63942e286422e849b080628446da87f11c061fcc2a587f50f7e199c3e484250c6a358c1b1835b087e3a8450989770da2163c1d883a901923d7a750cdd506e5358e7508a171432117424d840314220dcc6da87f30a961fd43df86670cfe287421286810c6a0b0436882330e2a358c3068d609d43285c50c845d09360dcc6da87f30a96199c21286351bab16c43684dc58d5e3bca368c2c11e9919fe23d87090da219fc18b8319142616c44148a15068a0d840328567113b373422b869a90530fe46e2467f8e12159c33f46d18e12226c44f85370cfe0c6450985b10d523754368467f88f6109431a866d0d25199e50c8a1708ba100c5088db5143e20a450e86390cfe01c403581031de20c6c18e8f0914263b5c24d8415094e25dc333835711392fa630286f2913b226c44f8dd90fe6204c3d88805026219a404e8ee513e119fe50c8a1708ba100c5088db506e6287c4148a1d0c723bc418d831d1e12284c76b849b082a129c4bb866706ae0d6433f489985c21bca33fc7f11c0619fc402c7f50fd61fc434387e301ee1e1e079825f01d21d1c3c4467f8cfe20145f48a0107f2045c7508efa8ccf1fd43f584a70d161a0c33486650cce1fcc40987f1113a2264402825f14021e1c3528117099e1afc2ba848a907f19b42a6482986e619b423d889b113e1532402c6691d650dce50c8a170806284450d883f143a126c25787f7104e1fd43df87eb0fe21f342a0880506e61174083806506c60d8418c8343087a284c3418635143628742a082c11cc204cc24b86d712ee0f0c414483f900a0dcc50c8403107e28423a5c74b0b393b7e37a86a91d0719b4375483f942e126c25787f11c0625dc5fe89f1107e045c7358a00900b0dcc50c84031422286c50b849b08ba287c25787f5100a28745e1ced900ca041a402c9771432100c5088373142e126c25787f30a9611743fa87bf100a0c64509847b17863a0a402c4250c6a20126fbc44708aa04321b9c9771bee0dcc50c8a1700ca01c4035845d093612c43fe87430fe2380c44d889f0166034c04984f5055e280408b8efa9ccf158427543739432100c5088a1b142e117424d84b10fee209c3fa87bf0fe2380c3f98edf1426104c18c83731cce28742a0835b0d520d0c21f83451e5a285408884951c3a04d276fca190806284450d8a1708ba126c25887f7104e1fc43e68e031dbe373450e8541021a111422386a9105210441c784990222047c50080b31df70b5c09c4e1d8156033470e83f2905302cc4148a15071e3cac1f54edf9136227c07880fd01f603e479789f114023ba4157813101463c2a6fbc9771432100c5088a1b142e117424d84b10fea287c6fb8065020a040c0388ed9143a3a0c50985c508260cec2ca83191b2d3b663df87eb1df93a0e44d889f1bee285c50c845d0806284424d84b10fea1efc50f806500d601c46ec87f310261fc4701866d1d0610441c78edf0a6e15542b08361067e0d0c21f8459083e107401184eb013a04c41e682970b1e1604362809109123b6276fc38f1136227c6ec8a19143e204c2a5849b08ba3d6c0e08425062e3b7c22c841f004602740988f0307993b7e44d889f089a0d3c24c86b31c253a0e50c8a1708ba19b42018a11093612c43fa87bf1136227c74185370ac20d8419f83431e0a3aa40114e8394321174336849b09621ff43a187f30a963d6c212831701663a0c77d4eaf871e0fca6fbca191436287c2018a11142e117424d84b10fe61f243f88e031bee284c2098f090b2a0c641b98a1d07620ea46e680c9090e03c409a4df7942e286422e84031422286c24d84b10fea287c3f587f310261fc47018415094e22741ce8bc31b9a287438885410c721a0c34584410cd227c40df8a010d4a045c35f825f026a122c2c8878d015a02d41c64dcd88f6) (ReplayFast.packedGroup 6 0x19b422c48b185323e6a456c2c905a622e2174ce3505ce0ba464d48a3834a0a4a363c8a311610ebe25286bf0d8e121414b8f53075d10ae236842a9147228c2ca88aca0ab18e46d642b185620c1a829c66d0e02404a828c311207d39be23d8e6e9b3b367469f85eb1b3d3f567ea8962a09f0c441898479070141361438498a0973f9c0e4504988f20c4418985691b75411e20d8313206f19e481b5045862a106c821c11f0d5e12627c2c311062a3e12820c47d07ad40fe237842ca07b0c4418a85b10799390e18a83131c853e0618883131f0140ee236842ca07311ec20d83130ce240de07e84589d070aa40b0822c9ccf1bf4741457d9ff616fc2be86ea905f0ff441745558aaa399a2c1c5250b0613aa360c6c108fe1b1a76bc4651dad1de6020850b0ef140d603280daa06702dc4ec503182aa054c14a4f8f81063e3a817c153034e1394011502d82fa0962123c24701d140ae0cc8e33103540a639887628edb026c011421381ba1db410950278ae2166a812c4d30351408e025816e9f5313cc2f685191f520562810c5ed203f14642a2501d8bce3fea80dc5a909d54066044828ea02f0b1414944c188ea130280ac2d7022e400a809c47b0d3540460148dae9c6f16040d88e36a01f13e48058e110b35403628c84f31f52402e0178daea0131c5419e803d0325401e26284c90b35401609f8132a00702d4800c85702713ffe1578fb69ffb115c37586ed0a5e09340ba4ffb8af616fa7fcc41307d519462368651085517762ee834f07d53fde1c783f90b5a0ccc1e34ff586ea141401e833e9fe711ec71f471f88be1c7a349c5010a121a4a7f8c46309053fbe23184b49fdb016c7dd4feb886610fc2588c01026d3fa605381309e0b119c2a08f049fcf068c0d48083039d3f962b086989fc700f4282837506793f862c0850d036a170a7efc1a9038d3ee62328fb909693f7641387f69f733ee43fb46d98a16143c36c4f9188ca3e427edc8b3116a39a27ecc08701793f5e35486d4860b1bec15d813f06093f564b38541126534661358d188e171d0c3fe4145828a1c2a7e9c06b0045100e29784029fa311942584fcf87ae3f3623e84b09f971bbc378867717b13f2624e84b09f8f033461f4fc58816188e31183e30c393f0e0a8814f031d3f06021842c9f7f137c27285e49f7b134c2f24fbb82ea19dc29786f2847f0b142e58dc8829b05240a6823e9f73209c2f94483893e12c2221c7550fa21d4c25580b5068a110c24183d49f6f047c097424b88d6092a7dac57f07353ece0738022993307540f18c989f6301042164faf8d4a1b0a7d6c07f01813eae6a380cf18693ea62a2879d0ec93e9e3a88e949da7112c22a83809d3b3a747694fa58a1e0e027d1c5bd07993e861f1840e9f3f0e241eb4f9d8b661b52743c6391d0d3e6e2ca86a50d893e6618c8e879d0e10927cbc4e30b853de67bc813c9f2b047c153812c8e3f128418c871e9f271acc3794f7f944e1cda294c1c71be6073a213c4a1084d0dae1bb836b08b1149e294852708b10a862818f7e82bb05640ae82a09f231a1c17c84b089870ffc2614f8f836e000a7a7c4610c72128c7a74f8d880a130a7c5c6c3052e04b27c4c2cf01ee1ffc1774261866209827a6c0f71e993e1e74a8a0e9f0b16c41e34f838c721a1a7c0c4770aca0dea295c52b02e91e263d787889eff140436c4f7d840a03623f2c595075d151e3f285469ef716044064f799e660f627bbc08303493bbe1fc83ee9b87370c3754e5f9dde0aec37d86a90daa142408f82dd1b920a4c72f857b02a6113c7348f75862a12627afc0f71ebe36d27b9ce030fe212ba74ecc011b69193e34d86d50c9e19142928e9c9ee31fc47abc0f71ead3dbe3aa873f1edb08147b5c0b301b13da614b86c29ecb14945ec4f5f8fe23d5e7018f4d85b23cba7a2c58b011e06927a0c5570ac613aa797c0b302753bbe37d86a905761b4a74ec57b09d539be3808e9c9c1709440bb822c943f002c50ec09d09e9286e0b28044942f1c4c7054a15816a3d7c1eb4a138ad61a6a508c093022204c2500cdaf13e31edc3b249778bc6178427547b98a160cf21b9c6eb0dda172c1628f4d07b109ee3dc837304f63cbc23a889b885a38fc287889b113f0cf440e8106913711d421685c90f8f0dc408347b9913e226c13d8f2f06e611d42e4842d07820cd423a84079e5639c21b9cf2f04f611d426084071e5e0dca203c40712ed1ec642586be880f101c50f471f884a3bbc1d84407942e1ee4509827b080e118437f8a1c880f3cbc13d8475097e12842038a1507f60ffc5088a1b06321c7c21e8f45143a18e42a084251cde1a0a38fcf2f04f611d425f8407142a0ffc50d85951cf227c407b84ab094210547a28f57143a121431c86690d7e204c38f4407871212ac25084151e5e09ec23a8f41097e3d5c1a28a11080e286c2ca86ff143a18e43d8812d0266047c0498a01075e1a9424587c68f630aac3d88a0110963d6e352848a9eaf09ec73c89f101ee3cbc25584a1082a3d1450e87030c7219a450d87e30b2a1f1c42583af0f623d4e04981328f733cbc13d84751cae1ee27a6c7d50eb204e23dcca170f72287a7a2c6ff04f51ee6797827b1d6e284423a84bf07ee28541a284a9080a286c22f84151cf227c44bb80f70dfe287431c85410cd21a0c3dc88429e83044408b812d0556)) (q (ReplayFast.packedGroup 6 0x401438280c5216243048848747045e08cc8738f070b2a00e41ce81870152006c11084d50e3a01d42098e01190a2cb23a3c67d073a430c80291091e0e19f41ce87470b2a00e4054801b0342061c03a84131c022882884d10703060682883c0390036082405441a1a0b606841154f0780d6058482d87d909a23c1a882c0fd04b1440e07c8022a0df12ac08b86a520dd44060d885c4a1ff014c05e4f95827e3e54828846f073a44041ce90fea203098408482b3025a39fc85f9071215d43fe09f889ea1fb40fc09f810700ea00f483f50fb8bfa1baa87cc351004509de108819504ed43de08d8220a1a701040984f038862386c8698f02a1eb0dc440e833ca1e7023c0d44f9789aa3e5a1d8c14f02a6071a1d6c3ad08fa0ec2706c36f1c1943c62308e7ca1df047c35a8292a1db02cc10280d6a1d7142c2bf85be9c2f119c70b4325806e13fc50083249f8f16042df4ca189b616fa5ebcbd71f8e3282728c209060d382e16d8e51042e382a12ac44908960952874c0b507a903b616f80eca1cf07142e250e589a6138c33050b7a16e416c3ec822b031a13541228220a1c7058411950e1a0b6437686e81c8a1bf06348598192a1bb134c7f350db835e433286cc50f21a3010438e4747a1a21d1a723ce470f311ec63528f5b0f61435e0e185c4a1ab05840e750d38a12142c21850d189aa138c2df4f5b89563d6a867c46108ce2cb2866c0830151432e7018f2e8e8f14243304523869220ca0d0c4d50441014620a8427084a1f8c071832100a2148c0748747034103fe08d80fe851708ac14581c8a19318d46eb50b7807e058405441a791a2235401140c5a16e2c3c4d990cb219e432431a90cd216e2c3c0628b171366432c86790c90c6a119424e8aeb09621fd43df839d06320b04119822f0e2a085c2098aa7034e35c46b081171a361a041348feb06b54326232849d15d603f41ce90c8a19f42dc58789b3018a2c5c86790ca9ebb0e047ae837ea19f11e407e8921123e0b04086807300da376427a80ff0edb1db413d50cd8a222c22865ca6708ca431e24e8f7109612c0605583f2818b42dc5878465093a26cc1ce867d0d761c4486380c514ce03f45808aeb2193375c58490c588de41fc85cc81d02192c0623c80fd1242247c33c81bf154e045c85c8419207e38fc4198ebb0a1e0d0c1a58b0117b202d41b950b9837e2a9c85c8b08818b42dc863867d0d761c4458789b3218a0312863c639218e11bc58440c588ca127457584b10fea1fac3f88e030cd20e746eb8683161214dc81f907f0e2a01c40c887ab00be3a5406250c5a16e11e486290c78c6a18e471f8b08a18b19f485b86bb0e222c3c24e89b3073a431420c84790cd22c3c23284b10fe21fd470187eb1d2a1a0c5538537023e1ad46db80751bee0e0c24c86eb07b6103a862c0f7093a2c2420a84790cd2119425384b1068e1fc43fa83170fc61fac1a186830a6e36ea861c13f020d430633c82df01fa04fc8168106a16f04fc15981071dca42dc07e82df205b40b418050b78566401409f839d216241b4096506f9026152c25284610c72109485b906e9baf0c646eb50bf88de227c09681091bb142f628490bb9ff63e4c2df50b9894a11942588415068e18e43f988130fe212ac25281170d4a122c85bc39f0d7d42d61c38084a16701540ba50b185ba0a9c08f86b5052604fc8028ee50602020c75881af1c0d42be0a7822aa15b2774855c6350a2142a608b90a4a14f04fc15d8e61200a125c08e810700721bec36a8e591fc3070c05441a79fc21b5c24b86ad0262020c0d981a6a14b02cc09c50a38b1e18d436b50a1a1120af4402509f904e1e92779cef302651cae08b8299082d14e6059820305a242441798437088203dc07a879f0f461e9470187730fd61cfc09c86891caa035c06c81150a72025c034872b0b2e387c81181fd03f217340cc509d8d020bca84dc5d121321ca477650998ba23e7a84bc4a5053222c484ace8905e1424e004800b0179424605982d1050604ea3a7c11705961d3c6d2508f871202d409a8f3307a9369608b82cb1ced32166d28c850846365a785c47f1e1542362ca86c0a1170e9c69d4c799ac2108c63c45518aa215745ec50898142421e15e8132a10b047404d812ea10705840c55081816a26ba83fd03f08de41f67718e3ea0f70874073c0f901cd41e6222845102153b962248ee4a0ef04741cb8090a0eb05540a88256a0e7141438e489fa07e11bc71f850f113d41b608e811b020e00e483650718236055411084e91bb141be20a84a10f891a1634284350d153b8625084610a820c64770868a9eb7045c7ad506d824e02a40b0906b846608ac317822090cb04b409582bd0151218e43188650045042607d806d021141a603a81069ffb047c155812c9fb711c41fd84be9f3716544c04f0988d238fa778c6791fb538e62528f9a8c53118c784441785a238e21c6c4f302b10d1e22e8ef0861f105c314430d861e0e320d0c30d068d017e02f8ffc82b702240d04147828e056a712c1531c49419e234842c89830504260414588ea051238cc21f0e3141963ab8138a0c712bc3fb88270bed20ce20c883287a70d141e950619c0612ac3528809022e10ec245505f8832417624c8f1581163c521dec6790779416e119822b0c5e198282cc3110859415e1c48f009c6b106c189847b1937) (ReplayFast.packedGroup 6 0x2c94032809312ee37dc098849507d51f2e2508db706323d6c3e087d70fba1f842a08e030e7e1f2c3d482f1052e02cc09c80d7090e045c04983a914122b5c2c78db09b6f2ce43958ab28edb05741ce91410eda097446688cb00ea376c22880fb01f236dc31a8ec90a221ad41558a8b046618e40b28a950046020489e4db78eda05748a0825d00ea376c0788df71b6e232c46684791eba295440487510eaa152c409873f104e44ec7518dc315162a447ad820701663d027aec76d02ba450412e80751bb603e407d845101e237dc46588cd08f21ad415582d10166080409d87510eaa152c39f88271e823d6c54582610046020427a4f5b88c212842124f41862e0e0429b8569152231467b380d68edb45040ae839d0eda31448918ec98c6a144446688cb151601d431c8a951b6e1aa41608dc31bb608cc36b822f01f205847cb822098a31db48a0815d22463142739c161032520ee354911a80a303dc33484ab08c2128434388391076380c3c0854b00a204ea628ca550fb601d40ff820713f22a440b0856903251db68a0815d04ca1ad43b691230a7318d4288815d119a232c54585390c722a4488d8a948edb057462882d1212208043b64c51888242423edc7db086e36923edc2cb0fb52f9616090e294cb40fc869907e9237306c5f280c918a11f6e6d284411bdd1db621b8dee887318d41558e72848319ec7644229836643320aec43904821abc08f815d08f2068448e891b073a3a8c89e911b0452192c86c80751eba376c6fb8f4108a20df424c8395081d08a675186af08f2247448d8dc50e321de403a8f5d1bb63d0422882288483068421c82c1123a246c0ae839d0d52446c120863500ea376c119845101f605940b08f2509e909060d08aa502ba10e4160876d14ca19a47518b070942118423c839d00ea3a543a887530a961fac2128683062e14dc7ae4051848208f405a80508edb247448d80fd01fe376c31dc07300da1db427a415d8872068448e891b15d23a8c583831909420b0435d839d0d52446c06284130a821f0431a863b04f61b5c0ae85b9067110e60d0867d16261f6c7ad8a6508723da455282ab04f63e9623c807502c237dc82d82330fb23e927b4c1a116261f6c7ad8a6508722c1c8378fa68873247448d841904c210e4552811f0d6a390483d80811d13008c3f7c0fb00da376a21cc4791c7e193431a865f04c2106407b84a5123a246c08b86a51d2a10e43a8875515fe204c3e8834912ee1afc2ca8b0f0fde0ff41ca839707e239a42ac91031d113d6e3ed81a1123a246c07e80ff1bb601cc0368dd900463d5c13d809b02613d5e15e827a9d77452481f4e89883220cc75d83431d122bfa3edc1a1162612941ce8ae908ce1f6c5328f69160e0c6431c84251eae1f5a580ce0301ee045c16a8f5b027a0e1c5804f6994ca40fc2378e3f20fe1c5431a864d001a3ec47208aa504ca1a9474a82210ea208ac4098f688fb706845748467162612941ce914b160e0c6431c84250f821f6c2a08851161e438413f8aa4a1c306845898b070c72129433e82650d4a1b0c35f827b052e163c0b0820b21c1453e15681308c0b18148a6c67905c23ac28a5c46f20fe207475a514981fa19e441983691bb5451e28583388f83119c3e0514583c20a4a7cec2c31f39450e17186eca277295489d8a94a28303f489fc0751bb544f608f82af026144ee2528de29c83047c72051398cb6192c275428384020a0a6f8c2cf1be1425e39f82fc9e17110409d474f840e15043a74e89871243a20aecd7102c2057467042838166045c1658283027136c60b091388f8310943ee854b0f8220ec6d84def9bde1a1a70bc2990596378c74482ee904b162c1cd48239bbe1262389c0af0e2510ee05a8389094a12ac08b82cb0d4a04e421c875108761f123e1c2cb212d1a2e10385950a8217dc41287eb10561f0c41188130f9220847018467094a1b0435f8e170d16122478580c905ce04e289cc20b039d44de2e58eb0a26b02d406b51338b1e1b027a3c7c910263d1a898c58f075944be285850106f544b629b8190a257381406b44c38e06177c1ff84c30e4212f221cc4ab0871423e33c86ea88730e2405a908f026a10e43e28750a2533a9c377512782e6095a892c25d224703dc8484df99bf2043a027c04f02260454003c0070e9203a2890c66904ba1a1a88fc5010ad9447670190a4a20f0b2c883511b85821bdc36a85a11b85446613f8adaa22f08cc284905aa22b18e4361511382c209ea729c0b3040a394a75ec4950261370e35482c10dee3af46e18e228cbf197c71f5111827609040ed82f2a1230804848510f8a8217d27cec6a90dee3e72886c0bb2131442e14790f32213047424c5107859e2952873cb0705962b3a853c49702613e5616882d7154906861ce813f034239e41598ffd17f241b48024f07891a0fca1d7c595075d32862688ca089c31364270856c9c03135c26f856c82af062c0ab819283430e7485381a089ab13642708151029e15b40c641a1873a04fc15984d5060e401486191071f2a19f40c190b12182068226ac2b31f2a04fc172839d0cfa1354861900500ca42c438290c1018a442418086e31c0208cc8739069030e2ce420985411b3938065b5863520d212842308b390632150410c4c8587e618141f6474780fe43fa26ac2b31f2a0b941ce867d2186)))) (q (q (q (ReplayFast.packedGroup 6 0x41d43e5846509061ff43d48bc3052e225c0838df18266370e01c8c5180d620125e1c2d105dd22ee34f84971f151f2e23284830ffa1ea43f8878f1c061f2a41cc1112149001e01a80068f9f0b8c65f47cb822e0b2c14c8c508f8f029c8434405822e0b2c14c849f0809101e334825d059e03dc88844058ff2226a0d0c475095a3ff420381a1009e1f2c73c87c71be106862038475097e10140d044079ffa11d4256840708c2013c73c87cb1be2295c75b8a4d097e0fdc5288345016a042c0788bc30f9d1f2e31c84a31bc6212c70187cb1011101e7fe84751cf2068425f83f7080e045c14c88a1117620e454648bb914211d425f8eb71c7e41448338635062e0cd41e0812b023a046c0858f2b01e237640d3880911763c143a94407834211d425f83f71d6e3ff473c840715622b1c2218a52880f068423a84bf1ffa39e48289067066a0f04203825d059e03dc099812b052e044414e440788ea22cc20341a188ea12fc73c84ad1b8622840d0805114f1370e7fe84ad1b86068623a81a120cd37c621d8a4e9b8710ec55e4c518d4a09d409c81d505e120e65298c51150505363d482f0809f18e42518461082a12ac334825d059e03dc8908e871e9e20e418580351c061e043f18db90276053402747458e8a03a2394c5d10e51369627f8dae98f3172c8a64c51840e02d4165906496df047c0964b2d81020e6a3abc757026d2c06168884295fb08041784a4788ca120a493c4a321e1247e226849891bb128c6f148a184ba2282465c2990d4a4254361489b84060bc2421c207016a41923eec2011ed51e1608f849886831e9c7148fee847b19a407b823d0f0a38a41a087dc8fc3448441c88431c0638a43eecdb90fb7120425847d78b6a029c1e54605837e181438847298bea1ca41ec4443816a119c33482cf01ee110c09d47c78e063e323e1c4371e511f0633c80fd1d620f7c22c47b1894a1b1424283a88edb0b44731474f859639ea345c1170596400a1ffc46504ba3e220aec5df229901460ae805108ea05041ce889a834338fc28790f5020d01460d08051087605740a08ffd1546045c73c8a6305aa03dc3348475097e0e743e08ae708ce0ffc48b891908ea050425f84c1081a042c7959079020e115407c90a100e2008c73883971e4a01fc36e83f287ff0ffc57e9081088604f221dc15d08ea050425f839d087640fc3e3889e887705740a08e6502ba05047fe8e7900a210ec12e8a8f0e56294a21dc15d0282130423a84bf00a239e47fe874f087605740a08ffd1cf2014423a82070d161f0c79588f711f24284503443b8eda097454683ff08751db63818b6f151a2284568474f8f82057221dca8f150610ec529468b96662a3c23385410cd237c221cc3191eb501460ae84c10df211d40a081a100a210e431c8929124e09ec79590a0887310e4028815d09821c0c37c84a1082a11d40a084bf03420e747fe810b020e41e422a80fb0e9e1db42ca85390d161f042068a9d121a243c35287b100e21afc1c38dd91096126436e8b008f830504834476d923e2484850827a8e9f2c5c29c906915dd1a2e2508415149629743d88fdb0712298229cc4a1063215043e0405182ba130437c84750282014412e8e790d1618e479585388d1705740288e7904ba130438186f908ea050408580f101f614e4345880920de1d42345c15d02823ff452b90690d16293229cc8dd11be42844ff405182ba130438186f908ea050421c80510c6a18e429c874f0eda081c6d287cb81e2042a3b6c2cb022e2a6407b829d052e438c523474f94b62b7c16780f7040e39dc088812d057a283a028c43902ba130438186f9094211d40a080510a721d3c3ed8e17040e2a623a7ca57116622d47708a4d13de0424850453982ba05047fe44399cf205760ae87cb0c6a14443eb853904ba2a2c21c8acf022e105c14b90e3147114e63e586350a221db43eb8b2d02ba14e456781170e9e2d9c3ee86a90dee1b4c14b84168fbb1f5c3e586350a2214e4567815d0e562daa3ebc7cb0c6a057431c88cb04ba1f7454a82c10fad1f760ae876d0f9618e43ee88cb04ba1f8418c86810c6a0e7462886a90582388c11986f70e2a104c6ca8d71030a0bb469d4c5182ba1f2c31c86352232045c20b829721c6290a3f0ca7115662ce416582010fc1232e3ee87cb0c721db40ae8c51224629c446688cb152a2954354874f22362a42628c7cb0c7218d43b6815d073a314418c8dc30d520b0471182330dee31e26e1c283223131e620987151ac1314631a839d126624c459c86a90582446c11984130e2a31e23eec7cb0c6a057429c825d08720aac3ebc23302c227e229cc15d224609fc35a82650a721f2e0ae91250f950146167825d0cd211842508f9900a11f2e3b6815d073a1f2c3eb8a8b0fba29543958ea315291f7681f907f008239023ebc7cb0eda29c425083191eb61f043ee85370a821cfc548815d0166080406c806513f2082c73947cb8eda05740d0839d01fa19e413f90c520ea1f2c59690e7159e255c08b872b16d6370c059820116ce04e42a087530eaa3c1439f882718a11f2e0ae820102ba1db413f81a11f2a1f2c16087e106323d6c3eb87dd1c061cfc0598db78272284406b47e1858203f433c9075073a24cc5598dc30166045c2098b35027228843aa81610fa21cfc11582332132036406b821b0cb6) (ReplayFast.packedGroup 6 0x19a43c387af823e0aac7f4827a887704fc232843b0f5e1edc45d823d84ba0b3c11e48bb94b602cc08b82cb20011ede535874f15551ebe21d8465023e0aac7208fe90f5e27fc12e88ba8f5f047c09f8a6b0d6a1a1c7af8b0c8d0f1064713903e887704fc343843b075e1f2c3d789ef041616d415e90d48f5f029c4f7443b88ca120c3fa87bf0fe21f3470185e7073a12ac3d780f71f2a3a54551903f04960c5c21d867f154239141a18eeb1bed1ebe23284830fe2380c3c3cf4114951d36053827a8d0f119424187f50fd6099408f8121055639047f4809d01461e1c1d787af0e9a1a1c31c89f68e9b0ebc049846509061ff43a187f50fd61fcc2a5849f073a231c07989f71cfa0d1c31c88c901d600d434183b701d213c43a687490f6e1d841918daf06b2326439a869f09322e845d582271729232623284830ffa1d0c3fa87eb0fe6152c24f8e7d068e18e407580350d0603a4278874d0e921edc3b083231b5e0d6464c8d5119ae089c6be48c788ca120c3f885e7073a12ac7ca88c711923a243e68e03118e2324537802300d637dc33f8e4515051ebe08f87ae8f0f04fc23284830fe2380c7a68786916f047c72087af883240fc1dd8f1c8f0f3904051809d0242119424187f50fd61fcc2a587f1093e22e445b802301f629845318e7d068e18e401a86870d061e1c2f3839d09561eba530c8b71172047c3df846508de40fc12585dd062e2974530834506ba3bbe032810c90470e3c77745dd88320e3c1fc85dd10453e5623284830fea1fac3f9854b0fe218e47ca4f99816a3bfe3e68e030912121477f4f97866a10b27cac7af0d053e366bf86bd1b4d1e26357865d0f113ab62de8ead1fd1202e24a812507991ebe24f8465082a39f41a387e3006a13c428e83570a8a0c8c3d7880a9f1708147c1c0b318991e8e05a8f608f13047c20c8e411c4e10c227dc43f07b1097e3d1813080cf10fc220836106b61a0c344806709f618e412f8789064d3dae2328f69896a3d9e3f88f5d9c063d027a7c38f07ea3cb27a0c2d721513ce61c785e314293ca62de80a7214e1b52790c7551c061f443f88fcd07a93bf608f80b31bf2405c09d4e4f8dd61bb42e582c51dc204e424084870962377e7aa83d690473fdc41145ad87f20e3c2ee83491e4228542d6832b105128562758ddf1c9d08fe05a8e030f9a04ec11f8a149dd30e2405a8efe9dc31d5470187d10fe23f3a767c2c11cb93af621283171d7a0f22764c54120c5393622880fb1c993afe1a784589d6f299c74a8aa69d0f1aa4487890d22352f2635486f7179139de285871c922f1aa448c8917223539ce0628af69ccb047c8184e638052395627c8dae9c2f13e40ac48998cf22262031c17100c5370e3fc82f0995741f421648478fe21f344234ca99d7e1e9a653c0f7059e04ea12dc15502a2096a61ccfdd0be92f0e7018808959b33343718cb6851b05540a9828c951709fc53c4a5185864212450c2d11c11210647588e91075200e1ad88411ca91f861a2835c8fab1f543ac81348f870acc80247a3892a3b3c6ec472780ba1c9a3c0c6150e2110ee52e8e951539105e2308f828803129477e4121824241ea027c43b0802105c256804f0f0209744ff80510f8e2a023c0c2cb04ca0b941718ca68d0b200c1e4444380e2041a200c41708763ff423a84ad009e296c02884bf158a10041fb8ab908862b3221dce79082f013c20b843b16a61f1c5214417882e1a14174c2cb022e119417484b48e9f215c74a4685809e0b44342825d1ffa296a342cffd08ca013c52d823d87fe08f43f082970d09105e0278417020e019416581170166080409c87259c0a036220bc27f1cfe2b546da81070ffa0194203c7430fb90ba688e87f0853b44ac09c41a1822e105a0cfc4a30c72378a027c407033e06847fe804f04ba014453d87c713f1013e14e82e9094618e40278e1714a90ba654588a1159d0a7688382e9022e0a643a7829d0f4614443f586350f85101e07e867920ea09fc0cf81a1020e01c4035805101fe1cac47e8ee9157d0ba621d8abf0f8e28220cfc19f05d10ebe23284830ffa1ea43f887811c06101a174c2e908ca120c3fe8743020e019415581330126080406d42e98f96119424f872505d209740838a5300ea18e45268dd7149e1f1c4f742e98e4a11941748297075e22ee167823d0fc21a161088635045d0ebe23284830fea1fac3f988130f921fc43e68e0314a627bc31c83470f8e1f0c3438685062e293c21e85370c523ce452683af14a211e44178a568e4b11bc392825d020e042c45a88b300ea03e407d80711dd2227a392c46505d20a5c39290ab0fc11c9645a88b313de42243e390be85d3119424187fd0f522f0a0cfc27f05d103ae0cf80e30efe1c9407580e9006a0d1a174c2e9187222ea652c20101b130e673f846509061ff43a187a90cfa03fc15e81070f8e04cc0328093013630e464cc2ed01b530e616882f1195a07fc85b48bb81fa19e483a87cb020e22ec14b8133112e370a45dc7cb08ca120c3f98813093e22ec31c86c30912105a45dce7f140d0ba67318ca5052e19f417281a119561c4407e867920ea1f2c73f846509061ff43d487f31026127c07f81332112041c04d8e650c7222ec65490e521fe06a461c82e9058a1b8c64c82f285d30ba430386f29ccb23e47e94ca5857a3292731c0fd0cf2)) (q (ReplayFast.packedGroup 6 0x1d0c6db451388363dd2112cf6b00ce119425a87fd0f520b443a6823d04fe144c33e8225141e05847f4911720b608cc287880a8a2719f411e8225027e0c74256871104fe19e4033846509061ff43d48513052e0af450386390e6a1a7c37682c50e99144e23284830fe2380c33e823d027e0c7425687110cf2144c7f48111092e1bb416290a48a2708f433c867d044a04fc18e84ad0e2209fc5038347062e144c098849710161bac2bd880d222d144e23284830ffa1d0c04990ed14150c763c3831c8957127c362431d80ce08f42558db50fe2380c7a0823d00ce12ac6da87fd0e861ea43f9854b044a11942e9874d063a198c18b8a6f0c6a08cc02185128cc7202c4148662863b09fc23285b5063a18e4507474d852e2bf2331c27f02623fa40498a05040244d218ecdb50fe6204c13f858f0b6a0c7414b86c1141d0c762da858f1b6a1fcc409854b0fe2126c07e867920ea09fc07f831d013a028c1e186631c8643e47224663941e02cc5028eff0d7d174e1688066863b04c475e8497063912ae112827f08ca0b4425581170f96400c5ae85df104602ac80044ab95aa120c3f88e03140e029c15e8fe90222125409c84ab07f216d41e5422581fa19e483a80ff08321444237903f0cbe41440868335102237640118393143a1264112912717b116c61038ec88a27144c8a0833e895702d4563444185863ca2194d03f06522bba1dec445083e0c6c011438b879a0f3c1c78410863b183487d431b80d63ad2187cf41154504a67a08a9c81d7047c09480a72289019e23284b50fe23d7403387f50fd61fc470183bd027e119407585410e9a390455582c10262044454184411e7d03ae03387f30a9604fc232874d1c822aac5538ea3058216c455181311016125c18b86d70c6a29ba033cf670d761fd43df87eb0fe2380c1de823d046a0e7409f84650cfa12b407585e70a821c4413d80a7057a14f47f488a10222125c0338683026e198c7ac40eb893e1fd43df87f31026152c3f887cd1c060ef411e80fd046a04fc232874d1c822a9c47288e1114219e40598a8f154612ac878834707f203ac18d831d15423e6433f83451e020f6435f844101ea03cc2ba838b0ba60c3c3f34a8f883211bc81f87ab08b20c5c032834306b9228631a86390a222a8a3a6c13f0e991ffe0aa90ae877b119425a87f11c063d0411e813f077a39043dbd14115390ef607e80ff013a028c1de88e711c62a746ed806d00451a1e15e8fe88b6f0e3c1f744ab8936204c2a584650c720d1c75e8317052e44cc1e743578b7a1b5a176c6a91d0908f61768465047a0d5a21dc25d08ca03dc16787ff11410d5e176843b027e119425a85b70d0e19a407b846509561fc43fa8e030fd63a543d788e711c62a8c20a87e306860d5c3db82c1150614dc2a08a9d08f201d46ed8381070603ec19683c109e92a0e34186351d5a09ea1abc34308ca18e41a38683062e0d5c29b8a9d14c311e46dd468788ca12d42888635049619a43f887f51c061fac74a86830a8222dc54e45b788ca16dc7af8b088b6f3a8c58b84830fe2380c45b8eb68a7b047c8a743bb857a197475642ed827e10ec17683bb0d0e14f41608ead1fd2192c08d82210b4b0584115453d85823a8c21d839d08ca22ec4fd84b50fe21fcc3fe87f71c06152c3d4882714c2044424b8a830dae163c2db85a50be617dc2e5853d0a822a3c17989f7026e1a0424d87fb01e6109401a832301d21d243d94a8f858a0b2c77886f29507125c232843b117627ec25a87f7104e04fc541880b0b1e1b3c2f985cb05c61bba541c63508ca12d43f9854b062e27dc537c49b0849298623289fb096a1ff43a182c11ca604c2463c38f123e0fca343c3bb027e3a8c21d82ed1496298c339cf671b690eee09f843b095a0bb433e871107761a1c46382bd0ce63fa2463c465087604fc17683bb096a1ff43d488bb118e298414b82f1059627ba530c6870cfa12b438881310ce7125c08d91430ce60884117867d0c6a2984129c2530cc1298623284b50fea40fc12583171e0a29dc3e58a4c918f04fc21d82ed118e0eea464ca5b0c72294a463c09305da1a1c23284b511471ff43a190ec911f228c24c468794ae1f2c54c43bb94d6299c52586a504f60af47f483bb0c6a18e42888a628777119424187f310261fd424f86bf0b1e202c18b8f05068e29741258a6285db047c72082ab05da1abc0538121013a028c8189045004609ec45d80fb077612641c783b7041e030c7c143bb9176024c2328445096a1ff43a1903502190bb61558e41014e047c33e827b05da18d428886b5095a1c4445d86871c5612641db83bb1b32321c7c68423151d1a1e38888a285db390433e84ad0e22047c35a868705da2f1424c83b71b550bb6053867d04f60aac04e8465111e0bb445d82f31bde11043ff48bb840e27ea176c6b5095a1c44053811f117612641c783b71afe0bb410780c31df522ee3888baf05da228e1078b9e911f439435a82ab023e0b14451443b88761e1e1608bc8887704fc232843b088219a43c38a6b016612d43f88e0305a204ea3c3c6690882198c23284830fe2380c3c387cb111e27bc2da80a7057a3fa40888495092e04dc1e59143058a2fa2447c11f055639047f4809d01460aac090846509061fc470186690882223c44880230d6a01ac07d810d088a3bf23c3c7f11c06) (ReplayFast.packedGroup 6 0x3d407981150f6d22de08f86b5093e0e7475888c7058a02ac25987f10ffa380c3d48743027604e407a80f3022a22dc10382f101ae0a5c0498130916f234c46782010f6d03ae35a8067027e153411f866d116e1bcc0758e40916f1ad4336849f0bba0b144fa80f70966223e86587f0907f127c50147af827e1eba2eec0b5155612cc16287f10de6380c3e684fb8b963d8211fc4ad0e2206fc11f8a9b1ee22df211fc49f095a1c4411f84fb0bba0e3c35a811f151e223c1038a448bbb2a3c51a44fb895a1c440df8a0314d108fe24f84ad0e221ad405a8aab09660b143f886ef0f9a08fc2e584fa8a9b04fc033854d0cb2047c35a843b16ca2c64168895a8b5b1bb416280b51c9e10dc2198f35090e3de22a6c11f0d6a144c2d6866d08f60aac3ff854c8b5b127c2ee806704fe127c08f86b5087620fc45b8a871ee216b221dc5df087520fe1688aaa8bbb177432cc66d0dfa20fa2eec13f00ce177413f8a688bbb019c09f811f0d6a144c07b85dd1ebe2c2a2eec11f0842092c2ee865915d92c8e6da8b2304962c324faca8f13e92df66da8fef16e2092c59f414d829a1ff2591cfef15dd2b161a28f20958316d41e6495b9556198c41187f104963fbc59f45ad9b6a120c4ae895b16b6118c2d64aad9fde2caa555ca1709652a3e08f82ad1fd12a0e6da8a178cc61fc2508c46308ba2c8a32cc0b508c612bc1a287f11e421f3432c4a039e9a247e60084b2922f0c5418883cc8bbb248c58585dd1605238660480cf18990e661cc8ff29193194c37a8e4891471bf40df48419c52120a414cf5507a9208e24f849b16e116b62d685dd1661204600c801f062602f41f646638f9a380c05a813b027210fc76d443b871e0fe448f8e5a86bb01d4464435b812644c2094c45504b1019e0ca88230252019c1ad914106b60d74232843b093a12c43f88e03101203c489f443b88f23a8c21d8db50fe2380c408880886bb0d6c23c86a9058211941ae849d09621fc48928e03116a22cc1688075021a03c407c8137022204c472680a113dd0d6e4518465093a12c43f88e031e82228c1688465093a12c43fe87430f521fcc2a587c90fe2380c35482c10cc6210418c8829090e0d6c09c48418582210455a80b321da284409c466385821ffc75186a911f2446c33148a39ed60b043ff82d11d461aa423288f1157a2ab488d849b1b6a2b043f887f5040e15047648e030fd6163c36b863501663c2c341443b8d5210ec4a0893f22350d768928a4e86b73fac6da87f50f7e1fcc2a5846514de0d741ad80cd213920a67ad90a30751208e094819500ce0b04357830f227a024c13f811f2062411488d882308ca127425887fd0e861d32411c43b1b6a1ff4892874321da29f221dca7908762d22408c0750c7703c4086430f823e0b0432e8f031b8904a609f81950582019c23288291d46208c47080ff0cf203f483a8811025211e46ed90470c7504a62568e7308ca127425887f50f7e1fcc3e487f11c061aa416089170dae163c187812911460c6476480cf0759245e31a830f0a7204a2408c67901fa41d475186a91022446c472c479208d238609f882908ca019c0ca8823093a12c43f88e0311c9208e7518af31b6a1fc470188229023127435486f7122e3a1c8648e228ab7156c4084829827e0654033882891470c646d94829895a1abc1609045023e40c488d8e73227a024c2328829093a228c258482984fe3a8c5798db50fe2380c41448c988f23b4c086480d81922fda3e5c297214d174e16b8a4a83f31ad408f82931bf207842278eb0832b019c09f85d303f21f2c232867d05a20804059827f1192127425887f10ffa380c3b987a90e863d0417880d901ae0a5c0328093101a065450748c984fe2b147a0880d1c062df45a647cb88ca1f2c8928a8114b6228624e8ef51e811f2e16884650cfa0aac10080b3224a2a0424e84b10fe21fcc3fe87730f921d0c06b80d90d6a024c03288a1032a27fa0fcc5d311c2232407e846509061ff43a187a90fe21dcc70187cb0cfa0b4410080b305e204e409d8297022a044c07a880d142e035c06c809300ca376c501819582c2445c3ec81cd032206540b681f89407281c3148a02942f23bc47687b69193119424187fd0e861ea43f988130a961fc470187cb075e127c52782d1040202cc17881390276035c06c8297091203c403287ab1192285a470c27f11c1287616882010166312a470c46509061ff43a187f31026152c3e487f11c06174c1d7849f05561ad41688201016604e409d8489022a044c07a88e11142035c50b86350c7208cc0b089f6942f024c35f858f0b2a0e9c7ad89f71b622a32470c8bd11821ede06b80d9004a285a2e9c4650ba61fc470187b71e9a3d04535827f15551ede23285d30fe2380c3f988e110462394406830f20de18a43db48e59e823d3452548e184fe1ad415584650ba61fcc3e487f11c0620a4450867d04f63d3453186291f4a2972450c11f083240fc7208499062e024c85a48299e9a297a411cf41153d20462a784ea901b03f475d90c48fcf097416782f28ba7120c258849d15f50c7607d810c847b44f433c82e10d6a03ac75842258b7a0732033c465096a3d9c11282c1063a08f413f806708ca3a8c2e986631b6a1fc43fe8e030e8620e4098878781261d3610080b301ad198e56880b3040e12d43f887fd1c06))) (q (q (ReplayFast.packedGroup 6 0x312c24c4d079a6634dc2f48d3499df08dc5d5405781f6015a66ac087017d32a66838d2f03ca33ba44fc3c106e2227c19d4c878c72267a63dc0fd05c531be07c8e4c989737741ed839a981318641074c0181fa14c4861844920592fde237903f025a041c0858133007a257a500ca010645086618c821897d317647964bc5a026140c7374a1388f6284a265c263099608525d5c029204638bc6d74ba189f2402a5cfcb9f19ca13dc6704b9f89fe13e46cb48419082214a2d0c5a10bfe21225c3cca905e12e1610182c905e11e4e35287930d852df609b8ffc96cb1bfc26044bf88ea12fa0cac195009d2d762fb882b1c5212d25adc6a922522122052d095047d027e04f80a500452c8e33686f0960b141419f4ad1800a03a2565c50521a12b162bb8198955b17ac81346278c4e00cc01b8c7a8c4f31bc01a8cd4842b189c10a4aa189fa00cc6d74a8797e60d646ba4a838a1e3d2a537c47708e6104a526c39507e529161d3900e946b2004385c70b01ad28c66a385ed1b4104f608b80f705aa04f23ebc38f07f21f5a50bc08903510d8621b843f06c1281623284b493eb04fc73f495f892e046c726495b87d60fbc1a880bc8d2f11ec34b48f38d5e0abc36a45898cf21bca1ccc1bf0cf206a42c486ea83f71e8c3f881fb07310f6633183d90fe21f6a469c6b50dd520e601284ed074e1ede1ac83228db70a041474687858e39ea17ac20705ea12ca33fc0671cc2110c083806b1bb1094e129822e8abf0acc8604553822e0b2c09c432b81fa19c483a42d78b7a074e16186d680c30b5c03081d3116e36d43db86a91d1a1bd451883298b7a0b0c36a41d39ece074a120c2e31d1d074e03082d7026e09046da8ac71d1a074a120c241026e018447988f5027e2a8416b86670ffa1ea450287f11c062b2410382f1052e20e47f44241826e018409f82d1154101861948061059622c2030c8b105ae04dc1628e8f00c2074e6da84b31fde127c55c824b15a9018616b82c51d1e0ca4167866d08f604dc3f887fd0f4613ec3a185cb0dfa1bcc2478493092e074c52d890b1212018456f41d3826e0b5c194866d0fe213ec3fe8743058a1e8c2e586f30fe610bc0e9845d092e124c24786fd0a961f3470180b508f6127c195855f01fa41d482382410aa62f6432b86988abf0b3c45a8a571166081c2a980d900ca3bda195c6fd058a11ec19580fd11a61b6a195c2cf016a11ec5268a570cfe081c0788e8a83a7125c249848f0dfa0b3c162866d08f623e447b8a5315a2018607e8259040e1b6c0e98061226a2f641a980930abe0cac77c83cc865322c416b813f058a3a3c3438db509663fbc24f832916191a1e16b82c50cda1fc43d185cb0de6125c09f868691a719b423d8259021a01540e983528d0f1a1c13d48cf82063bda2a9c55f0aa62f623edc13b027210dc3ed47a38f9a380c3d148c7893e3d9c25943d98eaa3b843e8843307b10e6625984b508fa0e6245bc49f096513ee05a8e030f9a198c16284fb0de10b5e03382d7116e36d45ad824b1fde2ca245bcf67116d0b5e45882d7116f04fc09b806715522b2c05a82d10cc61fc46da8ad304962adc257823d090204e2458c6630a9b1fc42a64899823e41c23c4c4951e290c3e3c4830e8f5f1174537475f88ca433a1dcc3b921d5042623c81088b17162c879471388be3b6210cc45f043108fe25288b0847b118c05a8ac4815b02b43894137826e1d7c11e823e8ebf4114157811f0d5e40c433686f51c921b543228dbf0ebe404a11fc23f026e411408f86af055e40c409f80670f5e3a1420e88990bc625dc6df8e909133047c09b86af00ce04fc11f87af1d0a231c22884451c82027487f810c8f5f0abc5e487890f5e081c35780c30166047c7208a8f041e2e1424c83b71f151ebe54b8b6d16c60b3c541423f826e04fc03387af047a08fa3d7c2af0d5e1bd436a85bd04f508fe5348f71047d153605a8aab096a120423e843302723ccc87443d78112383a1ccc43707ad08fe6da8fef1616092c57641fb890212ca09bc1fb01d6153409b8067027e08fc3d7820107311f5616880b3170d0e6608f86b51d0a107420c844d071e11ec28983991b6a3fbc4af8b3312ee0fd4195912f078d0e6605983988f5f047c35a8e8508323d3c46380ab04020e646da8fef16650e663fe874304b7035c0498e40826f1534033813f047e03ac0fd81370b9619b408f86b50a261ebc07e82e104b609640b6852f07321f5425984b51b6a120423e843707ae2d723eac7f10ee607c23d7c1370b961ad43d784b3096a36d4240847d086e1edc1ebc0b50faa0f5a3d7c5cb0cda1fc43e6889915120b3c3d74899816a41042ee41378cda1ad444c8eb1058a1ebc3f884b3096a36d4240847d086e10cc09b87550fa243a43dbcaad04962d723d7ce030cc63d3454441fb81d6019c09f854d047e11ec35a811f162e07ec5828e8508a210645868db50ffa1d0c05982051d1507ee33686b5016a07ec2e585dd164611f46ef41fb8cda3ac41628a17164503ae13f80ea83e30b4410080b303f903ae24f8a03023e1ad40758e8508321ebc24f8067027e153411f866d04ca22dc2e587b7040e12cc3f887fd0fee1dcc3a188270bea17cc2c882d1016643b40fe81fb01b2012c76a807b03e206623dbc39d11a6233c54682d1040202cc6da87f10ffa380c3a1813b0272) (ReplayFast.packedGroup 6 0x1d5a254c23907a7006c4404239828a08e41e98ec111190f4e16581451c6a03c44048e030a9908e671a80f10626106c23d90370cda127c14c86a509520c440088021003e006448f8863058e22dc3f887f30ffa1e3c3e688130f521b146f182f105de18d434b86fd0862057c442887d10ee17ac20a845d068a0f4c3f18487047209ca48fc49f123e202248ac7fd0f5223d6164829915f9231608b8e9c911f029c48b487b8d6a047c2894305902623720a2c145003625420a2c311207e253c0a28955208a21ec33988f4828b0c144a98145122a065443d4305862240fc4a78145122a106c189847b1c6a40dc07888c510f60b3c4478db4828b42c44fa802109d2157c1108145056b0acc18884e9207e094a0a2c2b5028a254215ac2b50abe231447a83050d521bec43d82c51cba045c74e894e93eb27d43bd88f493eb21ec3878951085e19cc4a749858d9e16fa3f0c48f08b11eee2b884f90b32384480844ef89de0d64533475981963172295c0091d990f561a2831907121f843dd83d48317062c29581928d8f427c2f946ab84063c5a16dc64b0d550a9e4c289f50036290c6da87f11c06341c4ff8a0f0eb20a9c16d86c68eb327d400d8a431b6a1d643fe49ff93ea006c3398a4293eb006c5218a3d083211bc4c28a49145e20043f88e030f9a342c50789f5146e02d41c490e9068642c413d8ca7206e27fa4fac9850036290c5248a2f10021fc47018a3d08de27d45128349083240dc6834d0b8036290c4c28a49145e20043f887cd1c0628f44fa8a2508de106408b8e951dd227fc51b8349206d292651e89f5049628924fac01b14863fbc3f88e03130a29244fa90b11f0e27fa524c9850fea1fac00d8a4308c609ec685842f1491342e28886350036290c89080671cfe27fa683cf4d13fd1dde6fb83f08eb31ddc3ac827b0cf20b848a685cb130a02cc16881f1027605b4078825899eb0acc3634ca98546382a63bc981130615044bc4aab86f2104a54cc07f12b513c67b98f40805700ac2784a9785661ffa548c66d16463d943764219894208622fcc5010bf21702043c08712b6030a546c3c11c192a162828f4a804f009c03446cd86763b8c7848cab0826102c223860907e5049e3668f25076e049a53ec6190e2129ce3f485d494cf00d47104a5780963b52093c1270931284e1b889fa8d5b010419e8e1b0e3901f6305807c810317142e186ad0101065635d819493f741fc19d499393e2051a39ec05b01810d867b680b30e761cf470187bf06c204ea327c66d1d3e1aa476f86f50c9d0d0612e834105e51a1e12e86868d571aac79348d58cda3cda468c0f3099522ee038810c909b19b450947938e1612ca2c2c2c505e10ab60958e050e9904ae16890a481d7264c156801b152204ac54b80eb1532194c0d3c6a91c4504ae0758a9900ce069c09542ad80362a440758a990dea2a5c03382ad025739ac160812b1cc10ab654b81a780ce1f1c4fd40eb834e05045488993093e1e4c52b8067152e27ec63b8aab150a0ab445d87f30a961aec0758a7d11a223542178161151a08ac119845d043e18d432b866d12ee1ebc6eb88d3062e29cc1aec68d06b9069e4c9858515221e4c52b81a714ce22ec4fd82ad0ffa1d0c3c381328b0b069c53386bb1326013c4268a96873716141cd4c77834e299c16889929177127c6da8801095e2a3453e824b14e51e4e0d38a670592264c08b8c77034e299c14c81411522127c3fc82f111760af40b0822b0466084431a879298ef31dc54b8ca9109a2a42654cc77152e10bc54684a3034e299c14c845d09621ff43d482c9034e2bf45334c77834e299c35d804f132531ce21b8482834f31dc53e81a718e6264a0d3cca9151a31dc53e81a714e60c642568413027e330467a8ef2834f11e409f810919ea04cc4fd809b0142069c07c810a99eb0adc4fd4ca9a1fa31de09f88d111aa1f0c05190c305663142639ca910e1e014454b47b782aa054412844f189e21eda5fccbf918c9300622984470d352fe65e6835918c522b60338050913f14042df48659b1234540f48cfc8e530a645c246dd81f2300a363c13f1801135616782cb14b112fe165909488871b7c24c440d857a083a00dc1411ffa39e400d82bd0f8e2fe4095d06d0265006e00d84c10e0e1c0c10740e3816e1ca200dc4c10e0e1c0c23a81411cae2d9400d812b02660af413d906908863cac26a8dd9115e013c430401b88ea050479584750282130425f87030e0e038c00d8e791ffa395c5b290690216110c08384d501f2227c011903f09d2088412982bd0463080413d401ba0d201fc04e801f003a006c005840d0462374c36e8e4d021508c622a810a81c71304383870308ea050472b8b65097e038c7fe8e7920d2042c2218107113e3cac83c845501f208c41fb906d1896219403f8dd2846340fc26a840d014e0f0c04e902f0046135c2748e010cc208841298231024e05e428986df0dba1b1c6548c731a5e22b44734c7398e6341c211895881c7130438184750282395c5b280e31a651b1e6858cf503ca34e2071cd3500ea01c403581411cf204ac09984d5092a226415e8e7109ae13a427283111c0219842e08231079a05e43638cf31a9a31dc6a48d1f1a46038c3408237099534d603a807100d6050423a905909aa39c2699c141020d34be16882cd0592261a625c6dd0102)) (q (ReplayFast.packedGroup 6 0x41323e0c01f003202f42ef83f28f4718e421c4789803e006405e473d80fe0f8c39e470f8c123e822d0c6f70b4116c610285b0887b00dc21e470d811243fa384c66d17890f6605a83d88a9b12742a64513803e144a193c4ff064d1c0e0da8f7a8bf315ec2fc46ff872a2fa2361c6f7109d13ee18a84fa809f1aec027468b891a1e22047c08f1049198e72180be8ca3178479c463d824a41b231bc58722150a2e154828a877b106c1de45b385c21f022d8c0b72135144e00e8a1e89f7204405f44df85863ab2193c037064d133e39d873f1c061fdc3ed44a9822e127c14c8dc2887b13fc500443188ea11ec38843538796104419683cc86130c2468281e3188d0c260ee81db18d90c166798d4b03ea313a15ac35506a508e64ed89e70c7227920a2c9b7135e18e44da412782c21f62063cda11b4e17a46d440bf90f6031c11c80bf0df619f427480210abe088415a40c7824e239c0638145003623f416888b08473049c11c84c111f908e605f80c700ce031c0a2801f003208e2063c12710f621aa05fc0c7024e21ac05f8309060a1c3426040c790f6031c18480bf024e1c3c47340c7861240e409380c710f622d2182c0bf0612139426f866d0dfe179446940c78032137c0ba801f018e0b3c172814509d2008405d887b04420b8c6298c43046e315205fc0bf024e21ec47e413d893a10d421e8847096102fe09e8309024e051421880bf016e0c142e584a903f621aa254c5cb028a19b437e8f37058a0f6443c888d1f3e3d5445b4305860a0f4c4354305860a0f4e33686fd11a50c1633686fd09f61fc41e940bf8862006400f80bf095a049c0a283110626133c20584770aca0e0403280b7060a12a2069c7fd0e86034a182c7090622194482288f91b6a1fc43fe87a30e86172c06c81ff060a225a267c3110ca23e0425480b518c6411447888f9063223aa254d04510d510c625484ad081e006400f80bf028a049c27284d70b7e10c433686b5016e319c2678885128e12742ee44cf899e22c40fd82c5226d133e43c8595111910c626b84e50b7e23c4485886b120202d42ca8c66881311dc1c0413d861221ec093813d081217ac4754409895a0d5420881271202051400f801901823efc787413d824e04f444b43d3862222dc6da890b0ca223e2184c12710f6241a182c5b30c3908e605f80b5187d049e0938239027e099427480210abe088415990c3056a1bec72c818320d508f61b98876824f0c144728431081208f4093814507a60c2400d8962861302d42a98e030f3e045c165884300a2081c14c829d0fce024c18443d387a610c6204823d024e05140088021003e00642328431096a1fc43fe87a90a26133c44288630b23081c29dc25d05e5144e1658662899f0044010801f00320b1c431443191ca0c12204d04906090dce23c903686130c4418a88df11863e8c448423d8472049c00d8305047a257423c8967208e236c44482c711890c16182837306110f1e440805112890dce188865d08610c2600d8373078e102409383090ebe08e47008311099e24dc4b18959128e126c18c8dd71b2a1a046b044cf80360dcc1e38127061205142e882390812380426785411f7e367a267c933125e24ac6da87f10f9a05148868876878f0514093801b06121d7c1e389570d1621f21e3c12700360c240a286c3099e126c093837300360c240a284cf0ebe0c4418a8411078e163c34585b11109133e182801b04720dcc7008fd50d52220428981450032335420880b518c90c2611c814512ce25746da87f11c06222405d8552860b006c11c83731c02049c184871120a20c14381896710b224e4411897112ba3fc435282990fe6204c6f186c50c7a18dc2c888af117214ec2f484cf02c21d6c0ac8fbf19d122e614c82bd1b051c0e27484d7003608e41b9871120a2198470087031faa25a482a89568e0713a426b801b0472049c1b9871120a20c143308e0106221c0c49e89610a82366c6d6842319111c0e11c812706e6006c82883050ebe0a6424f84b10ffa1ea45c2430592da258c4b789591b6a18e418287f286e7006c0938239028a0dcc49c86c3926621dc232868a86e70dcc361814508c63f243f887cd016e415a361c14506e6049c11c801f003222e42058fef0fe6204c361894d0dee21e405f80b518d51b0e3528299093e1c0c36148b986e604f40a28463202a2182381c6350622252431c843112810dce1b98945027a22aa1b9c23912ce0144440423d88d64162093c01b024e24840a285d1028a24740fd886e827b0c4418a80a71581049e093891d0e061302093c239028a049c824890f119a24a437b86a9068a0c5420d849910de044405a823d06e604f433c88b8919b249418884d70d761a947f887f3102640fc48c86390d860a5c889905a824f004420d849f093a24a44898f9d17923e1481e81271ba9153622e8dd689533efc76f423984720acc11c84a90a9a04fc132802109d208d41108107030e08aa2a6d053047312a400d8239028a21bc48e82d5116112a623d823908360c4c2549037117112a623d801b08360c4c2a69037095117ae03a856b209d12a616281450022008400f8019095223322a6c145003633d446680110042007c00c886303f6172c3808b22895322c4431423996ca08e4254865912c512a611c84a92072233407b811705963b044b48299040e) (ReplayFast.packedGroup 6 0xbdc002860b0c2e1854301823721260a7424983970682390410580a88683423c171429d800a185c27d86030186021c1f5895b089a00742a88498846f0e3c4ad807f079506e60dc83970179001617b820f057a00120dcc05900ba1c840dc40058312001410cc44508a20432002c237000a0bdc0c48df7030a083c06185610ad616ac6e68fd9017a31ec7f4807f0112022c209913d039a3fec1f5400585ee08dc0c28189041e00142b18ddb08ae31ec02c8a8f017a01fc044913d039a1e042be4005853a1ad417b820f151e047c11b905d05ee083c5478413212641fc19d82e10d6a09942708e01031200140c2853703fe0b14055853d0126070c637810d0892234c3c086bb1b8e18d414f8799144e0d0451a83e7166e2da410c8319173e4044670434185420dac03389ab13720d044c6436b88d22d2a150caf513962d448928a7a853b0a8484982f7046e062463d87ab160a3a9c06182c5015606b414e8495024a021c1b583e98716104a14ec20f03fe3fa409884130126070c4ad84930dd61e0436b863507ea0fa455f89cb022e0a721f4c3e9139211a624d879287d3019c56183e915f10fd651a83e713ca2c4456c83e9822e0ab21f3c8ad137e276c29c89e285430bdc107852520321b9c6ff80a7024a417211bc2f7041e05fc84980c3035a02f402c8237089212dc239847105420b8c12b87210db60f9c29283f51bfd0a8611b846908e612e425b9093035a0bdc0c2820f0186047c29e88250386124c36a87d8846f424c0d680bd00b2017417b80c308b23a9c08f81b988b21b843e983dd097906b6009801d003e01fc27a416f805220548148068800b06e40b780c3035a001454c83e8800b06e40b785250dce126417b800504ca0b8c07e81b9046e06140c4820f1fb2049402e81cd098a376c88f41ad83720014132816f05ee083c0618e7507c20fa403f80a7024a02f402c81ac83730bdc002826505c619e411b818502fe030c2288419083610745cb8b9920ea07a45d486e30bc225dc2aa82a10fb1001611b817f000a06e45cb81e9173106e600285cb03720fa611b82f7030a083c0e6850102de0dac1f48499070a1b243578b5a87d305bc11b82f7030a083c0e68fe906d70bdc10784971fb2021c08f805d00b20b8c33c908f06d6116425d8691082616f43c041b9800a172c0b782f7030a083c061807f017a256c02e8059014e049424c81ad050a08aa0d6c2e30cf21f4c1b581b8800b05bc17b820f018606b403f80a7024a02f402e8059000a20943e98377037312dc209400585ee083c0d681c303122e9c0028b7a835b06b417b82e3046a08dc2ac81850312083c0bf80c3039a140428b83e90a4a1b8c0dc8b7b098a0dcc2b644c588f640da0dccd151cea08d40dc84c709922eac67b41b99cea19e411a8521098a13fc27e862703721da48118cf68c4f39d427d852500ee01ec05e8b81184230a400b805906ce37a46e0864712ed1486808875b1c3e066403d8c2a8a2f344c5f88cfb184e01ec0dc87692046131426490111c6606620d6c189035a2dec0b7811f1e3906b60b782370ab20bdc0c2820f018600a428b81cd0a02047c29081ad10f61ad473286508a430bdc10782370a2e06140e6855902de00a4290817f0c4e0d543278d1319f6309c03d804b03721cb4034464f8a0244f47fd462785ee083c0c281cd023e1d7431385011bfe104c27d87b91ff61abc732864e8f73047c0d6475d8a0214940d64627823e11ec23c913d1fd232846ff4521823e14040d68521088a3c720d6cd131752309c03d849905221abc2df81ad1029148673a8dce8a2f05bc17b820f018601fc0e18005174e361473a83f5824a2092002c559005239543b087490eb6387c03f816f046e030c09283f5000a2b145cc8d131cea20921fac02907ea39d441280e917190fd601480e918fd05be11b8559031205fc061848d092612541ee839707ca0f9c05e8009008e016429084f902de09941fa8d1317e231fc2bb802920221d6c3b08e1f0e92145a1fac3f50ae213e4808875b0ec2387c3a4862703d2343a313c02919d631c428bcad1033105be2c782f7030a062417182350cf2423c22c84b90d221e043d58ddb0dae2c146e086270a2e39543ad859702de33da290c2f70312083c3ae826505c608d43d58ddb160a04c40e18cf917de36146b9852109fe2eaa3aec75d0386344467c81e91b091d766bd875d181e07a460a475d9a1e15e403d902a83731d740dc9011098e0662281c3550f710fd65ed81e917bd0a1e0148814846f156417b8189041e05fc06181b1035e0fd4143858b07ce0a042818cf917de35746c28d530052148411b88151c5e408a281c4f90a06303c5e38c27183e30742908cee8a072e843ad85971af633dc6ad8bed1aa2148411b9022850f022405e801902a6256c29290190b0e1b6c1438a150a063a0a1fac089017a016402382f7041e06bc84981b10ab2062406183dd108e0fd440883cc908f3834423484f8ae2403a423c14108260d54423802900d21cb43ae81471caa35ca423cbeb17de2f1c421c3a7087915660c281890ab2335a412c95b0dce12622acc17f199e39d466d8559017a02244124559972a210c1bb85590dc23372421c05900120bdc30b820f1cea336c0bf8ccf1022210c25d8cdc9087104c053838b1c6e20960f48cd090231eac58247e78512))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5444c44c38c1a261225dc4930dce0fca25cc21f0c650e2e2de838a81a7034c6da445b89ee116c3be859c834713544ca82c71349048e0d28f450346048c24c42d39a5e12e416982d9133112e62e98988896f045c16587f905dd11c602983e308a111a62f4902688b713dc018832288a3022406044438de6181c376443b8e6e289c34a43678a0a0d9c22c856d08da0cfa21cc46d08b109c66b78d5504e23452211c3130f8202fa206c6430d7d100e3588b2320a61c242c143f788ca11745b843f5a12a1b121f2c2c913490f8616582cf14b50dae16388ca8667081c4c042a184661b3c88b427d84ca37ca12dcb8f1782108c5db424f8af6142436785c0846f091475c41d38f6a206440790070a8906e601e8e7682bf13cc28f8544827318047d040878af6179200ec4910261001600e80c3010e00143718f4e800b030c0438349003a001484982f7028211e420183dd0c323024127807507021b8441987e10e3a39dc287815f03a61c42043c01d0dbe00740dc8139095a0bdc06180870cda11ec11b824f04b6113437186fd1ff1096e22c849900ba3f62127c45118f6047c2214237891a1e6a043d09303720bdc09c907f003a030c0ff80ab0dc21b8c36f82370c321b0c043848d092a0e5c1f280bd00b2116422d824f052e04c4049827c849f12b4162825b1046093c25882e10ffa1ea417883331369096e033825b05e21e9c7148a471b6a278212dc067095a131c239424f895a208c25887fd0f520bc42384237803a1b7c37182f7037204e425680050186083c3888413058612dc0438495072e43fc0c881bb0261021e1f5808706d506e600e909301860bdc1c7823703721b8436f824f041e1c4405382d70b7a0f2c1e683e10a1e0cfc547841908de31ec22c424f8dbe1b8c1c78619010e10ea0dcc0c3071e0fdc00e86e3010e06e211bc2f7003a11ec1278c7b0dfa083c15e8236849f0bdc00e86fd151e083a09cc01d01860bdc0ff80ab02720b8c37086e30dbe047c1b581b9049e096c37e847b08260fac24683970ecd096e54989e51622329c3aa873f04b5093e17b813905c6047c0dc83f5003a1b7c84981ff058a19f43af82a1115a26444d8866904ba37bc31a840d0556390436b81ad1fc106e6061801d0dbe0dac37184bb07d612340dc413985c2007400282f701863a9c37186df028203f409c86c3041e104c16184b702c208dc082819082730bdc1fa8141003a1b7c3718ea7000a02ac09c844f16d61284127843887eb424c83f4139803a0bdc36f86e31d4e00140a0844f049e129409c424f8c6a11a473383f5049d11a638884310d3104e616281ff05ee00740a0844f027211a44568595049e1bf456b872b161d04e60a08138896f016c7078fd901160dac1f5448f80fe383a09cc2f703fe0b14055844f01fa11a44568139049e01946e644699342232c4d8444f88d22bd209cc7250272122435f88530e82036221ccadb16d6279c5898b531672117c2a983191e3d093e56c89e516ee1cac588401d85ee093c00e8e7505c6234c22786b501860f743c2440d8cfa0a841fac8ad04710f9e20c8498849f007473a824f211d09f638584b4849f030c00e83e11cea1e240028f43049e053c0b38bd8849f030c00e83e1000a0fd413e8191049a093c3f0427d87ea001400e8e7501860f847a1869f07ce424c17b82c50892112c25b847908de06446e8827d1c1e2d6c00f81ad17b20a5c21c83f9081910e633e81ff13f6104c30885150c6a10e423984c500ce1cd44db443985e210e43d38e29140a26fc4568b1c88730bc43d087a70a9638a45028469115a10e44ed446993962d4c3958abe87eb0414061801d091e0f8481b43e7818600741f08e75000a0bdc16280ab07ea1bac469884905c6050424781ff1d5640dc1b9846f08d20f9c238c4c315d90f9e0ff83e716ee1cac56c43e7899e0f9c3fe87a901ae0bc404987ca88d326944da89e513da0a640a683e687eb030c00e83dd05ee113c75386e50f090f9e45b8db516e10cce57c8b0b162229a422e90c6850b117c736401d800a030c17b801d0dce0f9a00ec0c3003a111c2248dea803b0bdc002846902820a1427d9093018611c423984b907ea0fac4ad88490dd6234c1a7801d00fe2f64261833320fe131403384c7935626bc31489b6898b2a944d88b131e821dac262433387920ccc34244c5a0fe2bd43d18b0689872c444da8b191552127c27844b985ee0014061849307cd11ce5748aed00ce26a2238cf2d106a0e5c87f44698cda234c75582e2880711e403a883487eb114c37483ea850b13ec002909305ee030c0ff82c5050a0f9c34f84930dce1aa435a83eb1e5a256c223834f1802007403f81ad17b20a5c15e865f041e1a1430d858f05e21e843d388131c520fd42018db5148e019c4f04403854e1b043628639094a2d1a1fac2a714822834254898287cf13ec1f382ab1cca047c13f84690bbe083c547816104560a0420183f488d31bac2248457046d0fd611985e30bc2417c89c8e13222e06443a381cc87cf0b8c7538c7b0682177c2f185e1203241d41078161057a08cc11582450436064427587470a120732142c00501860bdc261820f097a058439086e71bea43fc707819084fb424c142827d04ae06b4707429d853a36621b5c44d07ca126214ecda7074e30d211bd093021a06b487f40058186) (ReplayFast.packedGroup 6 0x2942568d7f0c2e18246c486c507a2102a362c5711b0614645f986c51aea1c5466e8e6314e61d6a362c5710a3220e453987ac8d570294256875c8c6736242388c5c847708ec76a45df819a3172278c0cf1855113e03f8c5c87bf361c13ac6111afd029626080a484730d54205420d819230aa052c0a504ea083469684f1047202cc62e80c30bbe0f4c100844e847308044d8420d83fe083465983df000a317405982388afb177c1e9423987be108c35a8e6510760b1408f89cb0d5626c431982f10cb229944df87a113b608e42a5828488eb0f8c6f2432b800a32ca13ac0a5065609d46968201040a2c3a13ac32b07be32cc002827518b90f7e6b783df05a2235422743df93620b340df899084eb02cc195847513c626c413a8d8711e61cb44f3432b8afa34b4195877b07bd15f61048475975e3cc4392427588ea06c436240a5814a13c42608659196615f413a46c394f60144549444f95ea01445884275996626c44d089cb089e19e435582c90402177c3618d6f1a5a423c4f380050926125c2528f1314ca09d2362c1ef1a291aae4e980c3016e317223ac2c508e91a4e08b86c48c8b317425ec1e719f911d644d87a5104e1aaa1efc3df00a21c821efc205169d0cae10289e2811b16042c5808d0351029627880a50d520cac23a84bd0daa2ebc227908f206e14b41ef444f85a61c6a195c4f1014a113c23d8edf1d1e19b43548baf0daa1b4c34986451ea231ec1718e3508b20cac2968dbc889f13c4052844f12fe32cc52088ad1455113e2278cb30afb15f44568af503422afa2becb1103422b62227c6a90daa1b4c284858f1362220443f89a113c618642e582030d8e2e12052c4f1014a13044d88baf1afe104c207834906e60b8c6978d6e814b13042278051014a2c3c56b872b16e902962be875f1b0e1d9c5bb8ad9040e0b2c052476788f60bea3afc59503422b6a2becb130afa2c421efc57b07bd1c962e287251b0d15f62ca8d870cda15f43498a6f1afd1d762098d7e8eaf033c5f947358b161e2a396c9e30b2a272a392c2a7147e16545154721840a2dca385c3fd0e16148a0b1c1630ab90e36513838c8d1319a412e868884eb279c11c88ca832f1a9c0cb82748bcb09741ec416f809605ba1efc3df0bc91c6e1718d6e83fb17440fe40e38a82038a254c2cb09511ade822883a89db195c7f2446989da11a20d6c00b0359144e014869489731adc25c40138026144a38cc46f1f2d1bfe0208a8c8bb70ff437f45d78bb6175c2ef80bf09d5020604d80808c7b047c31e470b88a619d4791470981962f3a383c0b7138d1c0e05980b713ad1b6e46882728cc719ec75f45a18b421844331451f86260c5428f46c99d0a3a4a362c2cb0ead1b063468dd08d23177c73346858b523f7a1eac45f07a919fe0b4822a8ca30b3457e42bf857e37f22c2c7a10b09193e77385f68c8f0b1c0a6464382da07c2319c5df1b9516ee2dd901a8c4f192c38c455d89a2157486f42eb9ade0bac6af44438cf21ad417084428c371acc50b45598de2156437946199092169c7344607865640e43334423862a108a241c8310905163626e858c83fb02dc0fe80d90bea05b4032912c8bf310dc5e145d3934e0b1c4cb45a5816e3cf22c6c4e30bc90fd6101859507e9160e31a908c8ab31aa43884551959a3322154c2a90b49038e1a280e285ff0e542c642fb8cda1a4c2be42f785f634b417b8d6e85f70bec17f40e3840a038a1ecc46507b114f61648afc829b053425942ff85fe349a290c8571e990be617c91208a3f0fcc05f451780b63f6228ac71b0ede2b12270c66d0de50ba61e081ce8287050c5a389c905d22bcc2708abd0ef62d2c03389c905d22bcc2708abd049e27242708abd04fe0b6453c44e193920ba45798941127e099428b8b4b0e0211ec829870915220b7c28a8297145204fc3e184e1056114564e482e915e6145c5a590530e02250449f870915220b7c53c8e6f0c6a050c5a38515169a127c74a875110263eba28bc9c905d22bcc28a8b4d02862d1c52387f11c063a542af8a788a2b145c4e48143168e250449f867e89e304fc65943d9896a2f747044143939228a428a8af302860adc3838e50829b081c0a642e987b22d3428a8b4705d2019c28b42e989e229e428a8b4707b22d345fe8b4b140a1ff43a182e9157a1e1c7ff42e98a2a0ba45a345179d822d2a1ecc515168e0f645a482d1040612a455e84f115150f6628a8b470a2e2d2c1ec819516990f662788a790cf214545a386a90dee1b0c42486ed1682172c16283d88a2f24fc4a086668a2b13c473c8a7889e3006c5a3912516963b0441f8b4c864f264c19344a180a22902142c4a10509131e18c83ac85bb3eac60242a583fe033447042a389a21ef2127c2dd05460a5c16e824f19160c040c18106849f0b7415182dd049e32ec27c84c6849f093c16e82a504120c02263c2e504ca131a127c2dd17221ad412785810245093e16e84f11916397c65f87050b8a0e7464a85150af617e412785c109a2142c2f28cb50a2e324465b81e707c630ea28bc2dd19721ad46548fbb00aa10f41ac8bd28a2b0b7435a914d197a07a40f78c911fda30ea278c2dd197e1c1472f850d0e06170464a857b197a07a40eb8c9102ee3272151c2a319590a4e08f829289c306ec26ac10b01f241aa263cde702b11316115906b025a)) (q (ReplayFast.packedGroup 6 0x11a440b8e1900622ebc0158d7502b633f40fa8d7f10ca07cc62e83b3035602a46b7415b82ee00c2087c10f1b1104e60178e14821f010c1ce8469102e289c66e8e5500663202070c1af1eed037e6c480df010233f206fc03103ea07cc62e832b1add02060bf80319afe00c40408d2d01be36240bc8cfd03b639d462e40df81be00c402183c318560ed46968baf03ae34540da81390fce056c3ac403181be010c1e18c2b077e35d401880811a5a0e7427f87630e721b5206fcd7f1a5a037c04080e11856043c6c4817919fa074468a84710eb1043e04080df04ea34b2070c0e11a5a05e467e81d11a2a06cc0f040e18d5634b206fcd7f1b0e34b466e8043073a037c61581cf005e038467e810f1b0617bc34e900f0ec615c42bb87391b12345404c80771c0d03860178d2d09f20204021839d1caa1d9430781d101c1043e0c0808081c3032c55686331a29037e6c38d2d19ba13e40408043073a2eb45d883c11aea00dc06f8d830bde395419387610eca1d24307879d200e167c2cd8543094615cc2ba91151096214c24587df124e038407440df99ba00dc6c38d2d09f2060467e8e550eca183c5568d89021e11c40ed8c5c810302045f98d2d1afe010c1e184f081032fcc696808109e102a63f3815a810335fc6c3808117e634b4021839d078235d427b80a91b0617bc54381d3005502a66968d87015236240a785070a4a037a09ccd2d05d60c0c13d40df876e0f045d780cd196631741f180bf10162f6424c40a9878235d427b839d155a205c70c81dd005633f40bd8d8281032fcc6968043010213c4052c3c31afd02065f98d2d09e235fc021839d1a5a361c66e84f917e600a472a87650c1e2ab46c48081014a31740ea81e11a2902966968f1b0e7a34540e88cfc8103029c021407d80b61142021c0a50086037c04081c300fa00e4054807f18ba436c68a817d0979043e0e88d14810301f46bf8d2d0072020486680a91a2a01fc09c4081895a06dc68a81d71b1217f47d0813880fb2ebc087807d007e14346bf81c30c220204054407d9afe3374087861100f9057e7ee8fc880fb2fcc86b807d1b06057c28486d91b1635d46408aa113e213ba0afc1c3175e057c2e1407d83862ebc03e815f85220494659410f9afe2fcc69684ad019a31743638d8903ae3e3c68a40df8086029408780df030633746c384ad1afe00e486d8d1509f2057c6c181eb06aa0dc46ba8645028e36243b2879d030d07ae209803921b634540be820b19fa02a40f3844e82bf185c55540df8086043c06f8d7f007208a468a815f18ba079c0bc8cfc8273075462e40df9b0e34b466e810f0086029409c8d7f06aa13e45d68bb106e20de46ba8d83006e051c19285ef0ec21d9422e8db50e92183c3ce87f10a8a1524264851b0a3a16643f18ed701be03a209ccd7f1a5a00e4256841303d604e462e81ed219a075468a41ed895a104c2058d2d03d618742ec83db2096047c5d7828b093107ae3008d8903ba060467e410f8086043c0f581bb007e436c0548d1500fe31740bb84bc83d7010c0878d7f1a5a2fcc2ef815f9a5a00fc03f80a9036634540e88cfd0e7a1c3209ccfc50825043e5f98d870086029466e84f9021e34b473187650f3a07ac1aa80cd18ba04e46c185ef2042057c6c48cfd0e7a35fa09ccd7f019a317403f84ad027236240668c5d03ba383c67e41eb97e60294021810f095a35fc0f58d2d0826102c31185de83d702940218cdd1b0e35fc2568a851aea07ac19284210826179c3008d890f761aec2b387d883d733746c38d7f00862a146ba8e630eca183c3b0874909f2029425684130bce18046c485710b360c6401480ef1901043e6c38cdd09f22fcc2568baf1afe398c087875b0eca1bfc02087e90f3a360c86d8d1503da0d541b281871b121824387840f18ba0f6c0f58d6f1966049425d849883db15dc6bf84ad0826102c2f3860907a2362428c85d4830f17a480f410f9aea35fc2568bf309f2051c3b2879d021e104c1aa83250ec61cc40148d7f1b6a1ff43a184ad08260d540ff809301ae0124034410f8bce185c3048d831b120d6480f4043830e0f7c6ba810f18562fcc02186c5185607b45f9420d81923172021c3df1aea061c021810f86e235fa021cd8718562fcc36283df1aea30ac0c3871b0086053c5f98311014a12b45d78d7f041a31743878d89021e34540f48cfd00b613d2087c1ab0112043a38dcbf30d8a33745f98355014a12b46bf836f1b06032462e870f1b1217a480643df830e01d41ef470d83ae3622363c5fd1f411916387817d0c890f7e6158bf307be1b160678d2c87bf0f7c5f98c2b014a12b40648c5d1afe32cc387800502ee36246b781f319f90f7e5f98c2b030e0d541ef8d8703db35fc05284ad019231743878e371966362468a800503da35ba1efc84319b9061e1ef81870d8d1aae6c4827582f2077467e41878d56061c61583df04ea34b46bf85fd1b12032c62e81d70d891b560658c5d013201ec362c70d1a2913fe66e84ff006236ba0c3cc2b07be09d46bf86ab0d8a34b405284ad08161d640c386228d8b1aac6158275014a33746c383a71a5a179c6bf84ad0816032c62e83e3109e36221efc2751a5a1d5c61542758d5609d435585e707be361c6bf86091b1215c40c18cdd0d8a1b1e6ba803d13f51b165228c2a87bf30ac35583df0bce) (ReplayFast.packedGroup 6 0xe4861803f001209fc4bf80511482003c17b40d192fe09ec04988a911561ad46378f4d224a02cc118875514821cfc0688dcc84a7127c14c84b6849f18d435e864e81db03b400d8a3881db25f41278a3b114e229416c827b0e0215cc4fb82df04a603b22b9c24f0ae628ea16cc24f14760b644fb85739d8220fc15342d9849e28ec16c8ec1054d0b6613f872b140d093e7b58a07049e09fc16c89f6849f15cc0338577054e093c5238a070fe2380c74a855f13ed15de2328e5f1d02281c3a789f68ae709ec0338195054e39ac7b58a068abb07fc2ae8d9c844b029c112456d946236a222fcd3f08be35022aec5ed1b4515264d5806715f10e461c883ca8a8b11bc85c45438d0a073a10ad0930429147e4008b54841304fc10442b9862e029c1c5420984121bec15c8e508a3b028465544038166133c7be42098abe082219ecf6f1e990ade08d81d48213042409642b188060a12104c2090ef61c0415b813f08f61f0c15881bb05d5033e48d833d019a033c6054301814e0c047f4450782c2075222dc067132d0c062da8ea085fb3d7c56a4209a1862a5c3e1813f056e1d1c1048301060e1b8c28f82fd027e0adc8588209060e1c140b0906908b6141a206c595081a3f2228dc7350351141e86f856d223e437227fc313062a02fc3c48c8484c3127424d81428213098408444f995b226840288abe821304246ec44f19a323562174c3bf05d113be4f38b5300a22dda180c273060111a631a846889ab30e425844cb88de1eac45d8fd28993195c11944c59b2609a468e44b982aa053c116445f8bd2350a22dc2a30465107e20c8e84882f059411944038c6a08ca1fac03d14250f4622f8e9a83ab09cc835400184e60002080c41f03a9018e0808062879b09cc33f43b584e6438a199c2731bd908be139822e846709cc119422d84e608b2192c2730ffd0c367fe84c485fb04fc5fb42eb8a621352093c273024d08ae139822a854309cc15042538e02100a05cc0b904a50b061399116857b02e482d42b3874e116a155c4b90aaa1a620abc0ab05fa055a139c2c1017108566b183cc841b11e41da419795c2019c4d340f38c72113a05cc20d055602e400d841681730acc32c82b305560bac00d82bd147e10bc15e801b052e081c079823507a202e42518a3881e7006c4fc8297058e0bc43cf8e031d2a0f4205cc11705961a94349906511960bc41fa8b0101e602e43cf878f20c209cc0cb830d0efe0852159c2ab0566006c15e8a4085570bac26482bd06660a9c37e842f055619b41728297064a1a5c3038bd10c6a450c34f846908ba118c5584325893e1bf4336829709961a5c31a8de3064a113a265c2bd10ba21843334333857a0a9c26482eb0666127c21782ab057a0a5c4ba8a0b140e117410182d1170d0cce17584c905660ccc25482bd093e10bc14b897d08ba13ba199c2bd052e132c19944ef85922e1a265c49f096e045c16586a51c76380c3c788091c7a09cc21b80f30996113a264c2eb05660af415582a7141a260c25ec2010951003e00780110ccd12ee32b868d1521120e0618c3c88e318d42274469893e120a227c49f089d11463248f26889f21047d742b385d60acc00d82bd054e0aac504872b07a110ee038804485670acc15e82a7093e0af413d81950556291c3f9881312ea0f7c6f1443982c21eac89f820b0aba3f8c8044417857a0aac50442ef858e097417743df8c6a18e4288897c87a3006c15e897e8657306c1958d4e876b03f4039810c87673a54075433d8e122f2a197cbfb17960e9c603432b874e34f212bc67101fa095a193c0cb18d50c962fc884a8607032461842f7841e062a175c2b31ead0a2e334841684eb1f2440987b084530cbc385420d857a0a9a0f6cc69019230ca0f5cc17019231220f0c09b1bb23eca0eac11b093102a637380a883a735dc5f683591ae107462dc8618837b0d5420941b79ada001465841ab99ee343c0f48d7a830f016c7d6415b883210e2091c1251bba0202070c1050206116206fc013151e06a2054c7e70c6d0206596803080f3063429790de80870d5419e4031824a1262001c031000601e402181bd0bfe05dc67e8baf010234540ff81e5041e0bdc659404399ba35fc03c80030062010c1ce8baf077e0f0c6ba8c2b0102345409c8f7f028d02062bd81b10c7e1ad4091407980f200c40ad8d7f0102360c0218031000602a4615820d1cea000a03cccdd008600c40018d870102360c0548c2b005e0e745d087630e72026403c8c5d1cea35fa054c0df19ba05dc0548cfc81bf03845f9817d19fa029468a81e718ba014c06f8fac81c30e7428987630f6a00ac6ba83c11afd02060188081030a3372040c0430062000c0408cfd015230ac29286031b0e0e740178ba10ec61ce409c80991a2a01e46f28c5d01bf0f8c6bf4037806e061a054c0a51a2a02a40f38c5c8153029468a8cb3000a07946b740a58b0e0382001c031008602a4001818317e6037c0528c2b0192317471b886481bf00c40bb800399ba02a4021839d01be360c27980031a2a0294615810f82723dfc805400399ba037c08780a919ba360c021839d1f1e000c6158077005e10ec04c4187944e3692087c0a90062010c1ce81c3036230ac68a81390e6e289c432817f0d3a360a054cd870062037c6c1810f0152056e0c18bf28153043c6c48043073a))) (q (q (ReplayFast.packedGroup 6 0x12ea114c0110451078600881e0878f0044402425f8022097a1e1c0111f950ef600885ba83a300440e843b38022392a1d8c01118dd0dce008855a86c3004441d435d802242821adc011100d0c560088554862700444bb43118022199a186c0111c250c1e0088e6885f300445ec42f7802213d215dc0111bb10abe0088dbc854f004427540238022008a128c9db00a22da20b9c17304a109ee6e4866d0e21092e23d869882b711b481d8cab06d2056a11ecf9d000d072e15781ca84631ad473242218c2202e20fcc3b1000d07260e4800683971abc73241a589a23ef20afc79f0f4e380c7148c73027500468288010826f029c003412f8b6a001a076c15f1dd90046076801109d2135c33080bf876a001a010c7d7000d007e049800e803309cc097401184421bdc354841b062a12640889045039606940038011026e07e2008c01100321fc47018f410256239a00cc0ed140a36d44ae401190de221443e886b1b6a1ff43fb87a9104e008400c801f002203b4444823110c6081c05f831508360c4c3c483f30b96443c11e4221844208be22080068443072c0fc9045045e108c110422f81da25244ae8907111211744504221839607e482281a50d520044010801f00320884437888510d6081c0e687fd0f5208c4431908f0412172c57e8ea51f7108860e581f90d5241140d2806708360c4c27d841304120dcc3e74209858a1bb433c82d283f303b41e3896683971be426041a588461bec10484e509ae0aec7eb85c309f60f0c3e141378b7a223a076c0ed026e003a0a0c2c3000d03b681c84e9004203b4822822103f103b627d8141034a072c09b8273214e03b434880be839740e40108a8f0a0d069609b8273062202fc18a84e509ae069448b83c907f217020d2c13709ca135c2e381a5039613ea0d2c4e5003e069405c41cb89ae13942e385eb0826159c09b84e5003e069427f81cb030611ec44e41cb8396001a0fcc653045d073613084b2826f108c27d801b000e029c076c5eb0825034610480068173073400340af84e6201409684e9113202e2003c273000d003623282f9148d001e057827f01da001c00680d113fa02bc0fc8137145a083e7b8880083f32dbc05740ed81a202bc07690b104f503b60068067023e065473082a681a302bc35a8e65000e00344c18973216209ec12e80d1054e1adc4c083d9058a07e2068c00d08ca291c1ef82f8815f001c05780ed10ba21844ba898312e603443fe87a9041e0a9c343827b027e37c4861420f800e03b44c180d10ffa1ea4057897312ea218442e883b130208c413d813f041d08c61638590841f04cc37d90c31cb2060c01c830c81db001c05780ed01a21fc4701820f1e9a27ba107c007015e03b47b380d081db003450689fd022e3a5416a8e031d3a1fc407688011fde28b41258a22815f001c006855f04f6083c17b8a0d015e045c1538ea301da08c46da42f7841e157c13d800d00ce065473f82a701da39846da811104631fc4701812a841f03f433c90750abe09ec003800d10be216c43089751306119406887f30fea1ff43fb854b0fd61ea4413914112f208c429e8299054e3a8c354883b01da260463b849b20c6443c2c785710b9e1b5c31a87af0d060a1427b86650e950346502800c815f12f4006400785ee0c1c068800d085e03b46da87f11c063b04153866d08f6083c00386590766282a003c00d1b6a1fdc41387f30a961fc4701845d093e081c25489ef112622541678db9194e053408a8113015e093c3fd80070849083e192800d1d820a9c24f897310c225d433382c7053205344c040d1801a10bc0768db50fee209c3fe87a90fe6152c22e8ec1054e127c18382e505ee19b425686b51cca03444b988610cce11ec0908981040e083c328824f0b56109418b835b06c225ec2e28f9b050a353c1ae897886c304840098eb31c810d6e2d586671e92105c6a280230026104a068c00d16fa11ec006842f01da36d43fb88270ffa1ea43f88e031d820a9c172866d05a23d34118812b15fa22444f984890cce03ac12780d085ef0bdc183c28304f50bde17b800d085e03b46da87fd0f523b0447a82a685ef003421780ed1b6a1ff43a1827f12ea181c23d8eb5141601947b642ed950604ca0fcc1f922790bae41e90d904650b7e237903f0f8604fc54b8fb10622042c4af82d984e604b210ad13d06b6371a0b3c1670991034622e849b081902761f783f1072a114c1a78e130555003600d800c801f09cc099400d801a09ec0688a09115222ac4bf82cb013a27e416c829705320a9c76086a910763a8c5208a3f00a2003c1038a2b026212548a08a211e82038c2a0875514660d8441380650bea17dc6fb85cb0b1e0fcc10a86d685b30344504800d034209ea04ec0d11412045c006827b1b72380c3cf82cb05b20a9c14c868705e22904103809d147d0b660688a09022e003413d8db91c061e7c16588a911563b0441d8a410b2228fa006c13f0f8600348618273115222ac62840d1a162390413f800d01a227e2141c77b0e0209cc09f90c308f60c1c0c182ea813b22a44558666807f3d4c06d400f92fe0144515809d001a22a4455828304ba27e41de80ff01fa008c265831b00d603b4223810700c6049405585530ea2204c0cf80c305da0a9a006c00d014600fc01c8a2b001e075407e897f1b9a1282007c0a31456) (ReplayFast.packedGroup 6 0x3092052c273019a02946c2404984e603346c2804918b6029673a8d78809b09cc0b080b8809309cc0528c25009233e402680c917de060c13980cd1b0a309466c802f031236046ae81f30eb6165c11d855d1ad902961398435019a36140528d11009233e40f28d6d000a079c62d404984e603346c2817d17de159c3048177036e316c0648c2504e603346c2817d17de18240bb81b718b6012466c817f1b02144c3b18731013604dc050839b18fa009c1aa83590d9a35ca0dbc2730a5e1cf423a80b8819b058413980cd048e33e2066c273019a06dc24781ce848f09cc0db81dd1a5506de1398247017203341eb81b719f1091e13980cd035e34440f4848f19f107ce139881519b106de0f981b6819b09cc62d85711a56091c0668bee848f09cc2b88d2b048e01542bb424784e6159c1fa855f0ae2156c6c0827309fe00e466c81c90106008c06e8c7d00661a54019824687eb09cc6bc82730abe15c46958cd90b2206046c084f3026e0fd46b981470eca1e7481083550ae5164613985711a5615de0ee8cf88ae7006c209457184e6316c2af81af03de34422afc27318b609cc612857104e6073c0be82730abd15c60648bee8acf09cc6bc455f83ea33e22aec6e31b0d156e13986131b0d155607d8057021913962378fb107610bfe2f082fe827b04f47c843b7807201fc272439b876e0e6a2a1c5d706263b4226cc4d909ce16fc27f453d98d20014664430997ea36341ac8d8e860b0c24182453b84e632ba29ac1a9051e3e4a03ec07d031d119e2a08467100514c618386f28a53049c0c945238c6a02fa28ec2c50b120b4a283c16d011a073a27fc14f02a60722176c07105750426288903f02120bb2051c0a3026513ee16d8282825b04cc0968fb105750a461488e2b010113d62a48af488b7116c54d44eb860e1baa16ac0db0e7e1fdc40041a389d6068c4da82d514d113ae0d18aa889d3056c2c3857b03911396029802284af124402b82ba82f303f46e6821708fe05e412b422981fa08a483f44df82c20ac226bc06b0045134604d8022803b09cc00e413184e604c2094c67b025214d2265c0b3016e274a110c22102d90d6e1ad8ea9004513261738d308983023c7da81c8897b030c50e44458b96163c7dc43218642021221fc0ad0e8902ee1c482d10176111409d87db087e20a21b9ca4717ba0b92114c5db083211ac29186630cea08a41b9882e876712e41d943e187c2174a20fc137083d058e105816282b73f9c0e441418282056a250c151094102760a9809c8977072c35b41fd840a07f20f0c0a103c112de05990328947327c61e80cd17a9128603f805b00450276292809c88ff085c11543db95522a940338998849719c4125439b87b60e6a222ce030fe21d543e88fc908663b721ccc28f073106e68a381b91bb5107618388d284f709ec75842a5854a23840648c188767111420e83b288bf117c2ae85ef1b3911b618b84418f2e1eba21cc273174910d61398cb082bf0b44059815f15f910c689280ea884709cc3298dc6800709cc00140c595ee031458a400794a2001a206c40d000d107e28e80068837150c003416382c6001a180c301000d0f362948006813f027c00342e985d2001a1e3c439000d07860f0800681bf037c00343bd879a001a154c2a9000d0ca6194800687770ef400342bf857e001a0e8c1d1000d0e2e1c58006876b2f940034127824e001a16bc2d7000d0d76547800686af0eec00342df89be001a161c7c7000d0ae68418006855f3fa40034283855e001a13bc5a9000d090e2d38006838b0714003416982d2001a0d9c1b3000d06ee0dd80068387070c00340a18142001a0dac1b5000d06c60d88006835f06bc003419b8336001a0cec19d000d026e04d800682c3058400342258b46001a105c20b000d073e0e78006842316e400341c78b5e001a0b5c16b000d05b60e3800681ef16f400340a781a2278c07b821101ee001c0288b4f0b7a029c121863502da0b0c72083bb001e2b5c5b38fe9022e3d04230880b0ea20c5c3c8854b084a11fc0b0840d04ee0892121c0f70d52001c16186d306ae1bd414142119d822dca0b6c2d1161d03de5ba82b9161e001c4f1842f16ce128c39582d115ae09fc54780eb169e3d3407b87510ea6152c3c18161076a0aa431a8211050a2cd42b58075227e41a40c888cf02da10d412142b996ea2c3c5b982b904fe2b5c39589e285732c3c075912513c50a0e5b98051169d056e1128006827f11ec07e810d17fa19b420c85110a8a056c02b865500c20aec33182f9083d02be00d87108147028c1e3403f807e26cc37d803f1366430c3e1803905be09cc09f888321820a0c03580ae807f00fc75182b913b90bc6003810700d60d7215cc01b13c600fc37a89e91b6a1fcc3fe854b0f520804172800701d603f40b0913f0466270431a854d0f5e0ae44e642e5859a14ea01fc01b05ca1c4401f89e313d6127c10082f1134622dc3f9854b085e277422e8007151e27340b083b505621a344e088cf227d0bc6164829905e2127c3d087a7102638a47d78db521590a5e13f80ea807f0b9421885310036278c4f5849f01d60b34100810700ca01d44e084631fde2e1c3fe82970e8600fa1d9c31507661a62206c161045502762c382a68023004404e41098022042204fc011013d0fe600884ca8557004415543df8022)) (q (ReplayFast.packedGroup 6 0x380c7a68a7481470e2c05a4045829e0d7406880a3016a02c40f7814f059a006c0d085e5138611ec33680b7023e01142f3852f082607343f887fd0fee1dcc3a188270242058405f8ec109da07f42d5864909521344189800f04f600440028156829f028c0a7899a83df053c11888e8829f02d405882c704ca028c022801b034217944e18241138a127c2bb40b1808a262c051c14f014602c40f78a031ebe127c2178b3283df02c405a80a3059e179441f8b3e816302d405182cf0bca3b047518f5f1661028e02280a314ee006c0d080b5040e0b4405984cf01ae024c7608a7500ce003a051c0450036068405a88b7032a1fc453a8e0308f60b4405984030276019431d40458146011405a80b1032a053e00d81a0827f165402440a3814602c600d80450342127c05a84b30ffa1ea413f87291335028e00d80b1014502de10380b4816302d416881a101fa37340328402814703440d080450d76179c05a8711037e101455b40458036011405180b31389028e76080a30166270a051c6a9016a06840598207016e12a4058853701463ee42c78f0d10e61aa433c82db01fe196c1898161081a1bcc122819100d601c409ac4d105ed028e05a8ec10166179c0d086a9040e028c05586790b9607dc0fa85e9229a1bcc1ec86811d46058420689bd05420914220830503de340418b8e2507d102c605a81a108ca12d43fe87f7104e1aa410380b10e861fd43f5887110ea3d8c2fa858f0b9a173c78686350d06199475189bd0ff6110427b82b3099a036c399802681471aa42b38445211d011609a80b50342028c09f89c510e6081c76089c3140a1ff43a180d701b2024c03281310236047475189bd1bee018c01182bf02ca11b4022413f81fa19e405a81a100ce053c09f8db50fe2380c3b985531572453417085cb0c8609620a7c1a100ce3b040a78ea31661053e05a81a11b6a1fc4701855304fe2ada051c40b0bce30f42088413029e028c21bc35100d6018a205c0d1187e03f42f38c030e2104d605a81a1040e102c3fe8db5096a12cc5028437090204d44e28ec1138504d609a8443212e1d52221c1a101fa04fc76087ab166104fe49d8b33027e2cfa205c0b5040e1d0c06b80d9012601940078679026206b405e851704460ae600282b8871311342468b9317660e245cd412f825e0f4e0b081ce816b034400d890d097a02d41888472816b034400d81a107a612f425d8aef116e1fc470189a9016a05747a68a5c816b034400d8443135212a420580b5090512f606883d31352006c0d08b7d01a2006c0d084bd15de22dc3fb8827093e2bac1e989a915c608145018eed18f2297225ec0d10036068457583d31352110c571849d10021ff43a190ed1406024c52e8fff1d3211ca221c0d1003606841e98b7d13510f4e06889a9153a006c0d083d3118e2bba1e9c0d1153a26a400d81a11e82380c3f88db515ce3a345028aec8717228c25d81a107160f4c4e2857d0b350f4e16788b10afa12a21c5c98b0d6a19b41e986fd0d22172c2d684a8833f12ec1c5819f13890dce1008372871706840ca84bb224a29dc170815d088612f21abc0d1037e057438841a1937e034457481a115660d5c59b912504fe29c21abc1a1156624c409083538b56134472041a183422ce41a98ec1166d0d4e0d08b390d5226fc132823d00a22c7409b82d701ee0d5c0b0838b0282358c01e8013055e424c6fb828f092a3abc1a941a181a22ba414c81a1137d167e37b85a10acd134605084d08b37006c4df819f138621cc254849f062227042cd899b0532191a2cdc11f0b620abc4dc419f8036166c4de8639137e291c00687f31316204c0cf827f1335166e00d89bf093e14442378635116e1fcc4098de31336107c72044a98952006c59244a993760344572859b155e167c595819509522ca22cfc59b155e3b047b58b288b37034408f8ae50b362ca403381951cc22caa254c0d1125a2b942548311040e2c9a2cdc59b05c229b45be820f1635166e0688ae50b362c9c10186b5023e3a3c2708b2b0b962df458d852f142203b22cdc92d0621166633686e30bc2178c1868696807700e401d81ce8b23047c87b446d8c6a11b2120c0d1048115de14c814c8ae703e4086414f829e054c0a04571892a04c2171c0d105c50e2600283ec84e70e242d241d384e6074a110c2730441136613984d88a0f09cc28344e984e613a2084c273021104b6139812c898309cc26042af84e60aba051c27301450a4e1398292846309cc118421584e608520fcc27303f1159e1398fd6883709cc20d455f84e643ba180c27306010f3613983cc85d309cc17441ab84e606aa12fc27304bd037e13980de8abb09cc7db427184e609c20d6c2730359073e13981ce8ab709cc853428d84e60a32297c27314c9056e139815a82db09cc0b6401384e6004a289c2731acd0bde13982f689ff09cc6b8447584e6316205cc2730171072613981c8886b09cc6b543f584e634a21ebc27318450a561398294873709cc687439384e6357a123ca5900ce261a11dc393221107be0f781f519d904ce139813310160aba040c137010107ce1398cf6836f09cc6bf417784e62fb2066c6b50c35032e09084d6814b09cc10581ce809309cc0668d85009234ac0528c5b019630942b38cb11b0e2e9c0bb8125189505de13980491a56029462d80cb026e) (ReplayFast.packedGroup 6 0x2b2433683df0b32107c2eb433585ee059419a82bc86fb12947a342b786ba0ada148c125052105ce74c817286f70f941de4379837e0e6213cc6b904f10dde0a985428557010415542ff8d660bfa1bac0f707950d561aa841086730d5419c433f86aa0cfa19dc355067500861c1802086e30dec010436f86fa0082198c33100410db61fe802086d30dbc010436586e20082196c32d00410d861b48020869b0d94010434b8ad20082194c56500410c3e2ab802085cb153c01042d78ac60082117c377004108461ba802083f70de401041a786da0082039c073004105762358020827b0d3401040c58696008201fc4770041000e09e800301d602ec4f58361007e00847f787fd0f52031414c89a302420804172835313d103161b0803f00423fbc3fe87a900061944075403f807e02ec4f58361000603ac1b9884d13d1000e062803f0005031605d89eb06c20a6413f89a2817702ec354801b052e0ca476080c4817702ec37c82968177069c31a864b0cb6194c05d813d8036029a05dc6a91d9e08bc09e815d12d62d540e8831301762d8a0aec26108ca12c43fa87eb224203ac84785cb02ba0c94189415d895a07ec1eb413d8d5204f44ee85fd1d9d04f600d80a70d5204f409b80f705ae18d42208317026504f60ae80eb061e09044f4836104ba273400d80a709360a5c00d80a70d52220c2b381d11c4608442e586350c960c4c09e415d939a006c05386a911060b6c2fe8e230c6a15340ae80208bfb006c14b430f80360a5c11789cd119227a418789dd014e126c1b0827f01d6097431386a91106159c0e88e230422172c1898635027b04f44ea41d183a2159a2fcc333180917be83480208bdb179c23845e3905a17d22ddc44d1e0d15ae2b5802083df00540f74297852e16ec01f820d814e10bc1068db50fe2380c2f181f702f217ae7a680ea8bc710bc339820c8b7700fc14b85b9814e10bc20f80eb1e9a380c3f88fef1b6a2004010814316fa1fbc2178325227e15ac22a80f914c207542dc80131079107e23d80a71d6a01948a08021080f3fbc20387fc852f11c4751803f014e0a5c16f82af058603dc31a880b00ce0c5c2208b6c852f0a5c01f42f1864a0bc214bc0a7064a0a5c1fdc06705e10a5e5aa88010fe2380c14b8f4115b90a5e5aa88010fe2380c7a6829687af103c5a280c316c622b40598c3c878330bc4068c6085d7317c61680c917e901b601e89fb00da0c9417b8ea305d50dfe1bf802107ae2f8a1acc3bf1ced0cce6d083591b310aae1e0871c84ab0dfc2dd417385c21edc33c81bf229a085c19984710b0e05cc12a82aa81cf0fec01040758262107c268807501ce039408645e1826e04ca23cc4790041177e10e822a8bb7047c14a45d986fe2fe40104309861206822ebc8d305c61bc2204c4090041032e03880ca87af34ec1ac8d3e82ef0f5c0bb45d5885e11c21ebc47501920f5a2e9c2e30de50e061c080208b9f1c54788883c8b9b1ad401845c7839e14242d645c586260fca2e1c6d108e11706285830683a70dfc0e980208b7b38b40a345bb86b2008210acdb50fe61f242a683190c6a08522dcc02302ca075215bc2af02c20ada1d8c0fb05760ec409845b59e2200822d7c0fb004516b60e78fc702d90d4e19283528b530d74157801303aa12440b485550045169e19285a59806003c36e853581f61342037c06f004112e636084b886930d24010451d8a6a067450b448788de3cac096419f88de106407e86791d76107c2aa854505ed05760cf815c87bf19b480983df0d2d0c3633685e10bc60aae18682aa88fb121c23e8ef51b710346068851c834703440d144f581a213d21edc0d107b5168e0688a7c815f034405740c581a20312104c0d1041115260688548828b03440a2455981a21562169c0d105a50d0606883408b43034463d459b81a218122bec0d110d915de06889228a7f0344535452f81a22bc228bc0d1135514360688af8899b034452f44bd81a22bd225dc0d1122112d60688b02895303444d6448d81a22bfa241c0d1154512060688a6288e70344583447181a21c42222c0d1162d110e0688b1288270344586440d81a22bea205c0d1149510160688a9e87d3034455243d981a2238a1dec0d113690e2e06889b086c303444d9430581a22622163c0d1135d0afe0688998856703444db42a181a229a213dc0d1162909160688b10841b034458441f781a22a9a0f7c0fb07f106861bf8020833f0c943f782bb041a16441de415d81fe04c43f784d082af351c6c9800518d5053e03a802081e73cb401040b782ee2fd41338be6816b05840c940b184020b92051c53f021d011628685be8043011401080a3016a006c32c81a11336270c23280b7138a0a6405889bd08e2144205bc23d008902c600d81a1008a196401089c308ca028c4cd80b5053203ca022c021008a2702010c021008a028c55a80b5003602c459e82cb0342045c24f87f911e902c600d8045004202c47608b3a8163008402281a100ce24d41784021816a02c4165801b034208f432c80b708ca065445884a91142008459040b7847a02d4058872b167d02c605188e901620d8455c40b18036068405188e9016a06541888ab68147006c08f80450342028c4e08b7d0a5e2cbc13f8f5f01d5028e05a81a1023e067c05189c316fa14bc58f8b31017636d425487f102ba)))) (q (q (q (ReplayFast.packedGroup 6 0x34192847b002a01d43ee899e801b118c2a683190c6a0d8c29b824a800f001c192800d01fe00e40888db50fe6152c035814f00e2008c00984df032d00e6003832501fe003c03584d0801b11bc32f881d207e001c19280fd01fe053c1fc80130085001e2568015001a034c12380071166003c16c80390236135a069c4ad002a00340838a5880c30184069410794b606544c340d3895a005400680d3048e041a069c52301a605ac08381a30a9a11e475a41a3832e03dc16f846d0bc1065e5618067133905ae08380d31d4604465698067133d034e00a80d302522b545698195133d034e0698db50fe2380c00a8eb5020e11e40cb816b0006081c0d18ac3134a0abc088812a8347126c0ca8ec9068e26742c783170bc105ae2108161041614a2069cdb50fe6152c75a84df08f1018606984ad00c20052069c47b095a3ad40764015895a034c1ed8015057e10bc07884831ebe102a099c0f90a69034e0838015802a034c161840481a70f6400a839d0212034c2414015857e12b41ed8133002a1012099c4ad07b610bc2418065029e36d43fa87bf08ba153418c863506c614dc12440d3801e024c03282bf0166034a094c46f1d6903c623d8eb481db0afc0068986815b143c19f4057813e0054217806100ae2ff40564061813e005423d800d1d6a373452780f110021fc470182d31e5d015e04f8015085e040c0568061013e0054217832508f619c407f8057003a1554076807305ed03b6338847b08b2027c7f782b50fe6149c29685330a96092c0948635058a22c455d8285158d015e032809309a201bc02b8fef04721ff421c8ba30e863262030c09f002a10bc192847b00c200e404d80ad0ce203fc1db802300aa015c88285990b7502b6006809f149e294c40087f30a960584158814e80c3019404f8015085e11ec006801d00c2293c529880108ba1fd43df8c9b06863b1c1a4406188f619c4032809f08b2101c1a44015864a11ec09b80ed055e0b0c2ad80fd0ce23ad4228849100c2095c331803d077604ca006c00d046a00540568241134d02b600a82350482027c00a842f05f9005604f801508de3a5c4848197090d005604f801503460b3c0b5829f0f2a0784482890315a611746da8e9d08fa1fc43f981110226380c3e48131055e329c0498ac3064202b20f0c09f046a019c730800f058618f20b5c09f15aa2b841fb816a8347027c4d2899f08ca05ae6da87f50fd6148c890412d847a000a006c235001a04dc157811101da068c04f812d059e0ebc74e8ad2825b1aec4d28c87025903b6157811b026e10bc192847b0b52075422b866b0cde05a40b58dcd07760bdc2f0833f00dd003600a809f01da1af4006842f03c223bc4768143133a36d43fd8441059e1fc401a8e9d1c06044c21f8ca683c316540b2c6590005003604f801501da1af400686bb158620043f88e031e9a04b2076c09f01da059456183af13390596076809f093e10bc0a1899d1b6a0b3c3f98e9d1026122440f80be81db027c24f88010fe21fcc3fb8e030f92204c41381650cfa10bc29186bf0912121435086a31b720ea44cf886910ce0c6418f845d0cb2000c10380ed0bee14642a341658a46027c40087f310261fc4701849f001a1afc2448db91349057e04982f6825b269400689a6802b057c2378165046a0c940d18fb1002a1eac2b9809b0b5d005623783250a22193432f812d045607542c8801500e904b62378511044e0804096810303c108062378fb1207e01bc0d6c1370085068e04f83250a2218d423782350262044408d81d51f820bdc07d87ab00de118c7f787f10fea380c3f58db9224226920b2c42f02bf027c0b281a304ba2b4c7608ad502be267a0d1c25d046a027c24d81ad1b6a1fcc40983250402053416783e1034607dc05f858313390806001825d064a06b4188809f08ba097411a89a503462b8474e80bf091211a20d6c09f093608d411e82410006068c0a64165813e05940d6845d1f12269c04f849b047a0bd400141ad846a267c56a83ff04822b4a0b2c09f02ca23dc1668be082cb027c24f82f5000605944cf819506222b4a0b2c09f08ba36d47c487f50cb21fac14589a4813f027c52a83e902ca2b6489289a082cb027c52a842f159e23ec4d08f4d0ea205842a5847b03ee075405f820d157d027e47d83e9013e10bc07f8acf01fa2ff423d8659134216ac6e681671176080416880b30046053c19f8013157e06f418c8d8d1a760014631409f89f206b407f88fb01fa004c111809f004604c40388165117610ec24a8df70456106c23c8337066a086c2cf85c506aa0dd2111c06b1bee018a0d6c679035a05c411180530572041a0d6c1ad01790ade07f84fb02c2134405c427b8416000a106c5730c6a0a140a741f788f616ac15b82af05da3ad2075c16102ce16b205dc02120e60dba053c03f0ad61a62001c0030176006c05380eb088a083413d8a470fe2380c2f5801b014e02ec0758445041a09ec52387f11c06000c23881bf1e8207da14bc34907d9083600d80eb041a000a075c399000603ac05d829715be006c0538b7900ce119416188a116ad0a5e075801b000602ec1cc847116f206fc21840eb8732006c00180a707060a5c0df80eb032a3d347018b7d0fe2147a1c1c00305a2000c39583828733006c2dc80028707006c14b8003014e22c40ca88ff15ba) (ReplayFast.packedGroup 6 0x1634292809d010e013202ec5b71cb6113402e834f017a0a9c358823a82a304dc13b8390827f390400340d38ae20f2a067c1ad026102960f681eb03d231140648c1081130b94001407f8c42078203ac50b0a0a01d203ec01b0025017e14c813e80af02cc383403d8f5604cc0ef401382c2004c1b2803d00ae0cc402f80b90262054c08e81ef0575017e19281330f55015e05f850f0556017c00e805680bf058401e850f055602e40a9807d00260d341b281a70b0e067402f840f0e3a38c4526405f865a077a02bc161007a143c15580b900fa017c26e862d0c5601fc02b81a90016047438e86c90de501fe31782a880bf058401e850f055602e403e801306d20d341b2805f02a60c1c03f858b142e06a42e2811d055e103a03fceb106ee064202fc50f02c200f415580b900ae0a0415440578a1e0aac0b080570dc2004c1b4834d06ca069c171801d08b209340c8405782c200f405c81530a1e004c1b4834d06ca069c02f858b040e002c04480d300ad017e0b0803d0172054c287801306d20d341b281a703360a2420e83071cea034c22c805f032101f601e81610556029202dc00507e500f603e803d00b6142c155801306da0efc35686cf0ba901f602d8013007a0db41df850b02c2007403e83dd07c6003c03f8005079a410c2d6407f8ab604c40ec811d0d9e144405e800906b101f602d850b002600f41df834d00fa130c288841706b1016e009803d06da0efc285834d06ca069c02d877906b2002400580bd00fa16fc2ad913d04123ad417183c080b7004c01e836d077e142c1a681a700b601f474b85be80fb15ec526405b80fa004c198836506d205840c881c300b6054417b407d80260cc420c803d06da0efc285836906ca069c0b0807d00fe0f740c784a102360e141f386cb1c7d01fe20c8bd7024a3a5c1c2407d802600f41b683bf0a160d940b080cf079a44f42d6403d877e004c1b2840f0c22183401e83590832004c1b283bf081e1844306850b06d20d340d3816102b601fc03e822080ff058400981a706ca0d341b4850b077e103c308860d02b601fc060805b031d056e5eb80cf0522056c22c8fc30265056e11283070dca072201ec0090016010406080ce8027004c109820b02b600f472081ad0a1e14420adc16103c60ce40e381ce807b082c0098161007a06b426981c702b500f61058213002605840e782210a1608943068043007a285c067420182c2078c10080b88417082c00942138026058410582e8841b125c08f83408027006c1aa81bd077e04dc720801281a72e0c5bf80c91715004e0b081370172004c0a980d28027058409b80b902a604dc00e855b0026037c31b84d3041a0cfc00480bd1d5e111c2298eb50ba50836237871903bd06b602081ac840f054c147837903520b8c26983c284030cec19c800b2049078e0208137067502b632e80ac83c315b4001405785c602a403180571e860be46fd41df863a0bda0eec35f08660d8a0edc2e1000d05de8218006816f02dc0bb82eb04d207aa0ecc4e108e1027e2c5809e83af13cc08741c982aa054c146800704e2072413482671a1907260aa8153051a001c2788270837731a463285e918cd068e23c846f067d065e6fb838082db01cc0b6418188aa040c01040b5829e02d20a0c1af037605020b6c06f0045056623c8107829e0432062c0c5004101ee1c081bd0bf101e613283cc80e305840b6406d881e00ea02ac43d191d00ee01d8c970a7605ac0388c9f0aa201b401d8c9703d2324c0bf817d00a901c60388205000501c60b0803b192e082c64f81c9199a17ec0eb8cc880db058401d806d00e2041c03c807a820f07241e2816c80f7000c01d816100e20e740368537191a325c0ff818902fe2f54649802903ce20543b181e90e7204e406b87430bc501c60b0803b00e207240368c9702fe324c0f281e90aa101c6036850502c200ec038860b02da0104021834a80e301b47f18bd50a0a00ec0b08c8d192e14ec03881c3181a01ec0bf828719261d6c3b081e91c3e10a4664819704d22b32038c06d1fc62f54282803b02c2323429d816d050e01043bc87611e76010c21085c908521c5c1878ccd08e21aec367829f1996041c27e864102aa1894141406d807605846468cc509e6060464f81c902da1de428583c50082010c7d48159199a33243b085fb1ff61c5c0368fc300e106060c0800e80e333340ae842102c2323466284f30d76090c3678071199603143208625054d065e0cc829f0ade1aec2df41818416070c6638003198a17a46648acd0076325c29d816b858a09a4041c55f000d01e630a8ccc80ab33145ea8255198100ee0078083007606bc64f8055196e327c05e805b192633340ee86e31991015605e805b03b2324a01dc083187a054c7c78cc7035e327c25181db03c6077c01d81b31926332465b8c8d00aa060411b84e900f2385c0118ca304ca08d4109875a82230d2c0014107992e09ac65140eda29a001a04fd01907d501d622f861f0005005600a800280e30dc4036802080d7057471f406186260faa02bc67906b5005601f83291d95001e003801b013d003617180c305a6317a003c4ad002a0184003800d00ae03b2006c061000e0c94032806b029e01c47f782bb0ffa1d0c006807501a704dc01c4075802a1f744ce403980e201ac17b400d9fde1ff43a187f50f7e)) (q (ReplayFast.packedGroup 6 0x21443ef87eb050a448423c8991029e3ad2051c01b13ca18e42308015040e264489088450f5202c2042c0bd052d0166000801b025a0594277401f80b2021405188010fe2380c7a080a302ca04b4103801510021ff43a187f11c0602147a6874d08b6007a051c00102ca04b4042801516b2252c01784650212098425887f10ffa380c3d48f41040e02c45404059810a0054051872b000206540b2820714fe3d3470187f11fde0162051c015010a065440087f11c06028c1038f4d010a059400a82d110021ff43a187a90fe2380c46b88d901661db4095874d02760454089809701ea1c8c3c6826281471fcc40987f10f1e380c0ca849f022e0b2c12988091c7a0a6435286db1bc5027608f821f03b20a3c0c781b3034d02160b28084811b03f4094854500860d8481b4085811a119400a8085013a0a64291844e813b00040468465002a02742888ea30c6a222c4e888010fea1fac890819f132d0276000846504c212c43f9854b025a274405289e0810b00040468465002a0274042826109621ff43d480a2814b137c02c40a3825a081c0588996810b047c20c903f05b204c47518317005e024c40087f30f920214003c387000d02760468207013a00541b98001131a263c3148058813b047c81f846f0cbe033c02c408d825a023408f820700b205840b182bd019e40fa046c12d13da00044e7805d002901fe000801b0d85005600d801502ca013203bc0010372080200ac07700fe005404e88010fe2380c7a68165054100560008077011a000403f80770146144481f850f062e11bc192849d10021fc43f98e030f923d0408f813101263ec41d582290086005425a40a38002006c130809d10021fc47018f41025a059433c82ab0392177425a409d800202360b2850c80ef000403f801b0cfa1194046826109621fc470180771e9a3d04266812d0cf20aac0e485dd0a5d01de000807f00ce00ec232808d04c212c43f88e030cfa3d0403b801b025a089203bc00100fe1194046826109621fc47018f411e9a19f403b8058811b0004033846502120b6425d88a1023d01fe03f812d056501fe03f8305011a15f40cf407f800215f404681090a2218d481f816100fe1fd43f5823502ca0ef423286690d0614dc144827b0206064a046c00100fe1fcc2a58517058e05941de87a300b101fe00088010a2d01de40087f30a960a8424087a3042a14fa02ec9151001016613d81110169014e0008502809b000c1c540398952019c25a402f80022d6403389d08007000400184bc805b10bc239400380a20912000c04d0036000c0168137000202741ce807f018e30d46d081610362339c0eb8d1c805b034c2f6832503ed000e0018137064a00e2001c161000604dc04e8ce700020e7461a8da109e6043c68e858701bd000e0b0801b01a617b43718137000202740a880df0472003c23d80f104ae37340c08137000202741ce8d8f185a345c0518cde800300040c48137005e000411c809d005a3b0c0d880030b6e1b8c05b4003813a04dc7618501071e0f240018151055e124408e80bd0012005c02c8351060e01742928266805b030c04e81510472000c000802f026e014c03b85610d1a0ecc25c831502c205fc2178417045a0cfc318802d011a0f3a03bc0d3015d014e2b5802f01a602bc001402f847202740b08ce7073a04dc0a88c35005e206c3b187390272026468e8077035100060528001013a04dc0fc82dd00a6097a052c001013a04dc61a8d47013a0c9a000c13700e2006c0528265000608e406985ed0d1a04dc04e827d054a027400040a5813a04dc05283c90006034c7fa801b085e17b2052c2170471000e11c8003013a071c0b081370172085c1e54003826e000a026c09d056900b604e8189009a029401640c588f204840b680c481a7027407b82ed0282034a176c0f704cb04dc1e9412f8ad604f41c040078b9a001a001c12f000501362f3804c8403099410042e98bce3e820dec5e703790b962ef8006813f099404f42e38bce103a075c5e701d501b62f3806c801b0994006407b8bce01ea170c5db000d0b7e186800682e7001c2f3817284f309e400342d38bce171a10ac215000d0b0e132851c857f179c2d642bb86a6001a15cc5e70b850ad6180800284830994120417982f2001a065c0cb000d01162f3804485570d5c00342a984ca146a14ac5e709b1034613280d08527099428341a58bce0692114c22900050a3e23f8006815f179c057428d8526001a145c423000d08c611880068023004400341cb8396001a0b1c16300050a261e380028507179c17d408d84ca0232140c2a9000d09fe132837a84ef179c2ac42718aba001a133c5e706cd095e13282d284ab179c85e424d84ca4062125c5e70709075613281d4848f179c44f423d84ca168211dc8d3000d08e61ae8006846f16cc00342258b36001a111c5e7220108862f38ca0843f44f4003421d8bce42ea10dc5e70771085e132858a8427179c86b41218242001a105ceb1000d08267ff8006840f09fc00341bf837e001a0f7c5e71da107b66e4800683d7099414741e18d72001a0ecc6af000d072635a8006835309940d441c78c16000a0d3c295000d047e08f8006833b087c003419b8502001a0c7c217000d056e10e800682a70994171409d864a01f481f85e101ee07dc0b082c0810f066c003404d834a) (ReplayFast.packedGroup 6 0x380c7a6813880d7037c03580b78512121a035c0f7093e04447e887f30a96119409e8639084a0c5c3fa86bb016201ac0eb81bd024e0cca035c27b0bdd017609c8f4102f1015e03586bb0162015c1c98299031a35a40468d25042604fa02bc05d00ae2794252806b011a017405b8a93017e18d41b5818d1e9a1d441be80c7812604fa05bc06b011a017405b89e504020a6425f405780d6097402e805100ae1aec058899102c2081c1608299008606da02bc05d00d6014412e8057040e2642035c04d00bb01ac02e807b9ece2002035c05d00d6047c45682d880d701ac35d80b100f606fc150407b80f6017205bc6bb018d01ae02e88010fee209c3fe87430d7602c40c6808d016e172c035407b894a280a035c23b0892115c777824480bb1aec058806b043e0224252818d077a221c4eb84b300ba1fdc0df8827016e01fc2e5853703da08ec0b0844908ae19dc772810d0502437c065819b000a026c83b406b831a12947e887f7104e1fcc40986bb0162022410182650472172c29b807b020e1a9435f863500d60512083c23b0892115c083407b894a06340448239040208ec0a7844908a6008403e807a8253063413a4119831a0df2085cc6b1a3a03960f38d02808706f403e804280b706f402d40e38a120602068c1e9016d033e28581808193142c10d81ef01e5017e69084c907e9016e15f807d0692102202cc349057d00be2b381d10b1e00ae2e580b6804f0b3400088010fe2380c24e808d05460534015829f0f321cbc50181cb10021fcc2a58ea3024204fc1da89df09a2024c31a821508ba011c16a8027084d00ae11a8e3d1d4605841da89df0456075431a854d01ca0562000c001005600bc02c82cd054604dc7af8ea3027901660a882cd054500be017842f027900be760802b00023d7c02c402b803600040a1802b1d82058a015d125025d0006017800100560bc400d8325025e1aa404e811705963d04156875501260b6c0b0873f0eea209c2b880bf003a07f414982450cb6034c03283131bee016c2c4402b80360422000c02f000200ac02f82410251017e09683fb028100ae046814101660b4426780d71d82024c094806704e10006017809d005e02343548ec100561444786813d039a00042c7845d0fe21ff43fb82831c061ea441380b70b96034417986811e8204da015c02f0c6a3a8c000c02f1d8203f4192808d027a09840e6841508ba1fec22087f10fe61ff43fb8e030e86209c01585cb000211e4086806500de01cc0af80da800312b404681bd00be024c2b880c901b202ac1f78000819301940648df70aa60fac09b80e3019d017e3c980db015600040328776805700d404680b704ce13dc02f8323005602d406c80b3026d017e25387b30f6a1d2440c859d0d4e15d43e2811901d100be0d380fd0036050c02f802f021600ec0de8478818f02c40df405f8036050c07e842f039a373402c87fd00ca1d0c1224015818e005202bc05f00290006000805685c70004174801485bb000456542d38fca00520dec001037a005215fc01500020b8a075c00101d60052139c273002901b600a800100d90af6000833a8573000419c41bb8376005205dc00101750ad600085ce80f7000403d801482e705cc00a42af800241ca155c01500020b4a153c01500020afa152c2b900290a8e2f28014808b00540008044852b119c00a428f802a000414a41a5834a0052144c00109e90a1600084c085072d7400a41cd8002073213ec00109dd093e127801484f700042a4427988060052130c00104c109de19e801484cf135400a42659ec60052091c0010245098e00082830029097e887801481c7038c00a425584ee00520fec1fd002905360a6801484a7423400a4251802a000412a424b802a000412542478002091c00a408f8002023a122cf6d002908fe0008e7684733b2400a422da1da0052111c0150002088a110c01500020882114c539002908968868014843b0054000821c8437086c00a42138002084c00a421f8b620052102c00120b9080e7768014840308fc00a41f99e0a00520fbcec5002907be00a80012039078671c801483b3100400a41d78e2600520e3c0010d1506e670e8014835307bc00a41a780022a020cfc0011181065600088bc831f164c00a418d8b2a00520c0c0011bc200520b2c0010e39058e0008b5082a300045ac414380022d4a0a0c001131904f600081428273000428b41378002273a097c001139504b600088be8253000453f411180021432087c001099904260008a7a81ef000425e40f18002250a06fc0010975034e0008b42819f00044e340c58be2005205bc5f3002902d62a08014816317b400a40af80021032052c5d10029028e2fa8014811b080c00a4089840a005203fc5f70029016600089d0808705742164013807e01bc09e812f0026008200fc5230a99005600f81650002016400a801b0086272c3958001002a006c02189cb16a2081c892807e80871aec00d808900a225940468043024e058413d80bf031a064c151820721650236044872b0029022600084a5002a006c43f89e50146094420c903f0a2211bc32f863500860a646f188550f520bbc046899080870004237865f0a22193481f813f0082010c05282a70112006c009809b01890296090841903c209e427283f88147028c00d89e50c72118400a88dd10a6))) (q (q (ReplayFast.packedGroup 6 0x1b840d187268047001c23a8c41179a0a7c0148e468023000c04681570392047c37180108043072408f80ed03b600461028c5e800f006c000818d000e012435d8011048e160428081ef011200841fa817f035500460008089004206340038049036e0fd40d8801103a605f41cd81ab03e61b8c0f28434802300040018007031a01240448057062e142c0948585002100860018001031a001c02486bb004206042bf81ef005e0afc1f980ab00ae06f401f808d0046016c03281c10c6a036450c8252804700040de856b00ad0086000818d000e0124280850900ae06f401f81c0802702944e94007800e000402b805d0075001e000800305321aec00381c900ae19b40c68013058a0b9c146808700421a341238d65037a029a010c0010d76015c336818d049209440168d6480270004001805708f60a6400382310cda063400986e30042008c0128005005a368c0dd80551bee05f40fa8d0080ab00040c68bb901c211645ff8133060500b601781bd003100960018001011a015c336818d1a822e7401780e100b5008e000800300420a6400380130dc6015c0c68003011a15ac0de8d411b4605fc0028d0103ea319a010c0010006001c14c801300ae008434680be8043000435d822103b6015c11881c90492038c2c0857f05c2089c172811f0b56437c2688175000a024406581908027000435d8057039219b414680870026094412382488027000402b818d176a364401780e100f5001e001800100ae19b40c686bb011a11ec80982631a9e369c0c4807a8007000400d80070042000c02a84428007000c33680230036001c0098f410715008e00080070d4a12940c6800308f6008c0ff80248027000400386a5000611ec01181ff002500963a887551026209c01281e08027004c400402380063b040b08003003601ac336847b000601640168fe5054e06b4215802308e500b60008443031a000c31a82ab01261c7c01640598002001c221818d00061a94252856b038218d435f88530e82058415581930126019402c407b837a15ac02d406b851e000c0758001000611ec04981330112043403282d480b3022406d405580f60aca026c8010001004e000818d093a1fcc3fb8813104e1afc12784aa802319b4747821c800f00440038003003610bc2398173046200840b08099004615ac00982e509a1008e000831903c602240de8d3a8023001c001801b0462008402a848d0046070c1118083009a06f423d800f0b320014008404d8006001c00d8055091a0d2402640238002008400380030036110c0c6804905361e64513816100460174618881b19c9008e00080070006006c02a848d0042110c0c6842f08e608c40e480a1013606bc17082ff033a056c18a802300260c640de82bd1b2d01560008021000e006c10f844280433b04001400780063b0400381c9023e01542bf83e7004204c202ac0070006059c0c040218002127401084af0fe61f24003858f0126131c02a4021800e00841238003007e00e633680e30d31008600080070af603b440087f11c06008429f8f4d05650086000800310021fcc40987c9004200fc124863503b20c5c01c40218ad6000a003c11f05b2001c01084ad037a000c336803f0ad61a6a010c001004207dc02c813e80cf00048458d4080bb00bc0de804d8ad60062003c13f0002008440087f30f92024c0038317075a063402c40078002024c01088010fe61f2424e80032076013402a800700b3000404988010ffa1d0c11682b2800f0004049818d05a6096c0034055800220043fe8743045a0b1a026c001000640ec04988010fe618d4346868f0072153408c84128073053c0cb40218516000e000804d0042000c01c846500ce3f243fe874300aa0824049822c80ab00040108039095a015c0268465000602c40df85210a7d00e6000802100a20132001c021003601347b5800280430004026801b0006016401084631141008602a80390aee008202cc20700ab0004150804d0036083c001404d877a000400d804d093a3f443fa87eb0fe6152c02b82b308ca00e475182c700b20c143348161017e18d415886830692015202cc0010afa00842918228804303fc1a48479206e008475a403980360134000803910021fc43e6827280730afc01c803a80ab14dc00c402f837a016200cc479029e0062012c24f0d7d008600e809b02d90066010807d070100060128001015e037c00d8019027a3a3405b40198002006c07b8db50fe21ff43fb8e030e86209c0008139004a02bc06f80891e8208b4017811f01261bd4144801880030094000404f88f202ea012c05d00d6006c012804f025e05041b9813702420aea027c06b040d00960358207009e01540ca819f0049015600d806b00a9013e027801b00d6017411a82cf107e03c48928f4d04ee058c3aa806508f619b439f8775104e37346fb82190aaa13b409980bf02c2062c2b8864903fa034c16f85c5000a082a04cc1cf054e088428090de804b017445b87fd0e861fc470180b305a209e4095874d0276009408a8113013203d441b406b80d6017414c801b025e127c164814c80d71cac02e4055840e0422027c05500ba006c0358163009e04ba035c01b01e2169202ac5a70d7612b4058803b037a01f4661816100a9017600d80f700d610bc09e8db50fe2380c083805d021d041e07b88b70fe2) (ReplayFast.packedGroup 6 0xaa001c0890006006c0de8005018601746268475171231ac62b803518be1b8c29e80a50022007423185211ed200840174003803605840a78009057e000c058803f018601740118eb50019000e01680270006002415f8161003e05740188d031b4e339c70b87630e6200cc00a8211180a00a4025806880672ef4019808f0152013a019c1b719ce369c70b8761085200cc5de80b90216131404d80c10dd21c9a018c02d0006002415f8161006e02e40c3805d18d5007e15f801f006200de15f81a902fe005200fc2bf1b4e007c67381b71a0600c40d78c35008e36bc3b08429006600dc0d281eb0016059201bcda9002a07d4157852b18d500c605c80a105ba05940d28014805b009c00482bf177a142c0f7818109ce0f0c106824a804f002415f8003036e2efc5dd81ff1b3200b42c781c3036230d468e803d008200dc3cc803304de09b4018848b1a0620840be8026806f002415f816119ce00dc6cc403184de09b4245882101a100b600482bf000605846738d99036e2efc5dd81ff1b4e016c0248043005a06bc68e81470ec210a4019826f04da122c39d8821004e01940be80e501a9009e0ff81a10a6e05fc05181e91a05000e001800900d9000e001800901120afc6a3802700e2351c058803f0b02091c01c402797360fd47c782911a121b7c0b58d308007002404482bf1a8e2e6c1e9809b02c20a1401886df00be000a003c007004e000a000c2d50001018610a800080bb001c25b405b853a000202cc3d50001015e156800280ab1f540014053844a0002028c0510001013e289800280930e9c0004047812e0002022c3190001010e1cf800080830e84000403d874a000201dc49d000100d617380028067001c14f402f800e2a22016c3a30001007e0c78000803b001c5b040198592000a00bc25d0005004600389d8801300241a48018801300141b481fb01ce002400880070006000429b808d0ad602c413e849d09661fdc413807f0b1e0e9c195832f02fe061467f816f19c5004600280e70012010c0018007000214dc046856b016209f41fb8c1b093a28d4133817f03ea304a004c0030002001c04980050a6e02340738349001215ac16b85a304fa12742598a3505aa1fdc41380a30372172c24983950166222c2754009800a08bc0fd80e700120004001800713ce127425987f50fd614dc2b589ed08ca1a2475a899680130a3c0048093000a14dc073834900220fcc52684930ad60b5c05884ea8023000c04685cb014620ac3a0874c8013000c00080070126001404680e701560b8c06b8a350e76279c7018ca70aa603b454a4005800a0d2423c8009029e0dba004c005069200440048041029e013a004c011000a0d2400c8005055e00240058571010900460028161002215c42ad813f01e60a5c12680170171004600180070002024c002833108f2006c0468011003a222c4f382d500ca00f200ec5b5000b007c00e80a1000a078c0568510800b000c0008007207e004400e81610036023401d802d10fe276c18c84ff1906366469d8ce1035e070c0198d1b1b2e1fb43b08749085203a414f80dd04d213446c68351000a1b8c1f8402d8006000481f801d02c2024c046849d096628d416a87f30fee02ac032854b104e0ac4001801f011a00447608df713be0fc4012c5cb04bd007600f8ea302c2003c15c850f0465003e0b0855b0ae2040400e813f001e0a4c21d81d5064a0ec417b843702e20c6c002844904b1007e0088001000e006c4f3849d09661fd400f89e10a2240fc2178635062e07e44f6401f8002001c00d801f13cd0046001800700760234168838900220094016802f006a001466f8d8d0b7a10d201ac003000e02341fa8d3b0b7a334a017c00305a200ec0178005030a060c184402f800600b40468d3b061600bc60c82ad0136071424781b3022a044c05e8c751a8233c46848047006a052428a402f8002000c0468d3b061600b405982d1012a025c03381b51a12052c0178755025604ec08980f50e461dc40cc856f0af201146a181c702ed00be0008003011a019c0da8d091a760e9c39f8827194a01941bf853702f603140f48cf0805b000c00080b305a200ec04681171e820ab43aa80930e7e209c6528065005a0dfc03c8d3b00ce14dc0bd81b5074e031467881e91a1100b60008003011a00141848d8d0a6e0e9c03f4025802202cc631802b1882051c3ad87610b2e1d2401280228057000c0468c4d030a060c2ec40178056005c05e402b8016047404583e7047d005e004823f00a616d4064401180060584168803b0022045c7a082ad0eaa024c413802d00f2001400b802f005602e404f8453058500ae21a858f0362142c68b826b1aae055401584e304860184229821c8057000c046802b0a6100be35486b3019a033c05c401789260e5c1ca8217038e02f405c86f3002e1702016c003016600447a087550e7e32940b08c41050e1d6c3b085970e920096001800105a202cc62f8153046a3d043aa873f194a1dd43a987bf022e0ab404b80930ae230dc14b83ef07da172c1a180ef03e2295c1e840118166058400880238006001c0468c4d188211d4011829f03121e641c68c648023000c01d82d1016602341c481c9023e004424c8397072a02f400d82310392009400280830dde14c427081b10a1e0a92012c003001202346a38d3100ea)) (q (ReplayFast.packedGroup 4 0x11e44f28045068a005c3348294800f006c000800b10fe043407c8133000e04fa006c01b000221fc03e81bd08f2053c00780fb0266286c006400f803606f40ac400d85ee04cc086400b8036000443f80ff001606f423c8eb500de01cc09a400b8006027400d80010032001426580c3002631ac78c8c5e800f07540b481de8003000c00581cb01123a8c04e813f012604cc00080651b9a001c4c7806108f20032005c00300360bc4192803b09661ff43a187f50f7e02240058065020a000406c800d0262047408d816d037a00140078ec10e05003e01d80b5047201240ee400b8006006c1788325001600ec25987f7104e02243d5810d043237dc224847b08f206f403b80050186003c00881530d5200540318a1b05ed0056001801b037a0014061809b024a020415484db00c60ada008c003037a001417582550d52048a007c003058a09fc35480250de5002e22580fd01f6040c11e8257064a00340ef800b017a0bac03e8a1a801b022404981331dde0002004c009009a1ff43a187f11c063d0400640098036002400281bd0012001403e8011022e015c049800e8023000c23c80051d8201440088a9301da08dc0ed83e300a900467a687550e7e0036063822c8013000c00480511e821d543e88ec100a62d7a004c0b3057e030c0018023056a) (ReplayFast.packedGroup 1 0x12000c000801b1d46276c006800513a6001c032814f09960162003c0030002006c75189db00162644006800513a6001c000801b08f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29841 : (runProg 6 (evenMask 217) (s29841,get4 s29841 0) p29841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h40 h64 h76 h78 h79 h84 h87 h90 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u90 (R u84 (R u76 Z1453 76) 84) 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s29841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5454 u22 22),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2086,(R Z6871 u40 40),Z2086,Z2086⟩,Z2872⟩,⟨⟨(R u65 Z225 65),(R Z4236 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1503,Z5685,Z1503,Z1503⟩,⟨(R u45 Z2301 45),(R (R Z7264 u64 64) u74 74),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3067⟩,⟨⟨(R u107 Z558 107),Z4540,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1672 u92 92),Z5770,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2549 113),(R Z7553 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u84 Z1025 84),(R (R Z5218 u22 22) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1887,Z6066,Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z7787,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1306,(R Z5476 u22 22),Z1306,Z1306⟩,⟨Z2155,Z7002,Z2155,Z2155⟩,Z2891⟩,⟨⟨(R u78 Z290 78),(R Z4338 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5710,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2334 45),(R (R Z7342 u16 16) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u109 Z663 109),Z4576,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1749,Z5794,Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R (R Z7646 u40 40) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3324⟩,⟨⟨(R Z1089 u87 87),(R Z5263 u79 79),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1950,Z6498,Z1950,Z1950⟩,⟨Z2762,(R (R Z7836 u40 40) u64 64),Z2762,Z2762⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1385,(R Z5500 u22 22),Z1385,Z1385⟩,⟨(R u43 Z2224 43),(R Z7076 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4483,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5728,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R (R Z2484 u110 110) u111 111),(R (R Z7377 u16 16) u40 40),(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z4628,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1782,Z5817,Z1782,Z1782⟩,⟨Z2645,(R Z7674 u40 40),Z2645,Z2645⟩,Z3397⟩,⟨⟨Z1136,(R Z5281 u79 79),Z1136,Z1136⟩,⟨Z1982,Z6694,Z1982,Z1982⟩,Z2782,Z3656⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4196 u22 22) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5665,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2245 43),(R Z7151 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2993⟩,⟨⟨(R u1 Z411 1),Z4513,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u127 Z1611 127),Z5750,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2514 113),(R Z7468 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4688,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R Z1862 u40 40),Z5845,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u84 Z2669 84),(R (R Z7748 u40 40) u92 92),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3493⟩,⟨⟨(R u23 Z1157 23),(R Z5301 u79 79),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2029,(R Z6812 u40 40),Z2029,Z2029⟩,(R u127 Z2827 127),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1238 84),(R Z5459 u22 22),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2096,(R Z6895 u40 40),Z2096,Z2096⟩,Z2876⟩,⟨⟨(R u65 Z232 65),(R Z4244 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1507,Z5691,Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R (R Z7286 u64 64) u74 74),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4546,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1678,Z5775,Z1678,Z1678⟩,⟨(R u113 Z2553 113),(R Z7572 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3301⟩,⟨⟨(R u84 Z1034 84),(R Z5248 u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1892 45),(R Z6146 u40 40),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R Z7795 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1351 90),(R Z5482 u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2195,Z7007,Z2195,Z2195⟩,Z2916⟩,⟨⟨(R Z296 u72 72),(R Z4350 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 Z1550 90),Z5714,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7360 u16 16) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u78 Z711 78),Z4584,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1768,Z5799,Z1768,Z1768⟩,⟨(R u113 Z2604 113),(R Z7654 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3337⟩,⟨⟨(R Z1094 u87 87),(R Z5268 u79 79),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1964 u40 40),Z6590,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2770,(R (R Z7841 u40 40) u64 64),Z2770,Z2770⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1400,(R Z5506 u22 22),Z1400,Z1400⟩,⟨(R u107 Z2229 107),(R Z7101 u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u8 Z354 8),Z4492,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u23 Z1574 23),Z5734,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u49 Z2495 49),(R (R Z7385 u16 16) u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3186⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4640,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z5824,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2653 u20 20),Z7678,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3417⟩,⟨⟨Z1143,(R Z5286 u79 79),Z1143,Z1143⟩,⟨(R Z1991 u110 110),(R Z6725 u40 40),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2786,Z3672⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4211 u79 79),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1468,Z5669,Z1468,Z1468⟩,⟨(R u107 Z2269 107),(R Z7160 u40 40),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4518,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1627,Z5756,Z1627,Z1627⟩,⟨(R u113 Z2518 113),(R Z7487 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u90 Z926 90),Z4704,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1867,Z5854,Z1867,Z1867⟩,⟨(R u84 Z2673 84),(R (R Z7765 u64 64) u92 92),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3500⟩,⟨⟨(R u23 Z1161 23),(R Z5307 u79 79),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2041,(R (R Z6842 u40 40) u92 92),Z2041,Z2041⟩,Z2841,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1254,(R Z5464 u22 22),Z1254,Z1254⟩,⟨(R Z2100 u72 72),(R Z6953 u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2882⟩,⟨⟨Z244,(R Z4324 u22 22),Z244,Z244⟩,⟨Z1515,Z5698,Z1515,Z1515⟩,⟨(R u109 Z2324 109),(R Z7312 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3095⟩,⟨⟨Z618,Z4558,Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5780,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z7601,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3316⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z5253 u79 79),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u109 Z1924 109),(R Z6262 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2736,(R Z7804 u40 40),Z2736,Z2736⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u90 (R Z1357 u74 74) 90) u92 92),(R Z5488 u22 22),(R (R u90 (R Z1357 u74 74) 90) u92 92),(R (R u90 (R Z1357 u74 74) 90) u92 92)⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z7023 u40 40),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R Z4364 u22 22),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R u90 Z1556 90),Z5719,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7366 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R (R u78 (R Z722 u74 74) 78) u110 110),Z4602,(R (R u78 (R Z722 u74 74) 78) u110 110),(R (R u78 (R Z722 u74 74) 78) u110 110)⟩,⟨Z1772,Z5804,Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R Z7661 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3357⟩,⟨⟨Z1125,(R Z5272 u79 79),Z1125,Z1125⟩,⟨(R Z1969 u40 40),(R Z6599 u64 64),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2774,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1407 u92 92),Z5656,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2234 107),(R Z7117 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2984⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4498,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u23 Z1580 23),Z5739,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2506 113),Z7414,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z5829,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u84 Z2661 84),(R Z7699 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3462⟩,⟨⟨(R u23 Z1149 23),(R Z5290 u79 79),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1996,(R (R Z6758 u40 40) u74 74),Z1996,Z1996⟩,(R u23 Z2797 23),Z3684⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4217 u79 79),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1477,Z5675,Z1477,Z1477⟩,⟨(R u107 Z2273 107),(R Z7206 u74 74),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z512,Z4524,Z512,Z512⟩,⟨(R (R Z1649 u16 16) u64 64),Z5761,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7506 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R u84 Z970 84),Z4724,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1876,Z5860,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R Z7776 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3524⟩,⟨⟨(R u23 Z1165 23),(R Z5444 u22 22),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R Z2047 u111 111),Z6853,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z2863 u40 40),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1283 90),(R Z5468 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6976 u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2886⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4329 u22 22),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1523,Z5703,Z1523,Z1523⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7329 u16 16),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u45 Z637 45),Z4568,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1742,Z5786,Z1742,Z1742⟩,⟨(R u49 Z2576 49),(R Z7611 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3320⟩,⟨⟨(R Z1067 u22 22),(R Z5258 u79 79),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1936 109),Z6414,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2756 u22 22),(R (R Z7822 u40 40) u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1364,(R Z5494 u22 22),Z1364,Z1364⟩,⟨(R u43 Z2216 43),(R (R Z7058 u16 16) u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2958⟩,⟨⟨(R u23 Z314 23),Z4476,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1560,Z5723,Z1560,Z1560⟩,⟨Z2480,(R Z7372 u16 16),Z2480,Z2480⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z748 u16 16),Z4612,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1778,Z5809,Z1778,Z1778⟩,⟨Z2633,Z7665,Z2633,Z2633⟩,Z3378⟩,⟨⟨Z1132,(R Z5277 u79 79),Z1132,Z1132⟩,⟨Z1975,(R Z6658 u40 40),Z1975,Z1975⟩,Z2778,Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3962,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1411 u92 92),Z5660,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7139 u40 40),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4503,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u23 Z1589 23),Z5744,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2510 113),Z7457,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3210 u110 110)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4680,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1853,Z5835,Z1853,Z1853⟩,⟨Z2665,(R Z7711 u64 64),Z2665,Z2665⟩,Z3467⟩,⟨⟨(R u23 Z1153 23),(R Z5296 u79 79),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2021 u40 40),(R Z6787 u40 40),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2816,Z3708⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4224 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1493,Z5681,Z1493,Z1493⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (R Z7251 u40 40) u74 74) u92 92),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4532,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1660,Z5765,Z1660,Z1660⟩,⟨(R u49 Z2529 49),Z7535,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u84 Z1018 84),(R (R Z5213 u22 22) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1882,Z5869,Z1882,Z1882⟩,⟨(R u49 Z2694 49),(R Z7783 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3553⟩,⟨⟨(R u23 Z1169 23),(R Z5449 u22 22),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2078,(R Z6863 u40 40),Z2078,Z2078⟩,Z2867,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u23 Z1210 23),(R Z5455 u22 22),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2087,(R Z6872 u40 40),Z2087,Z2087⟩,Z2873⟩,⟨⟨(R u65 Z226 65),(R Z4238 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1504,Z5687,Z1504,Z1504⟩,⟨(R u45 Z2306 45),(R (R Z7272 u40 40) u74 74),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u76 Z596 76),Z4541,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1673 u92 92),Z5771,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u113 Z2550 113),(R (R Z7556 u40 40) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u84 Z1027 84),(R (R Z5219 u22 22) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1888,(R Z6098 u64 64),Z1888,Z1888⟩,⟨(R u113 Z2718 113),(R Z7790 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1338 90),(R Z5478 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2175,(R Z7003 u40 40),Z2175,Z2175⟩,Z2892⟩,⟨⟨(R u78 Z291 78),(R Z4340 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1546 90),Z5711,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2335 45),(R (R Z7347 u16 16) u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u109 Z664 109),Z4578,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1754,Z5796,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z7648 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3325⟩,⟨⟨(R Z1090 u87 87),(R Z5264 u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1960,(R (R Z6546 u40 40) u92 92),Z1960,Z1960⟩,⟨Z2764,(R Z7837 u40 40),Z2764,Z2764⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1386,(R Z5501 u22 22),Z1386,Z1386⟩,⟨(R u43 Z2225 43),Z7087,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4484,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u78 Z1565 78),Z5729,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R Z2485 u110 110) u111 111),(R (R Z7382 u16 16) u64 64),(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z819 78),Z4630,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1784,Z5818,Z1784,Z1784⟩,⟨(R Z2650 u20 20),(R Z7675 u40 40),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3399⟩,⟨⟨Z1137,(R Z5282 u79 79),Z1137,Z1137⟩,⟨Z1985,(R Z6698 u64 64),Z1985,Z1985⟩,Z2783,Z3658⟩⟩,⟨⟨⟨Z139,(R Z4206 u79 79),Z139,Z139⟩,⟨(R (R (R Z1437 u12 12) u20 20) u26 26),Z5666,(R (R (R Z1437 u12 12) u20 20) u26 26),(R (R (R Z1437 u12 12) u20 20) u26 26)⟩,⟨(R u43 Z2247 43),(R Z7152 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2999⟩,⟨⟨(R u1 Z414 1),Z4514,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1619 u79 79) u87 87),Z5753,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u113 Z2515 113),(R Z7473 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u84 Z922 84),Z4696,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1863 u40 40),Z5847,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u84 Z2670 84),(R (R Z7753 u64 64) u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3495⟩,⟨⟨(R u23 Z1158 23),(R Z5303 u79 79),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2032,(R Z6823 u40 40),Z2032,Z2032⟩,(R u127 Z2830 127),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1240 84),(R Z5460 u22 22),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2097 u72 72),(R Z6900 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2879⟩,⟨⟨(R u65 Z233 65),(R Z4246 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1510,Z5693,Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R Z7299 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4548,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5776,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),Z7576,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3306⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R Z5249 u79 79),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u45 Z1905 45),(R Z6166 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2726 113),(R Z7796 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u92 92),(R Z5483 u22 22),(R (R u90 (R Z1354 u74 74) 90) u92 92),(R (R u90 (R Z1354 u74 74) 90) u92 92)⟩,⟨(R Z2202 u110 110),(R Z7008 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u113 Z2921 113)⟩,⟨⟨Z300,(R Z4352 u22 22),Z300,Z300⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5715,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R u78 (R Z719 u74 74) 78) u110 110),Z4592,(R (R u78 (R Z719 u74 74) 78) u110 110),(R (R u78 (R Z719 u74 74) 78) u110 110)⟩,⟨Z1769,Z5800,Z1769,Z1769⟩,⟨(R u113 Z2605 113),Z7656,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3351⟩,⟨⟨Z1122,(R Z5269 u79 79),Z1122,Z1122⟩,⟨(R Z1965 u40 40),Z6594,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2771,(R (R Z7842 u40 40) u64 64),Z2771,Z2771⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1401,Z5653,Z1401,Z1401⟩,⟨(R u107 Z2230 107),Z7110,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u8 Z356 8),Z4494,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1575,Z5735,Z1575,Z1575⟩,⟨(R u49 Z2499 49),(R (R Z7386 u16 16) u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3189⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4642,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z5825,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2654 u20 20),Z7682,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3418⟩,⟨⟨Z1145,(R Z5287 u79 79),Z1145,Z1145⟩,⟨(R Z1993 u110 110),(R Z6730 u64 64),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2787,Z3675⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4212 u79 79),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1471,Z5670,Z1471,Z1471⟩,⟨(R u107 Z2270 107),(R (R Z7162 u40 40) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),Z4520,(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨Z1630,Z5757,Z1630,Z1630⟩,⟨(R u113 Z2521 113),Z7492,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u90 Z927 90),Z4710,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1869,Z5855,Z1869,Z1869⟩,⟨(R u84 Z2674 84),(R Z7770 u40 40),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3517⟩,⟨⟨(R u23 Z1162 23),(R Z5308 u79 79),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z2043 u111 111),Z6849,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2844,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1275 u26 26),(R Z5465 u22 22),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2101 u72 72),(R Z6958 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2883⟩,⟨⟨Z247,(R Z4325 u22 22),Z247,Z247⟩,⟨Z1516,Z5699,Z1516,Z1516⟩,⟨(R u109 Z2325 109),(R (R Z7314 u16 16) u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3099⟩,⟨⟨(R u45 Z631 45),Z4560,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5781,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),Z7602,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3317⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R Z5254 u79 79),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u109 Z1925 109),(R (R Z6270 u16 16) u40 40),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2746,(R (R Z7807 u40 40) u64 64),Z2746,Z2746⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3845,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u92 92),(R Z5489 u22 22),(R (R u90 (R Z1359 u74 74) 90) u92 92),(R (R u90 (R Z1359 u74 74) 90) u92 92)⟩,⟨(R u43 Z2212 43),(R Z7024 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2942⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4470,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5720,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7369 u16 16) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u110 110),Z4604,(R (R u78 (R Z723 u74 74) 78) u110 110),(R (R u78 (R Z723 u74 74) 78) u110 110)⟩,⟨Z1774,Z5805,Z1774,Z1774⟩,⟨(R u113 Z2617 113),Z7662,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3359⟩,⟨⟨Z1127,(R Z5273 u79 79),Z1127,Z1127⟩,⟨Z1970,(R Z6606 u40 40),Z1970,Z1970⟩,Z2775,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1408 u92 92),Z5657,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2238 107),Z7120,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4499,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u23 Z1583 23),Z5740,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2507 113),(R Z7428 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4664,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z5830,Z1833,Z1833⟩,⟨Z2662,Z7701,Z2662,Z2662⟩,Z3463⟩,⟨⟨(R u23 Z1150 23),(R Z5293 u79 79),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2017 u40 40),(R Z6771 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u23 Z2806 23),Z3686⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4218 u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1489,Z5676,Z1489,Z1489⟩,⟨(R u107 Z2274 107),(R Z7230 u74 74),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u43 Z525 43),Z4526,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5762,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z7508,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u84 Z971 84),(R (R Z5210 u22 22) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1877,Z5863,Z1877,Z1877⟩,⟨(R u49 Z2686 49),Z7778,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3536⟩,⟨⟨(R u23 Z1166 23),(R Z5446 u22 22),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2048 u111 111),(R Z6855 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R Z2864 u40 40) u64 64),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1284 90),(R Z5469 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6981 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2887⟩,⟨⟨(R u78 Z281 78),(R Z4330 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5705,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2330 45),(R (R Z7333 u16 16) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4570,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1745,Z5789,Z1745,Z1745⟩,⟨(R u49 Z2577 49),(R Z7612 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3321⟩,⟨⟨Z1077,(R Z5259 u79 79),Z1077,Z1077⟩,⟨Z1939,(R Z6470 u40 40),Z1939,Z1939⟩,⟨(R Z2757 u22 22),(R Z7826 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1365,(R Z5496 u22 22),Z1365,Z1365⟩,⟨(R u43 Z2218 43),(R Z7060 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2960⟩,⟨⟨(R u23 Z320 23),Z4478,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u78 Z1561 78),Z5725,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2481,(R Z7373 u16 16),Z2481,Z2481⟩,Z3158⟩,⟨⟨(R Z749 u16 16),Z4614,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1779,Z5811,Z1779,Z1779⟩,⟨Z2634,(R Z7667 u40 40),Z2634,Z2634⟩,Z3392⟩,⟨⟨Z1133,(R Z5278 u79 79),Z1133,Z1133⟩,⟨Z1976,(R (R Z6669 u40 40) u64 64),Z1976,Z1976⟩,Z2779,Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4193 u22 22) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1412,Z5661,Z1412,Z1412⟩,⟨Z2242,Z7141,Z2242,Z2242⟩,(R u90 Z2990 90)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4504,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1599,Z5745,Z1599,Z1599⟩,⟨(R u113 Z2511 113),Z7458,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u127 Z3238 127)⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4682,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R Z1858 u40 40),Z5840,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2666,(R (R Z7735 u40 40) u92 92),Z2666,Z2666⟩,Z3488⟩,⟨⟨(R u23 Z1154 23),(R Z5298 u79 79),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2025,Z6797,Z2025,Z2025⟩,(R u127 Z2818 127),Z3710⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4228 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1494,Z5682,Z1494,Z1494⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7258 u74 74),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4534,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1661,Z5766,Z1661,Z1661⟩,⟨(R u49 Z2530 49),Z7536,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u84 Z1019 84),(R (R Z5214 u22 22) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1884,Z5994,Z1884,Z1884⟩,⟨(R u113 Z2708 113),(R Z7784 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3555⟩,⟨⟨(R u23 Z1172 23),(R Z5450 u22 22),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2080,(R Z6868 u64 64),Z2080,Z2080⟩,Z2868,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5457 u22 22),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2089,(R (R Z6873 u40 40) u64 64),Z2089,Z2089⟩,Z2874⟩,⟨⟨(R u65 Z227 65),(R Z4240 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1505,Z5689,Z1505,Z1505⟩,⟨(R u45 Z2309 45),(R (R Z7279 u40 40) u74 74),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u76 Z609 76),Z4543,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1674 u92 92),Z5772,(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨(R u113 Z2551 113),Z7561,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u84 Z1028 84),(R (R Z5220 u22 22) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1889,Z6122,Z1889,Z1889⟩,⟨(R u113 Z2719 113),Z7791,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1340 90),(R Z5479 u22 22),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2176,Z7005,Z2176,Z2176⟩,Z2893⟩,⟨⟨Z292,(R Z4346 u22 22),Z292,Z292⟩,⟨Z1547,Z5712,Z1547,Z1547⟩,⟨(R u45 Z2337 45),(R (R Z7353 u16 16) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u78 Z699 78),Z4580,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1755,Z5797,Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R (R Z7651 u64 64) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3326⟩,⟨⟨(R Z1091 u87 87),(R Z5265 u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1961,(R Z6578 u40 40),Z1961,Z1961⟩,⟨Z2768,(R Z7838 u40 40),Z2768,Z2768⟩,Z3617⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3864,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1397,(R Z5503 u22 22),Z1397,Z1397⟩,⟨(R u107 Z2226 107),(R Z7089 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2973⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4488,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1572,Z5730,Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R (R Z7383 u16 16) u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z822 76),Z4632,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u43 Z1789 43),Z5819,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2651 u20 20),(R Z7676 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3412⟩,⟨⟨Z1140,(R Z5283 u79 79),Z1140,Z1140⟩,⟨Z1988,(R Z6710 u64 64),Z1988,Z1988⟩,Z2784,Z3668⟩⟩,⟨⟨⟨Z141,(R Z4208 u79 79),Z141,Z141⟩,⟨Z1466,Z5667,Z1466,Z1466⟩,⟨(R u43 Z2248 43),(R Z7158 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u65 Z446 65),Z4515,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1625,Z5754,Z1625,Z1625⟩,⟨(R u113 Z2516 113),(R Z7475 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4698,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1864,Z5850,Z1864,Z1864⟩,⟨Z2671,(R (R Z7755 u40 40) u92 92),Z2671,Z2671⟩,Z3496⟩,⟨⟨(R u23 Z1159 23),(R Z5304 u79 79),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2035,(R Z6828 u64 64),Z2035,Z2035⟩,(R Z2836 u87 87),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1245 84),(R Z5461 u22 22),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2098 u72 72),(R (R Z6926 u16 16) u40 40),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2880⟩,⟨⟨(R u65 Z237 65),(R Z4248 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1513,Z5694,Z1513,Z1513⟩,⟨(R u109 Z2322 109),(R (R Z7301 u16 16) u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3089⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4554,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5777,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7587 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3307⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z5250 u79 79),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1913,(R Z6198 u74 74),Z1913,Z1913⟩,⟨Z2731,(R Z7797 u40 40),Z2731,Z2731⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u90 Z1355 90) u92 92),(R Z5485 u22 22),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z7010 u40 40),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u8 Z302 8),(R Z4356 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u78 Z1553 78),Z5717,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2435,(R Z7362 u16 16),Z2435,Z2435⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u110 110),Z4594,(R (R u78 (R Z720 u74 74) 78) u110 110),(R (R u78 (R Z720 u74 74) 78) u110 110)⟩,⟨Z1770,Z5802,Z1770,Z1770⟩,⟨(R u113 Z2613 113),(R Z7659 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3352⟩,⟨⟨Z1123,(R Z5270 u79 79),Z1123,Z1123⟩,⟨(R Z1966 u40 40),(R Z6597 u64 64),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2772,(R Z7848 u64 64),Z2772,Z2772⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1403,Z5654,Z1403,Z1403⟩,⟨(R u107 Z2232 107),(R Z7112 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u8 Z359 8),Z4496,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u23 Z1577 23),Z5736,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2502 49),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3191⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4644,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z5826,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2659,Z7683,Z2659,Z2659⟩,Z3420⟩,⟨⟨Z1146,(R Z5288 u79 79),Z1146,Z1146⟩,⟨(R Z1994 u110 110),(R Z6742 u40 40),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u23 Z2791 23),Z3680⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4214 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1474,Z5673,Z1474,Z1474⟩,⟨(R u107 Z2271 107),Z7167,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4521,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1636,Z5758,Z1636,Z1636⟩,⟨(R u49 Z2523 49),Z7497,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨Z936,Z4712,Z936,Z936⟩,⟨Z1874,Z5857,Z1874,Z1874⟩,⟨Z2675,Z7772,Z2675,Z2675⟩,Z3519⟩,⟨⟨(R u23 Z1163 23),(R Z5310 u79 79),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z2044 u111 111),(R Z6850 u40 40),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2847,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1278 u26 26),(R Z5466 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6962,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2884⟩,⟨⟨(R u8 Z251 8),(R Z4327 u22 22),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1517,Z5700,Z1517,Z1517⟩,⟨(R u109 Z2326 109),(R Z7324 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u45 Z633 45),Z4564,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5783,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,(R Z7604 u64 64),Z2574,Z2574⟩,Z3318⟩,⟨⟨Z1042,(R Z5255 u79 79),Z1042,Z1042⟩,⟨(R u109 Z1930 109),Z6314,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2748,(R Z7818 u40 40),Z2748,Z2748⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,(R Z5491 u22 22),Z1360,Z1360⟩,⟨(R u43 Z2213 43),(R (R Z7026 u40 40) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2946⟩,⟨⟨(R u8 Z309 8),Z4472,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1558 90),Z5721,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7370 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R Z746 u16 16),Z4606,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,Z5807,Z1775,Z1775⟩,⟨Z2626,Z7663,Z2626,Z2626⟩,Z3372⟩,⟨⟨Z1128,(R Z5274 u79 79),Z1128,Z1128⟩,⟨Z1972,Z6614,Z1972,Z1972⟩,Z2776,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1409 u92 92),Z5658,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2239 107),(R Z7129 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2986⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z4500,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1584,Z5741,Z1584,Z1584⟩,⟨(R u113 Z2508 113),Z7454,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4668,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z5832,Z1837,Z1837⟩,⟨(R u84 Z2663 84),(R Z7704 u64 64),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3464⟩,⟨⟨(R u23 Z1151 23),(R Z5294 u79 79),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2018 u40 40),(R (R Z6773 u16 16) u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R Z2808 u63 63),Z3688⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4219 u79 79),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1490,Z5677,Z1490,Z1490⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7232 u40 40) u74 74),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z530 43),Z4528,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5763,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z7510,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z988 u87 87),(R (R Z5211 u22 22) u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1879,Z5864,Z1879,Z1879⟩,⟨(R u49 Z2687 49),(R Z7781 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3540⟩,⟨⟨(R u23 Z1167 23),(R Z5447 u22 22),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2076,(R Z6857 u40 40),Z2076,Z2076⟩,(R (R Z2865 u40 40) u64 64),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1286 90),(R Z5470 u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6983,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2888⟩,⟨⟨(R u78 Z282 78),(R Z4331 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5708,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2331 45),(R Z7335 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3104 u92 92)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4572,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1746,Z5791,Z1746,Z1746⟩,⟨(R u49 Z2578 49),(R (R Z7622 u40 40) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3322⟩,⟨⟨Z1078,(R Z5260 u79 79),Z1078,Z1078⟩,⟨Z1943,Z6478,Z1943,Z1943⟩,⟨(R Z2759 u22 22),(R Z7833 u40 40),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1383,(R Z5497 u22 22),Z1383,Z1383⟩,⟨(R u43 Z2222 43),(R (R Z7062 u16 16) u40 40),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2963⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4481,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5726,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R (R Z2482 u110 110) u111 111),(R Z7374 u16 16),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,Z3176⟩,⟨⟨Z750,Z4616,Z750,Z750⟩,⟨Z1780,Z5812,Z1780,Z1780⟩,⟨Z2639,(R Z7672 u64 64),Z2639,Z2639⟩,Z3394⟩,⟨⟨Z1134,(R Z5279 u79 79),Z1134,Z1134⟩,⟨Z1979,(R (R Z6670 u40 40) u64 64),Z1979,Z1979⟩,Z2780,Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4194 u22 22) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1420,Z5663,Z1420,Z1420⟩,⟨(R u43 Z2243 43),(R Z7144 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u90 Z2991 90)⟩,⟨⟨Z406,Z4506,Z406,Z406⟩,⟨(R u127 Z1602 127),Z5747,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2512 113),(R Z7460 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u127 Z3239 127)⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4684,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z1859 u40 40),Z5841,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u84 Z2667 84),(R Z7737 u92 92),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3489⟩,⟨⟨(R u23 Z1155 23),(R Z5299 u79 79),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2026,(R Z6800 u40 40),Z2026,Z2026⟩,Z2819,Z3712⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4232 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1496,Z5683,Z1496,Z1496⟩,⟨(R u45 Z2299 45),(R Z7261 u74 74),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3052⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4536,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1666,Z5768,Z1666,Z1666⟩,⟨(R u49 Z2531 49),(R Z7538 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u84 Z1021 84),(R (R Z5216 u22 22) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1885,(R Z6006 u40 40),Z1885,Z1885⟩,⟨(R u113 Z2712 113),(R Z7785 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3557⟩,⟨⟨(R u23 Z1173 23),(R Z5451 u22 22),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2081,(R Z6869 u40 40),Z2081,Z2081⟩,Z2869,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u8 Z1221 8),(R Z5458 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2092,(R Z6880 u64 64),Z2092,Z2092⟩,Z2875⟩,⟨⟨(R u65 Z231 65),(R Z4242 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1506,Z5690,Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R (R (R Z7282 u40 40) u64 64) u74 74),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4544,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R Z1677 u92 92),Z5774,(R Z1677 u92 92),(R Z1677 u92 92)⟩,⟨(R u113 Z2552 113),Z7571,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u84 Z1031 84),(R Z5247 u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1890,Z6138,Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R Z7793 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1342 90),(R Z5481 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2178,Z7006,Z2178,Z2178⟩,(R u49 Z2902 49)⟩,⟨⟨(R u78 Z293 78),(R Z4348 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u78 Z1548 78),Z5713,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7354 u16 16) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u78 Z705 78),Z4582,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1756,Z5798,Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z7652,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3328⟩,⟨⟨Z1093,(R Z5266 u79 79),Z1093,Z1093⟩,⟨Z1962,Z6586,Z1962,Z1962⟩,⟨Z2769,(R (R Z7839 u40 40) u64 64),Z2769,Z2769⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1398,(R Z5504 u22 22),Z1398,Z1398⟩,⟨(R u107 Z2228 107),Z7091,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2975⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4490,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1573,Z5732,Z1573,Z1573⟩,⟨(R u49 Z2491 49),(R (R Z7384 u16 16) u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4636,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,Z5823,Z1807,Z1807⟩,⟨(R Z2652 u20 20),(R (R Z7677 u40 40) u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3413⟩,⟨⟨Z1142,(R Z5285 u79 79),Z1142,Z1142⟩,⟨(R Z1990 u110 110),Z6722,(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2785,Z3671⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4209 u79 79),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1467,Z5668,Z1467,Z1467⟩,⟨(R u43 Z2250 43),(R Z7159 u40 40),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R Z455 u74 74),Z4516,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1626,Z5755,Z1626,Z1626⟩,⟨(R u113 Z2517 113),(R (R Z7478 u40 40) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4700,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1866,Z5853,Z1866,Z1866⟩,⟨(R u84 Z2672 84),(R (R (R Z7758 u40 40) u64 64) u92 92),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3498⟩,⟨⟨(R u23 Z1160 23),(R Z5305 u79 79),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2038,(R Z6833 u40 40),Z2038,Z2038⟩,Z2840,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5462 u22 22),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2099 u72 72),Z6950,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2881⟩,⟨⟨(R u65 Z239 65),(R Z4322 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1514,Z5696,Z1514,Z1514⟩,⟨(R u109 Z2323 109),(R (R Z7306 u16 16) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3090⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4556,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5779,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7599 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3309⟩,⟨⟨(R u84 Z1038 84),(R Z5252 u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1918 109),(R Z6218 u74 74),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,(R Z7803 u40 40),Z2734,Z2734⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u92 92),(R Z5486 u22 22),(R (R u90 (R Z1356 u74 74) 90) u92 92),(R (R u90 (R Z1356 u74 74) 90) u92 92)⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z7015 u64 64),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z305 8),(R Z4360 u22 22),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u78 Z1555 78),Z5718,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7364 u16 16) u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R u78 Z721 78) u110 110),Z4600,(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1771,Z5803,Z1771,Z1771⟩,⟨(R u113 Z2614 113),Z7660,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3353⟩,⟨⟨Z1124,(R Z5271 u79 79),Z1124,Z1124⟩,⟨(R Z1967 u40 40),(R Z6598 u64 64),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2773,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1404,Z5655,Z1404,Z1404⟩,⟨(R u107 Z2233 107),Z7114,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2983⟩,⟨⟨(R u8 Z365 8),Z4497,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1578,Z5738,Z1578,Z1578⟩,⟨(R u49 Z2505 49),Z7402,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3195⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4652,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z5828,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2660,(R Z7684 u64 64),Z2660,Z2660⟩,Z3460⟩,⟨⟨Z1147,(R Z5289 u79 79),Z1147,Z1147⟩,⟨(R Z1995 u110 110),(R Z6747 u64 64),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R u23 Z2794 23),Z3683⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4216 u79 79),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1475,Z5674,Z1475,Z1475⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7193 u74 74),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4523,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5759,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z7505,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R Z960 u20 20),Z4716,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1875,Z5858,Z1875,Z1875⟩,⟨Z2681,(R Z7775 u64 64),Z2681,Z2681⟩,Z3521⟩,⟨⟨(R u23 Z1164 23),(R Z5443 u22 22),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2046 u111 111),Z6852,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2853,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1281 90),(R Z5467 u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6965 u40 40),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2885⟩,⟨⟨(R u8 Z260 8),(R Z4328 u22 22),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1519,Z5702,Z1519,Z1519⟩,⟨(R u109 Z2327 109),(R (R Z7326 u16 16) u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u45 Z634 45),Z4566,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,Z5784,Z1731,Z1731⟩,⟨Z2575,(R Z7606 u40 40),Z2575,Z2575⟩,Z3319⟩,⟨⟨(R u23 Z1057 23),(R Z5256 u79 79),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u109 Z1931 109),Z6366,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2755,(R Z7819 u40 40),Z2755,Z2755⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1362,(R Z5492 u22 22),Z1362,Z1362⟩,⟨(R u43 Z2214 43),(R (R Z7047 u40 40) u74 74),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2952⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4474,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u78 Z1559 78),Z5722,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2479,(R (R Z7371 u16 16) u40 40),Z2479,Z2479⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z747 u16 16),Z4608,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1776,Z5808,Z1776,Z1776⟩,⟨Z2628,Z7664,Z2628,Z2628⟩,Z3375⟩,⟨⟨Z1131,(R Z5275 u79 79),Z1131,Z1131⟩,⟨Z1973,Z6638,Z1973,Z1973⟩,Z2777,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1410 u92 92),Z5659,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2240 107),(R (R Z7131 u40 40) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4501,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u23 Z1586 23),Z5743,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2509 113),(R Z7455 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4676,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1840,Z5833,Z1840,Z1840⟩,⟨(R u84 Z2664 84),(R Z7706 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3465⟩,⟨⟨(R u23 Z1152 23),(R Z5295 u79 79),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2020 u40 40),(R (R Z6778 u16 16) u64 64),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u127 Z2815 127),Z3707⟩⟩,⟨⟨⟨Z194,(R Z4220 u79 79),Z194,Z194⟩,⟨Z1492,Z5678,Z1492,Z1492⟩,⟨(R u107 Z2276 107),(R Z7234 u74 74),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u43 Z531 43),Z4530,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1659,Z5764,Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R Z7533 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u84 Z1016 84),(R (R Z5212 u22 22) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1880,Z5866,Z1880,Z1880⟩,⟨(R u49 Z2688 49),(R Z7782 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3543⟩,⟨⟨(R u23 Z1168 23),(R Z5448 u22 22),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2077,(R Z6862 u64 64),Z2077,Z2077⟩,(R (R Z2866 u40 40) u64 64),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1287 90),(R Z5471 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6992 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2889⟩,⟨⟨Z283,(R Z4332 u22 22),Z283,Z283⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5709,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2332 45),(R (R Z7337 u16 16) u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3105⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4574,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1748,Z5793,Z1748,Z1748⟩,⟨(R u49 Z2579 49),Z7639,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3323⟩,⟨⟨Z1088,(R Z5262 u79 79),Z1088,Z1088⟩,⟨Z1949,(R Z6490 u64 64),Z1949,Z1949⟩,⟨(R Z2760 u22 22),(R Z7834 u40 40),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1384,(R Z5499 u22 22),Z1384,Z1384⟩,⟨(R u43 Z2223 43),(R (R Z7067 u16 16) u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2968 u26 26)⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4482,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u90 Z1563 90),Z5727,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R Z2483 u110 110) u111 111),(R (R Z7376 u16 16) u64 64),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z4626,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1781,Z5814,Z1781,Z1781⟩,⟨Z2640,(R Z7673 u40 40),Z2640,Z2640⟩,Z3395⟩,⟨⟨Z1135,(R Z5280 u79 79),Z1135,Z1135⟩,⟨Z1981,(R (R Z6671 u40 40) u64 64),Z1981,Z1981⟩,Z2781,Z3654⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4195 u22 22) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u26 26),Z5664,(R (R (R Z1434 u12 12) u20 20) u26 26),(R (R (R Z1434 u12 12) u20 20) u26 26)⟩,⟨(R u43 Z2244 43),(R Z7146 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u1 Z408 1),Z4508,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 Z1605 127),Z5748,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2513 113),(R Z7462 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u127 Z3241 127)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4686,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1860 u40 40),Z5844,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2668,(R (R Z7740 u64 64) u92 92),Z2668,Z2668⟩,Z3491⟩,⟨⟨(R u23 Z1156 23),(R Z5300 u79 79),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2028,Z6809,Z2028,Z2028⟩,(R u127 Z2821 127),Z3713⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4234 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1497,Z5684,Z1497,Z1497⟩,⟨(R u45 Z2300 45),(R Z7262 u74 74),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3061⟩,⟨⟨(R u107 Z554 107),Z4538,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1671,Z5769,Z1671,Z1671⟩,⟨(R u49 Z2532 49),(R Z7551 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u84 Z1022 84),(R (R Z5217 u22 22) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1886,(R Z6026 u64 64),Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R (R Z7786 u40 40) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3560⟩,⟨⟨Z1201,(R Z5452 u22 22),Z1201,Z1201⟩,⟨Z2083,(R Z6870 u40 40),Z2083,Z2083⟩,Z2870,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29841 ok29841)
