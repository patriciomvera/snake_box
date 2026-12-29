import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
set_option maxRecDepth 524288 in
private def s30872 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202101) (lf 3589) (lf 3589)) (node (lf 15418974878872) (lf 47212572) (lf 15418974878872) (lf 15418974878872)) (node (lf 100933) (lf 15346491738124) (lf 100933) (lf 100933)) (node (lf 29150759) (lf 8596687921632268) (lf 29150759) (lf 29150759))) (node (node (lf 4758337233298133510) (lf 45172268) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 16103487915146) (lf 34124356648) (lf 16103487915146) (lf 16103487915146)) (node (lf 31867640461) (lf 29979918396) (lf 31867640461) (lf 31867640461)) (node (lf 121064) (lf 8315763772384276) (lf 121064) (lf 121064))) (node (node (lf 27824823943) (lf 19339431952) (lf 27824823943) (lf 27824823943)) (node (lf 10770135703634962) (lf 14592710305838) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 126675) (lf 15972895871026) (lf 126675) (lf 126675)) (node (lf 34290392767) (lf 8175715625236516) (lf 34290392767) (lf 34290392767))) (node (node (lf 48050839) (lf 39866392) (lf 48050839) (lf 48050839)) (node (lf 13914649) (lf 17069861040204) (lf 13914649) (lf 13914649)) (node (lf 48719) (lf 5992768952880136) (lf 48719) (lf 48719)) (lf 208177))) (node (node (node (lf 83595) (lf 26210226192) (lf 83595) (lf 83595)) (node (lf 5263725831013024772) (lf 66649116) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 20746823) (lf 16797519636492) (lf 20746823) (lf 20746823)) (node (lf 12674634408824872) (lf 6624851509913614) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 11279883) (lf 26222881846) (lf 11279883) (lf 11279883)) (node (lf 28604973) (lf 30115151912) (lf 28604973) (lf 28604973)) (node (lf 32132402831) (lf 29973585956) (lf 32132402831) (lf 32132402831)) (node (lf 33484564149) (lf 11704633152550) (lf 33484564149) (lf 33484564149))) (node (node (lf 9575649051678728) (lf 25807576080) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8201201189) (lf 17070915889198) (lf 8201201189) (lf 8201201189)) (node (lf 25473561) (lf 16795921606716) (lf 25473561) (lf 25473561)) (node (lf 201993) (lf 8316453383075878) (lf 201993) (lf 201993))) (node (node (lf 29167530633) (lf 8738114216421400) (lf 29167530633) (lf 29167530633)) (node (lf 50161323) (lf 28506630216) (lf 50161323) (lf 50161323)) (node (lf 54885) (lf 13074975194120) (lf 54885) (lf 54885)) (lf 200005))) (node (node (node (lf 37032581) (lf 26222866456) (lf 37032581) (lf 37032581)) (node (lf 31052353159) (lf 13218340169758) (lf 31052353159) (lf 31052353159)) (node (lf 5911824443228325896) (lf 15972886433806) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65920747) (lf 6909075267811342) (lf 65920747) (lf 65920747))) (node (node (lf 4830535838627795972) (lf 17481641819208) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 16243074880676) (lf 15420836846632) (lf 16243074880676) (lf 16243074880676)) (node (lf 11827525788405776) (lf 14526159816742) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 65400551) (lf 16243071440956) (lf 65400551) (lf 65400551))) (node (node (lf 11415071251) (lf 50405392) (lf 11415071251) (lf 11415071251)) (node (lf 25414690469) (lf 26890768436) (lf 25414690469) (lf 25414690469)) (node (lf 42523) (lf 16798746208360) (lf 42523) (lf 42523)) (node (lf 214297) (lf 8597929972496434) (lf 214297) (lf 214297))) (node (node (lf 9998687764228108) (lf 26883428376) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 50690741) (lf 33344778336) (lf 50690741) (lf 50690741)) (node (lf 118467) (lf 8313701114325004) (lf 118467) (lf 118467)) (lf 221519))) (node (node (node (lf 39654023) (lf 12528863702046) (lf 39654023) (lf 39654023)) (node (lf 10766857) (lf 8739901728136222) (lf 10766857) (lf 10766857)) (node (lf 61710027) (lf 14526155098132) (lf 61710027) (lf 61710027)) (node (lf 62233261) (lf 6696320571557908) (lf 62233261) (lf 62233261))) (node (node (lf 73231) (lf 20438855696) (lf 73231) (lf 73231)) (node (lf 14910510631) (lf 7471616935095340) (lf 14910510631) (lf 14910510631)) (node (lf 7755433910044820) (lf 15350794586154) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 17144231350488) (lf 6696735035905060) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 28635902613) (lf 14588952197144) (lf 28635902613) (lf 28635902613)) (node (lf 16543283) (lf 7472855227863094) (lf 16543283) (lf 16543283)) (node (lf 128715) (lf 11015016163336) (lf 128715) (lf 128715)) (lf 197927)) (node (node (lf 7821947101064334) (lf 24441802780) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 50163359) (lf 14525346642952) (lf 50163359) (lf 50163359)) (node (lf 30722629) (lf 6907425731921932) (lf 30722629) (lf 30722629)) (lf 200035)))) (node (node (node (node (lf 34323) (lf 199555) (lf 34323) (lf 34323)) (node (lf 20003) (lf 28504533020) (lf 20003) (lf 20003)) (node (lf 5840189336935760900) (lf 14525079255052) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61197991) (lf 12938073110540) (lf 61197991) (lf 61197991))) (node (node (lf 27017941639) (lf 26220194862) (lf 27017941639) (lf 27017941639)) (node (lf 11818509) (lf 25817541672) (lf 11818509) (lf 11818509)) (node (lf 16247378252940) (lf 14522132745252) (lf 16247378252940) (lf 16247378252940)) (node (lf 65923827) (lf 8597925945964564) (lf 65923827) (lf 65923827))) (node (node (lf 14177456430730) (lf 14038120550416) (lf 14177456430730) (lf 14177456430730)) (node (lf 48065203) (lf 14592978742318) (lf 48065203) (lf 48065203)) (node (lf 114327) (lf 16385212734514) (lf 114327) (lf 114327)) (node (lf 17556546632894) (lf 8316590553594916) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 48053911) (lf 23125317656) (lf 48053911) (lf 48053911)) (node (lf 21456597051432) (lf 17070129475662) (lf 21456597051432) (lf 21456597051432)) (node (lf 114383) (lf 8174200038640648) (lf 114383) (lf 114383)) (lf 207155))) (node (node (node (lf 6836920372497540) (lf 14044983498768) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 30783396517) (lf 14039999598622) (lf 30783396517) (lf 30783396517)) (node (lf 60661447) (lf 14521858541582) (lf 60661447) (lf 60661447)) (node (lf 65393381) (lf 21512101902) (lf 65393381) (lf 65393381))) (node (node (lf 53287563) (lf 17480967322678) (lf 53287563) (lf 53287563)) (node (lf 14645746189) (lf 14183076237352) (lf 14645746189) (lf 14645746189)) (node (lf 16385086164110) (lf 16247770109988) (lf 16385086164110) (lf 16385086164110)) (node (lf 33484548789) (lf 12254925841450) (lf 33484548789) (lf 33484548789))) (node (node (lf 21647137417) (lf 17474107497488) (lf 21647137417) (lf 21647137417)) (node (lf 15717393957) (lf 66649134) (lf 15717393957) (lf 15717393957)) (node (lf 59093717) (lf 15971289976900) (lf 59093717) (lf 59093717)) (node (lf 199949) (lf 8315766725174314) (lf 199949) (lf 199949))) (node (node (lf 14863981684872) (lf 7190139271932952) (lf 14863981684872) (lf 14863981684872)) (node (lf 65896107) (lf 27702369356) (lf 65896107) (lf 65896107)) (node (lf 58983) (lf 16373517950984) (lf 58983) (lf 58983)) (lf 209221))) (node (node (node (lf 39131781) (lf 26213891100) (lf 39131781) (lf 39131781)) (node (lf 15829951136902) (lf 13218608606238) (lf 15829951136902) (lf 15829951136902)) (node (lf 31325522569) (lf 16797520160782) (lf 31325522569) (lf 31325522569)) (node (lf 61707947) (lf 13075780500494) (lf 61707947) (lf 61707947))) (node (node (lf 23257750155) (lf 54101582) (lf 23257750155) (lf 23257750155)) (node (lf 12342823) (lf 17070915889192) (lf 12342823) (lf 12342823)) (node (lf 124627) (lf 16246160021542) (lf 124627) (lf 124627)) (node (lf 66973415) (lf 16380778830910) (lf 66973415) (lf 66973415))) (node (node (lf 11422413333) (lf 8739762410133520) (lf 11422413333) (lf 11422413333)) (node (lf 32930883237) (lf 8740316997789748) (lf 32930883237) (lf 32930883237)) (node (lf 6237280849675981850) (lf 16799286225004) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 220445) (lf 8176268602279996) (lf 220445) (lf 220445))) (node (node (lf 9998691925764108) (lf 27420301336) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 25819441324) (lf 15343537888264) (lf 25819441324) (lf 25819441324)) (node (lf 120483) (lf 12253578421260) (lf 120483) (lf 120483)) (lf 214357))) (node (node (node (lf 43851399) (lf 14594742986782) (lf 43851399) (lf 43851399)) (node (lf 21001) (lf 33327476766) (lf 21001) (lf 21001)) (node (lf 14651005509) (lf 16247765915668) (lf 14651005509) (lf 14651005509)) (node (lf 66969323) (lf 8385170444404756) (lf 66969323) (lf 66969323))) (node (node (lf 10611335695) (lf 25807566864) (lf 10611335695) (lf 10611335695)) (node (lf 14910508559) (lf 7473128763594796) (lf 14910508559) (lf 14910508559)) (node (lf 45639) (lf 15972893773866) (lf 45639) (lf 45639)) (node (lf 33484820696) (lf 8315216164049956) (lf 33484820696) (lf 33484820696))) (node (node (lf 14592728181394) (lf 13215385795608) (lf 14592728181394) (lf 14592728181394)) (node (lf 13081309170838) (lf 28501911606) (lf 13081309170838) (lf 13081309170838)) (node (lf 113245) (lf 6695219449309192) (lf 113245) (lf 113245)) (lf 208167)) (node (node (lf 21650813585) (lf 33317474332) (lf 21650813585) (lf 21650813585)) (node (lf 17480567057566) (lf 15971274248200) (lf 17480567057566) (lf 17480567057566)) (node (lf 64344805) (lf 8385169370662924) (lf 64344805) (lf 64344805)) (lf 202089)))) (node (node (node (node (lf 75397) (lf 211867) (lf 75397) (lf 75397)) (node (lf 85667) (lf 17069842143260) (lf 85667) (lf 85667)) (node (lf 28642216581) (lf 28356681740) (lf 28642216581) (lf 28642216581)) (node (lf 64868007) (lf 8597924872222732) (lf 64868007) (lf 64868007))) (node (node (lf 7047339141565572) (lf 30115938350) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14641550885) (lf 14592978742312) (lf 14641550885) (lf 14641550885)) (node (lf 14919441935) (lf 14523743364132) (lf 14919441935) (lf 14919441935)) (node (lf 8813030826419378) (lf 11429486808100) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 2285640201) (lf 17061789061136) (lf 2285640201) (lf 2285640201)) (node (lf 63794867) (lf 33336389678) (lf 63794867) (lf 63794867)) (node (lf 8670640303869078) (lf 14526165583932) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 201607) (lf 8601226628356132) (lf 201607) (lf 201607))) (node (node (lf 6564361) (lf 14588952206360) (lf 6564361) (lf 6564361)) (node (lf 50166443) (lf 55672916) (lf 50166443) (lf 50166443)) (node (lf 12391577405141072) (lf 8315212405953544) (lf 12391577405141072) (lf 12391577405141072)) (lf 198973))) (node (node (node (lf 9703941) (lf 17480957361168) (lf 9703941) (lf 9703941)) (node (lf 15692243223684) (lf 17475986542622) (lf 15692243223684) (lf 15692243223684)) (node (lf 10890808901) (lf 14522663851022) (lf 10890808901) (lf 10890808901)) (node (lf 120427) (lf 6274107298039822) (lf 120427) (lf 120427))) (node (node (lf 53302923) (lf 30115987552) (lf 53302923) (lf 53302923)) (node (lf 25412589197) (lf 52465704) (lf 25412589197) (lf 25412589197)) (node (lf 10892384785) (lf 16797525927972) (lf 10892384785) (lf 10892384785)) (node (lf 17075377121460) (lf 22858997802) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 21512919176) (lf 13218604936208) (lf 21512919176) (lf 21512919176)) (node (lf 30702133) (lf 24474840116) (lf 30702133) (lf 30702133)) (node (lf 59093705) (lf 31730751568) (lf 59093705) (lf 59093705)) (node (lf 208141) (lf 12942099642410) (lf 208141) (lf 208141))) (node (node (lf 8141339) (lf 14044582942744) (lf 8141339) (lf 8141339)) (node (lf 17205419922586) (lf 34144844876) (lf 17205419922586) (lf 17205419922586)) (node (lf 6381115388755739682) (lf 9776977157132) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 216393))) (node (node (node (lf 51718789) (lf 26894700572) (lf 51718789) (lf 51718789)) (node (lf 5513169417) (lf 14182023470110) (lf 5513169417) (lf 5513169417)) (node (lf 15969948371080) (lf 14522128550932) (lf 15969948371080) (lf 15969948371080)) (node (lf 12814616116631596) (lf 11703824700436) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 27552717445) (lf 17484863044704) (lf 27552717445) (lf 27552717445)) (node (lf 16539175) (lf 65073192) (lf 16539175) (lf 16539175)) (node (lf 6128983214411523140) (lf 16795915839526) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 127609) (lf 6626091413294116) (lf 127609) (lf 127609))) (node (node (lf 4974933052512019460) (lf 27686640656) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 32932981397) (lf 34138553396) (lf 32932981397) (lf 32932981397)) (node (lf 128733) (lf 5779876012365832) (lf 128733) (lf 128733)) (node (lf 217375) (lf 8389848737566780) (lf 217375) (lf 217375))) (node (node (lf 10069198377858062) (lf 8740313239693336) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17062194719) (lf 15346490689544) (lf 17062194719) (lf 17062194719)) (node (lf 117349) (lf 21511577612) (lf 117349) (lf 117349)) (lf 214359))) (node (node (node (lf 70153) (lf 26219669544) (lf 70153) (lf 70153)) (node (lf 87595) (lf 45111336) (lf 87595) (lf 87595)) (node (lf 5984586550283113540) (lf 29973626916) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 66969295) (lf 6626364143719444) (lf 66969295) (lf 66969295))) (node (node (lf 10615537167) (lf 17474107488272) (lf 10615537167) (lf 10615537167)) (node (lf 11817489) (lf 7895890987624492) (lf 11817489) (lf 11817489)) (node (lf 60951) (lf 16385210637354) (lf 60951) (lf 60951)) (node (lf 130811) (lf 6908391025828900) (lf 130811) (lf 130811))) (node (node (lf 77335) (lf 8947708622027800) (lf 77335) (lf 77335)) (node (lf 16930540702870) (lf 14045667170376) (lf 16930540702870) (lf 16930540702870)) (node (lf 24422989) (lf 11703821554696) (lf 24422989) (lf 24422989)) (lf 204075)) (node (node (lf 30241275537) (lf 17065547159580) (lf 30241275537) (lf 30241275537)) (node (lf 25953925280) (lf 16383591111688) (lf 25953925280) (lf 25953925280)) (node (lf 62245573) (lf 6274519346467852) (lf 62245573) (lf 62245573)) (lf 200045)))) (node (node (node (node (lf 75399) (lf 205185) (lf 75399) (lf 75399)) (node (lf 7125357093) (lf 17070915889180) (lf 7125357093) (lf 7125357093)) (node (lf 8036082504795268) (lf 16247763818508) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16267907625) (lf 8316999649232908) (lf 16267907625) (lf 16267907625))) (node (node (lf 13764334260868) (lf 13770115026996) (lf 13764334260868) (lf 13764334260868)) (node (lf 16013861) (lf 26893914152) (lf 16013861) (lf 16013861)) (node (lf 6020685853485730830) (lf 14525353983012) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6705586425683814452) (lf 13078754262052) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 4463113) (lf 6415394811697168) (lf 4463113) (lf 4463113)) (node (lf 16017971) (lf 53516334) (lf 16017971) (lf 16017971)) (node (lf 31765077) (lf 16246165788732) (lf 31765077) (lf 31765077)) (node (lf 206083) (lf 6697972254930982) (lf 206083) (lf 206083))) (node (node (lf 21649239689) (lf 7049264343574552) (lf 21649239689) (lf 21649239689)) (node (lf 49637019) (lf 66683006) (lf 49637019) (lf 49637019)) (node (lf 15491736383648) (lf 12937536239624) (lf 15491736383648) (lf 15491736383648)) (lf 207165))) (node (node (node (lf 18094597) (lf 26212323352) (lf 18094597) (lf 18094597)) (node (lf 5298136284355380230) (lf 25811246110) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 10890807817) (lf 15349713500174) (lf 10890807817) (lf 10890807817)) (node (lf 62773995) (lf 6696457205206030) (lf 62773995) (lf 62773995))) (node (node (lf 10342375949) (lf 14045667956808) (lf 10342375949) (lf 10342375949)) (node (lf 31859235493) (lf 15420568410152) (lf 31859235493) (lf 31859235493)) (node (lf 13040392777) (lf 14525086070822) (lf 13040392777) (lf 13040392777)) (node (lf 31780407) (lf 16790411339818) (lf 31780407) (lf 31780407))) (node (node (lf 40708755) (lf 13769702936592) (lf 40708755) (lf 40708755)) (node (lf 8201194005) (lf 14182029237300) (lf 8201194005) (lf 8201194005)) (node (lf 56988313) (lf 16248990390376) (lf 56988313) (lf 56988313)) (node (lf 198933) (lf 8597928898754602) (lf 198933) (lf 198933))) (node (node (lf 79507) (lf 50409496) (lf 79507) (lf 79507)) (node (lf 8201198109) (lf 34145369166) (lf 8201198109) (lf 8201198109)) (node (lf 117443) (lf 5991532539160588) (lf 117443) (lf 117443)) (lf 210255))) (node (node (node (lf 3936775) (lf 99868) (lf 3936775) (lf 3936775)) (node (lf 10767881) (lf 8739489411272734) (lf 10767881) (lf 10767881)) (node (lf 20748875) (lf 14523739169812) (lf 20748875) (lf 20748875)) (node (lf 62248621) (lf 5851895635134484) (lf 62248621) (lf 62248621))) (node (node (lf 7189451020506244) (lf 10464698314768) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 29130287) (lf 7190004517333036) (lf 29130287) (lf 29130287)) (node (lf 29718055573) (lf 14525087119402) (lf 29718055573) (lf 29718055573)) (node (lf 62057) (lf 8385310030842916) (lf 62057) (lf 62057))) (node (node (lf 28628560531) (lf 33323806736) (lf 28628560531) (lf 28628560531)) (node (lf 16792832795796) (lf 14594346625078) (lf 16792832795796) (lf 16792832795796)) (node (lf 114331) (lf 9639001331720) (lf 114331) (lf 114331)) (lf 202021)) (node (node (lf 25677872795) (lf 33325903896) (lf 25677872795) (lf 25677872795)) (node (lf 66945727) (lf 15347295998984) (lf 66945727) (lf 66945727)) (node (lf 27576869) (lf 5992632050796556) (lf 27576869) (lf 27576869)) (lf 213345))) (node (node (node (lf 9808654857) (lf 83496) (lf 9808654857) (lf 9808654857)) (node (lf 10492233063875594) (lf 27669322792) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 31863445133) (lf 29975199786) (lf 31863445133) (lf 31863445133)) (node (lf 62511336) (lf 6626913899537428) (lf 62511336) (lf 62511336))) (node (node (lf 21378702983) (lf 13215383698448) (lf 21378702983) (lf 21378702983)) (node (lf 40814270480) (lf 33331146796) (lf 40814270480) (lf 40814270480)) (node (lf 111303) (lf 14525357653042) (lf 111303) (lf 111303)) (node (lf 33355375) (lf 8386134664569892) (lf 33355375) (lf 33355375))) (node (node (lf 14433815) (lf 13764315336728) (lf 14433815) (lf 14433815)) (node (lf 31747637) (lf 52527176) (lf 31747637) (lf 31747637)) (node (lf 59095757) (lf 6274106492733448) (lf 59095757) (lf 59095757)) (lf 201009)) (node (node (lf 30249665177) (lf 23580) (lf 30249665177) (lf 30249665177)) (node (lf 35395) (lf 14519710525452) (lf 35395) (lf 35395)) (node (lf 60132005) (lf 11701122520076) (lf 60132005) (lf 60132005)) (lf 209261))))) (node (node (node (node (node (lf 5637) (lf 205173) (lf 5637) (lf 5637)) (node (lf 15418974878864) (lf 25817541660) (lf 15418974878864) (lf 15418974878864)) (node (lf 11428729413) (lf 15346760174604) (lf 11428729413) (lf 11428729413)) (node (lf 62771943) (lf 8315762698642444) (lf 62771943) (lf 62771943))) (node (node (lf 4758337233298133508) (lf 51206188) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 88621) (lf 14592710305832) (lf 88621) (lf 88621)) (node (lf 16247378252996) (lf 31197053032) (lf 16247378252996) (lf 16247378252996)) (node (lf 124531) (lf 8597238751192084) (lf 124531) (lf 124531))) (node (node (lf 10877042234502) (lf 12526286295056) (lf 10877042234502) (lf 10877042234502)) (node (lf 10774259140945442) (lf 17066620905518) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 108183) (lf 16246163167282) (lf 108183) (lf 108183)) (node (lf 17557085609182) (lf 8316453114640420) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 41758355) (lf 7189452077160472) (lf 41758355) (lf 41758355)) (node (lf 31746601) (lf 53575756) (lf 31746601) (lf 31746601)) (node (lf 65119) (lf 6626087655197704) (lf 65119) (lf 65119)) (lf 197939))) (node (node (node (lf 99979) (lf 26210229264) (lf 99979) (lf 99979)) (node (lf 5263726380768838660) (lf 21218480158) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 54366919) (lf 14519711049742) (lf 54366919) (lf 54366919)) (node (lf 12674634408300584) (lf 8595176361568270) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 37558923) (lf 15419383005238) (lf 37558923) (lf 37558923)) (node (lf 28596749) (lf 33336389672) (lf 28596749) (lf 28596749)) (node (lf 16385086166214) (lf 15971281588260) (lf 16385086166214) (lf 16385086166214)) (node (lf 32947153589) (lf 12254388970534) (lf 32947153589) (lf 32947153589))) (node (node (lf 19499129481) (lf 15412515331088) (lf 19499129481) (lf 19499129481)) (node (lf 8201201173) (lf 55617582) (lf 8201201173) (lf 8201201173)) (node (lf 31765065) (lf 14526166108222) (lf 31765065) (lf 31765065)) (node (lf 206089) (lf 8386822127777830) (lf 206089) (lf 206089))) (node (node (lf 11015690987656) (lf 24199063576) (lf 11015690987656) (lf 11015690987656)) (node (lf 50161307) (lf 33338486856) (lf 50161307) (lf 50161307)) (node (lf 58981) (lf 13487292057608) (lf 58981) (lf 58981)) (lf 202053))) (node (node (node (lf 39129733) (lf 15419375140888) (lf 39129733) (lf 39129733)) (node (lf 24471487622) (lf 8738115021727774) (lf 24471487622) (lf 24471487622)) (node (lf 5912387943877872648) (lf 16247764342798) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62772939) (lf 12938341545998) (lf 62772939) (lf 62772939))) (node (node (lf 4830535840239196682) (lf 14183643782220) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 16241060825228) (lf 17070110579752) (lf 16241060825228) (lf 16241060825228)) (node (lf 43603) (lf 28363497510) (lf 43603) (lf 43603)) (node (lf 65400503) (lf 16380510395452) (lf 65400503) (lf 65400503))) (node (node (lf 11416119827) (lf 17480554707984) (lf 11416119827) (lf 11416119827)) (node (lf 25414690453) (lf 8950598598168628) (lf 25414690453) (lf 25414690453)) (node (lf 63051) (lf 16386966215788) (lf 63051) (lf 63051)) (node (lf 211229) (lf 8601228507404338) (lf 211229) (lf 211229))) (node (node (lf 9998691925767188) (lf 8950594840072216) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 50690733) (lf 34156379256) (lf 50690733) (lf 50690733)) (node (lf 118435) (lf 8595176093132812) (lf 118435) (lf 118435)) (lf 201041))) (node (node (node (lf 43848327) (lf 13424767036446) (lf 43848327) (lf 43848327)) (node (lf 27546149) (lf 27690310686) (lf 27546149) (lf 27546149)) (node (lf 54367883) (lf 28358778900) (lf 54367883) (lf 54367883)) (node (lf 16317982808236) (lf 6907426805663764) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 4165213707) (lf 19337852944) (lf 4165213707) (lf 4165213707)) (node (lf 14914706987) (lf 24472742956) (lf 14914706987) (lf 14914706987)) (node (lf 8600134121530516) (lf 28364546090) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33484826856) (lf 6907841270010916) (lf 33484826856) (lf 33484826856))) (node (node (lf 28635900549) (lf 39860248) (lf 28635900549) (lf 28635900549)) (node (lf 14444071) (lf 26891292726) (lf 14444071) (lf 14444071)) (node (lf 104091) (lf 5780425768183816) (lf 104091) (lf 104091)) (lf 200999)) (node (node (lf 7824008820896918) (lf 50352156) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 66944695) (lf 14526151952392) (lf 66944695) (lf 66944695)) (node (lf 30722597) (lf 11288805656588) (lf 30722597) (lf 30722597)) (lf 209251)))) (node (node (node (node (lf 4650039322884967428) (lf 201607) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 22051) (lf 98332) (lf 22051) (lf 22051)) (node (lf 28642218693) (lf 15349712975884) (lf 28642218693) (lf 28642218693)) (node (lf 64872167) (lf 8175712404011020) (lf 64872167) (lf 64872167))) (node (node (lf 20573393541) (lf 51216430) (lf 20573393541) (lf 20573393541)) (node (lf 28596779) (lf 13768341875752) (lf 28596779) (lf 28596779)) (node (lf 8318657665534092) (lf 15346766466084) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 64349875) (lf 13488902670356) (lf 64349875) (lf 64349875))) (node (node (lf 14177456430726) (lf 14175560028176) (lf 14177456430726) (lf 14177456430726)) (node (lf 47539859) (lf 17066889341998) (lf 47539859) (lf 47539859)) (node (lf 126663) (lf 16795918985266) (lf 126663) (lf 126663)) (node (lf 33354337) (lf 16789594480676) (lf 33354337) (lf 33354337))) (node (node (lf 48049799) (lf 12389920562200) (lf 48049799) (lf 48049799)) (node (lf 10985777690333208) (lf 54100046) (lf 10985777690333208) (lf 10985777690333208)) (node (lf 130783) (lf 6626362533106696) (lf 130783) (lf 130783)) (lf 208179))) (node (node (node (lf 68101) (lf 15419373043728) (lf 68101) (lf 68101)) (node (lf 12392634598532) (lf 14177439076382) (lf 12392634598532) (lf 12392634598532)) (node (lf 54365831) (lf 15346492262414) (lf 54365831) (lf 54365831)) (node (lf 61197001) (lf 16376747580430) (lf 61197001) (lf 61197001))) (node (node (lf 40705675) (lf 26894762056) (lf 40705675) (lf 40705675)) (node (lf 25412589221) (lf 14595394670632) (lf 25412589221) (lf 25412589221)) (node (lf 8389164117101710) (lf 16383598451748) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32943483573) (lf 12942120613930) (lf 32943483573) (lf 32943483573))) (node (node (lf 19498866824) (lf 13218336499728) (lf 19498866824) (lf 19498866824)) (node (lf 15717393941) (lf 13218614373428) (lf 15717393941) (lf 15717393941)) (node (lf 56994505) (lf 16246167885892) (lf 56994505) (lf 56994505)) (node (lf 203021) (lf 8597241703982122) (lf 203021) (lf 203021))) (node (node (lf 14864921996424) (lf 7471614250740760) (lf 14864921996424) (lf 14864921996424)) (node (lf 13081980261530) (lf 28507678796) (lf 13081980261530) (lf 13081980261530)) (node (lf 58987) (lf 16785836384264) (lf 58987) (lf 58987)) (lf 211273))) (node (node (node (lf 43326085) (lf 51141660) (lf 43326085) (lf 43326085)) (node (lf 15829951136902) (lf 24469072926) (lf 15829951136902) (lf 15829951136902)) (node (lf 31329718921) (lf 28361959444) (lf 31329718921) (lf 31329718921)) (node (lf 8812479994762410) (lf 8598062579612686) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27552717451) (lf 55658068) (lf 27552717451) (lf 27552717451)) (node (lf 16539179) (lf 55617576) (lf 16539179) (lf 16539179)) (node (lf 108179) (lf 16247770634278) (lf 108179) (lf 108179)) (node (lf 66973367) (lf 16798732839016) (lf 66973367) (lf 66973367))) (node (node (lf 11416119813) (lf 27418204176) (lf 11416119813) (lf 11416119813)) (node (lf 32930883221) (lf 28501387316) (lf 32930883221) (lf 32930883221)) (node (lf 114397) (lf 16799551514734) (lf 114397) (lf 114397)) (node (lf 210207) (lf 8317006091683900) (lf 210207) (lf 210207))) (node (node (lf 81439) (lf 7895475986406424) (lf 81439) (lf 81439)) (node (lf 97855) (lf 14519709476872) (lf 97855) (lf 97855)) (node (lf 124611) (lf 12940773193740) (lf 124611) (lf 124611)) (lf 217429))) (node (node (node (lf 52240007) (lf 42810398) (lf 52240007) (lf 52240007)) (node (lf 53801) (lf 34132786206) (lf 53801) (lf 53801)) (node (lf 10891856397) (lf 16383594257428) (lf 10891856397) (lf 10891856397)) (node (lf 62772943) (lf 8596276678510612) (lf 62772943) (lf 62772943))) (node (node (lf 10615529999) (lf 15412515321872) (lf 10615529999) (lf 10615529999)) (node (lf 12343849) (lf 27425544236) (lf 12343849) (lf 12343849)) (node (lf 45591) (lf 16246161070122) (lf 45591) (lf 45591)) (node (lf 33484296408) (lf 8596691142857764) (lf 33484296408) (lf 33484296408))) (node (node (lf 7471476828873860) (lf 7047752515075096) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16930540709030) (lf 30112530486) (lf 16930540709030) (lf 16930540709030)) (node (lf 25475669) (lf 6906325683415048) (lf 25475669) (lf 25475669)) (lf 197931)) (node (node (lf 25946308249) (lf 20508) (lf 25946308249) (lf 25946308249)) (node (lf 25954187937) (lf 15972884860936) (lf 25954187937) (lf 25954187937)) (node (lf 61196997) (lf 8596275604768780) (lf 61196997) (lf 61196997)) (lf 207209)))) (node (node (node (node (lf 83589) (lf 217471) (lf 83589) (lf 83589)) (node (lf 87715) (lf 53516316) (lf 87715) (lf 87715)) (node (lf 30791797381) (lf 29967294476) (lf 30791797381) (lf 30791797381)) (node (lf 60657319) (lf 13075512065036) (lf 60657319) (lf 60657319))) (node (node (lf 13763258682500) (lf 83502) (lf 13763258682500) (lf 13763258682500)) (node (lf 8199099917) (lf 15417615608872) (lf 8199099917) (lf 8199099917)) (node (lf 6020685853485732934) (lf 15348377084964) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 125557) (lf 11704364717092) (lf 125557) (lf 125557))) (node (node (lf 4464141) (lf 37769232) (lf 4464141) (lf 4464141)) (node (lf 63792787) (lf 98350) (lf 63792787) (lf 63792787)) (node (lf 111193) (lf 28369264700) (lf 111193) (lf 111193)) (node (lf 201987) (lf 8601364067310628) (lf 201987) (lf 201987))) (node (node (lf 9857674860046344) (lf 39869464) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50166427) (lf 58818656) (lf 50166427) (lf 50166427)) (node (lf 30257033889) (lf 12250341467144) (lf 30257033889) (lf 30257033889)) (lf 199997))) (node (node (node (lf 18092549) (lf 26212317208) (lf 18092549) (lf 18092549)) (node (lf 8034429470852228) (lf 6415396690745374) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 9816541705) (lf 15347297571854) (lf 9816541705) (lf 9816541705)) (node (lf 29153899) (lf 6625951021549582) (lf 29153899) (lf 29153899))) (node (node (lf 7118946179815563) (lf 98467) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 31859235499) (lf 17481623703592) (lf 31859235499) (lf 31859235499)) (node (lf 13040393801) (lf 14522670142502) (lf 13040393801) (lf 13040393801)) (node (lf 8742593090398388) (lf 15965777612842) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 75283) (lf 7893825645210640) (lf 75283) (lf 75283)) (node (lf 13912597) (lf 8949361647578164) (lf 13912597) (lf 13912597)) (node (lf 65389273) (lf 31999188048) (lf 65389273) (lf 65389273)) (node (lf 206095) (lf 8175716430542890) (lf 206095) (lf 206095))) (node (node (lf 41760403) (lf 14182021897240) (lf 41760403) (lf 41760403)) (node (lf 17205148865690) (lf 28508203086) (lf 17205148865690) (lf 17205148865690)) (node (lf 118501) (lf 8313288797461516) (lf 118501) (lf 118501)) (lf 211277))) (node (node (node (lf 51726981) (lf 28496930844) (lf 51726981) (lf 51726981)) (node (lf 21031) (lf 14594340333598) (lf 21031) (lf 21031)) (node (lf 8177644761352328) (lf 15346762271764) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 25028547090476) (lf 12253580518420) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 27560059533) (lf 65111672) (lf 27560059533) (lf 27560059533)) (node (lf 12340751) (lf 66649128) (lf 12340751) (lf 12340751)) (node (lf 6128138514200037396) (lf 16797526452262) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31779433) (lf 6907566392101924) (lf 31779433) (lf 31779433))) (node (node (lf 4974933053048890372) (lf 28491950096) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 32930876053) (lf 13769712898102) (lf 32930876053) (lf 32930876053)) (node (lf 113307) (lf 5990982246471688) (lf 113307) (lf 113307)) (node (lf 220447) (lf 8601229849581628) (lf 220447) (lf 220447))) (node (node (lf 10069198377856014) (lf 28494047256) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17062190623) (lf 14522125405192) (lf 17062190623) (lf 17062190623)) (node (lf 28627557) (lf 16239308101644) (lf 28627557) (lf 28627557)) (lf 212315))) (node (node (node (lf 5509489161) (lf 26894700584) (lf 5509489161) (lf 5509489161)) (node (lf 10488109895271434) (lf 24441805864) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 5984022775292528652) (lf 28363538470) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17486886587598) (lf 6696732888421396) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 4866635141830415366) (lf 10877015178256) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 20896906498064) (lf 8740315924047916) (lf 20896906498064) (lf 20896906498064)) (node (lf 6165082517612825622) (lf 16795916888106) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128755) (lf 12254099563556) (lf 128755) (lf 128755))) (node (node (lf 8139287) (lf 12389920559128) (lf 8139287) (lf 8139287)) (node (lf 8668436843023510) (lf 14183106124872) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 24422941) (lf 21510529032) (lf 24422941) (lf 24422941)) (lf 207147)) (node (node (lf 30249665183) (lf 45111324) (lf 30249665183) (lf 30249665183)) (node (lf 25953925280) (lf 16385201724424) (lf 25953925280) (lf 25953925280)) (node (lf 62245541) (lf 6626363069977612) (lf 62245541) (lf 62245541)) (lf 203117)))) (node (node (node (node (lf 83591) (lf 13420736819216) (lf 83591) (lf 83591)) (node (lf 13569905189) (lf 55617564) (lf 13569905189) (lf 13569905189)) (node (lf 8036632260609156) (lf 16383592160268) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 12674634408839208) (lf 16374054821900) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 71179) (lf 14044992935988) (lf 71179) (lf 71179)) (node (lf 11815437) (lf 27430787112) (lf 11815437) (lf 11815437)) (node (lf 6020685853350202382) (lf 14526159292452) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 13096641922902068) (lf 15964972306468) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 10876099081) (lf 7259819748120592) (lf 10876099081) (lf 10876099081)) (node (lf 13919781) (lf 14596199980078) (lf 13919781) (lf 13919781)) (node (lf 23374361) (lf 16247776401468) (lf 23374361) (lf 23374361)) (node (lf 207763) (lf 6909078489036838) (lf 207763) (lf 207763))) (node (node (lf 21649238665) (lf 7190001832978456) (lf 21649238665) (lf 21649238665)) (node (lf 65895091) (lf 27432884296) (lf 65895091) (lf 65895091)) (node (lf 30257297568) (lf 8175711867140104) (lf 30257297568) (lf 30257297568)) (lf 209815))) (node (node (node (lf 9710085) (lf 26212326424) (lf 9710085) (lf 9710085)) (node (lf 5299825684777029154) (lf 14589757512734) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 14112033289) (lf 14525348215822) (lf 14112033289) (lf 14112033289)) (node (lf 65919723) (lf 8385307078052878) (lf 65919723) (lf 65919723))) (node (node (lf 10346570253) (lf 14183106911304) (lf 10346570253) (lf 10346570253)) (node (lf 31855037069) (lf 17069842143272) (lf 31855037069) (lf 31855037069)) (node (lf 10891858449) (lf 15349719791654) (lf 10891858449) (lf 10891858449)) (node (lf 33353271) (lf 16791485081650) (lf 33353271) (lf 33353271))) (node (node (lf 47000211) (lf 14044580845584) (lf 47000211) (lf 47000211)) (node (lf 15719492133) (lf 14594346100788) (lf 15719492133) (lf 15719492133)) (node (lf 65385113) (lf 16248993536104) (lf 65385113) (lf 65385113)) (node (lf 202005) (lf 8316591358901290) (lf 202005) (lf 202005))) (node (node (lf 79499) (lf 7472851201331224) (lf 79499) (lf 79499)) (node (lf 21723555584028) (lf 30120394836) (lf 21723555584028) (lf 21723555584028)) (node (lf 117411) (lf 6273007517968396) (lf 117411) (lf 117411)) (lf 213327))) (node (node (node (lf 10228231) (lf 34142485532) (lf 10228231) (lf 10228231)) (node (lf 27546151) (lf 26885001246) (lf 27546151) (lf 27546151)) (node (lf 54368971) (lf 14525081352212) (lf 54368971) (lf 54368971)) (node (lf 31871310509) (lf 5992633124538388) (lf 31871310509) (lf 31871310509))) (node (node (lf 14041896524426) (lf 13214578389008) (lf 14041896524426) (lf 14041896524426)) (node (lf 29122063) (lf 24204306476) (lf 29122063) (lf 29122063)) (node (lf 32941386389) (lf 15349720840234) (lf 32941386389) (lf 32941386389)) (node (lf 62041) (lf 8596416264948772) (lf 62041) (lf 62041))) (node (node (lf 28635900563) (lf 34129116176) (lf 28635900563) (lf 28635900563)) (node (lf 16791892478100) (lf 15418980352054) (lf 16791892478100) (lf 16791892478100)) (node (lf 108235) (lf 11014210853896) (lf 108235) (lf 108235)) (lf 204069)) (node (node (lf 21650812559) (lf 34131213336) (lf 21650812559) (lf 21650812559)) (node (lf 25954184863) (lf 14523736024072) (lf 25954184863) (lf 25954184863)) (node (lf 30726757) (lf 6274107029604364) (lf 30726757) (lf 30726757)) (lf 215393))) (node (node (node (lf 4757210232804084740) (lf 99880) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 45438603) (lf 28476202024) (lf 45438603) (lf 45438603)) (node (lf 31867640517) (lf 28366684210) (lf 31867640517) (lf 31867640517)) (node (lf 62511336) (lf 6697282644239380) (lf 62511336) (lf 62511336))) (node (node (lf 27821153927) (lf 8736601314180112) (lf 27821153927) (lf 27821153927)) (node (lf 40814268432) (lf 34136456236) (lf 40814268432) (lf 40814268432)) (node (lf 126681) (lf 14526162962482) (lf 126681) (lf 126681)) (node (lf 33353279) (lf 8597240898675748) (lf 33353279) (lf 33353279))) (node (node (lf 40185491) (lf 14039194292248) (lf 40185491) (lf 40185491)) (node (lf 14438937) (lf 14183642995788) (lf 14438937) (lf 14438937)) (node (lf 58043085) (lf 6625950216243208) (lf 58043085) (lf 58043085)) (lf 203057)) (node (node (lf 30249665169) (lf 12531118139420) (lf 30249665169) (lf 30249665169)) (node (lf 101059) (lf 15344344246284) (lf 101059) (lf 101059)) (node (lf 118375) (lf 8174475453420556) (lf 118375) (lf 118375)) (lf 205711))))) (node (node (node (node (node (lf 5639) (lf 203659) (lf 5639) (lf 5639)) (node (lf 15418974875792) (lf 14592978742300) (lf 15418974875792) (lf 15418974875792)) (node (lf 5840188786643076100) (lf 14522663326732) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64869095) (lf 8597237677450252) (lf 64869095) (lf 64869095))) (node (node (lf 20573393543) (lf 26219669550) (lf 20573393543) (lf 20573393543)) (node (lf 11818533) (lf 17066620905512) (lf 11818533) (lf 11818533)) (node (lf 15145852569740) (lf 31733923948) (lf 15145852569740) (lf 15145852569740)) (node (lf 30729779) (lf 8316450967156756) (lf 30729779) (lf 30729779))) (node (node (lf 7258857692533894) (lf 25807573008) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5516420680164066322) (lf 47212590) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 114375) (lf 16247773780018) (lf 114375) (lf 114375)) (node (lf 17557085600958) (lf 8386821859342372) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 48049811) (lf 7470927055968280) (lf 48049811) (lf 48049811)) (node (lf 31746585) (lf 14596228294734) (lf 31746585) (lf 31746585)) (node (lf 48671) (lf 6696456399899656) (lf 48671) (lf 48671)) (lf 202035))) (node (node (node (lf 83603) (lf 26222862352) (lf 83603) (lf 83603)) (node (lf 5263726381305709572) (lf 12528165343262) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 60658375) (lf 15344344770574) (lf 60658375) (lf 60658375)) (node (lf 65393383) (lf 11428945218574) (lf 65393383) (lf 65393383))) (node (node (lf 40704651) (lf 47793718) (lf 40704651) (lf 40704651)) (node (lf 8199096845) (lf 98344) (lf 8199096845) (lf 8199096845)) (node (lf 15283559959694) (lf 15972892200996) (lf 15283559959694) (lf 15283559959694)) (node (lf 33484557013) (lf 12941583743014) (lf 33484557013) (lf 33484557013))) (node (node (lf 21647138445) (lf 17061789064208) (lf 21647138445) (lf 21647138445)) (node (lf 15719492147) (lf 58769454) (lf 15719492147) (lf 15719492147)) (node (lf 23368217) (lf 16795922131006) (lf 23368217) (lf 23368217)) (node (lf 208137) (lf 8597928361883686) (lf 208137) (lf 208137))) (node (node (lf 7610840062175368) (lf 13218607033368) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 65896115) (lf 34143796296) (lf 65896115) (lf 65896115)) (node (lf 51747) (lf 15961199517704) (lf 51747) (lf 51747)) (lf 204101))) (node (node (node (lf 43324037) (lf 51195928) (lf 43324037) (lf 43324037)) (node (lf 30917873314) (lf 24200636446) (lf 30917873314) (lf 30917873314)) (node (lf 5912387943877871624) (lf 16383592684558) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62772907) (lf 8175712672446478) (lf 62772907) (lf 62772907))) (node (node (lf 4830535840238408708) (lf 53577292) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 16243074880652) (lf 54041640) (lf 16243074880652) (lf 16243074880652)) (node (lf 109267) (lf 15971282112550) (lf 109267) (lf 109267)) (node (lf 66973427) (lf 25543352382) (lf 66973427) (lf 66973427))) (node (node (lf 7121154581) (lf 7472850127589392) (lf 7121154581) (lf 7121154581)) (node (lf 32932981427) (lf 27427641396) (lf 32932981427) (lf 32932981427)) (node (lf 38427) (lf 16386969361516) (lf 38427) (lf 38427)) (node (lf 212253) (lf 8386962519522364) (lf 212253) (lf 212253))) (node (node (lf 9998691925767180) (lf 7895338547451928) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 49638061) (lf 15343269451784) (lf 49638061) (lf 49638061)) (node (lf 124651) (lf 11291505739788) (lf 124651) (lf 124651)) (lf 211285))) (node (node (node (lf 52236935) (lf 25812614174) (lf 52236935) (lf 52236935)) (node (lf 10766857) (lf 28495620126) (lf 10766857) (lf 10766857)) (node (lf 8247326714725514) (lf 15971277393940) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 122479) (lf 11289879398420) (lf 122479) (lf 122479))) (node (node (lf 10607664651) (lf 19339425808) (lf 10607664651) (lf 10607664651)) (node (lf 14910510607) (lf 50419756) (lf 14910510607) (lf 14910510607)) (node (lf 8599858840176788) (lf 29975158826) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33484826840) (lf 11704343745572) (lf 33484826840) (lf 33484826840))) (node (node (lf 12389946041476) (lf 6062590089247768) (lf 12389946041476) (lf 12389946041476)) (node (lf 16543271) (lf 27428165686) (lf 16543271) (lf 16543271)) (node (lf 128667) (lf 5991532002289672) (lf 128667) (lf 128667)) (lf 202023)) (node (node (lf 7824008820894862) (lf 27400359964) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 66944671) (lf 28355633160) (lf 66944671) (lf 66944671)) (node (lf 26511909) (lf 8174063136557068) (lf 26511909) (lf 26511909)) (lf 199017)))) (node (node (node (node (lf 69253) (lf 213919) (lf 69253) (lf 69253)) (node (lf 26147) (lf 17069305270300) (lf 26147) (lf 26147)) (node (lf 30789702341) (lf 14526153000972) (lf 30789702341) (lf 30789702341)) (node (lf 62770887) (lf 8316449893414924) (lf 62770887) (lf 62770887))) (node (node (lf 27017945737) (lf 26894700590) (lf 27017945737) (lf 27017945737)) (node (lf 8199099941) (lf 14043220831272) (lf 8199099941) (lf 8199099941)) (node (lf 16247378249868) (lf 14522669618212) (lf 16247378249868) (lf 16247378249868)) (node (lf 64874163) (lf 8598475701782548) (lf 64874163) (lf 64874163))) (node (node (lf 14177456166022) (lf 14587878461456) (lf 14177456166022) (lf 14177456166022)) (node (lf 63793843) (lf 47737902) (lf 63793843) (lf 63793843)) (node (lf 102039) (lf 16797529598002) (lf 102039) (lf 102039)) (node (lf 100724832) (lf 8389845516341284) (lf 100724832) (lf 100724832))) (node (node (lf 6414433838244998) (lf 12527360039960) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 21456596520984) (lf 15421667328084) (lf 21456596520984) (lf 21456596520984)) (node (lf 114335) (lf 6696731277808648) (lf 114335) (lf 114335)) (lf 202041))) (node (node (node (lf 3412485) (lf 42803216) (lf 3412485) (lf 3412485)) (node (lf 15692245060258) (lf 15414394376222) (lf 15692245060258) (lf 15692245060258)) (node (lf 8106588688450694) (lf 14522126978062) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65393353) (lf 5851894829828110) (lf 65393353) (lf 65393353))) (node (node (lf 44899979) (lf 27431632972) (lf 44899979) (lf 44899979)) (node (lf 23264578189) (lf 15420031537192) (lf 23264578189) (lf 23264578189)) (node (lf 10892384841) (lf 16385209064484) (lf 10892384841) (lf 10892384841)) (node (lf 17075377129684) (lf 13079559568426) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 21512920204) (lf 7893688206256144) (lf 21512920204) (lf 21512920204)) (node (lf 16017957) (lf 7190143030029364) (lf 16017957) (lf 16017957)) (node (lf 65385173) (lf 16247778498628) (lf 65385173) (lf 65385173)) (node (lf 204045) (lf 6697972791801898) (lf 204045) (lf 204045))) (node (node (lf 14864921995400) (lf 24467500056) (lf 14864921995400) (lf 14864921995400)) (node (lf 17205419926698) (lf 30118297676) (lf 17205419926698) (lf 17205419926698)) (node (lf 54851) (lf 11014211902476) (lf 54851) (lf 54851)) (lf 213321))) (node (node (node (lf 51714693) (lf 26219669532) (lf 51714693) (lf 51714693)) (node (lf 10767909) (lf 13769706606622) (lf 10767909) (lf 10767909)) (node (lf 15971962424516) (lf 14521860114452) (lf 15971962424516) (lf 15971962424516)) (node (lf 121453) (lf 16374323257358) (lf 121453) (lf 121453))) (node (node (lf 27560057483) (lf 55674452) (lf 27560057483) (lf 27560057483)) (node (lf 12342799) (lf 58769448) (lf 12342799) (lf 12342799)) (node (lf 109141) (lf 16383598976038) (lf 109141) (lf 109141)) (node (lf 64868023) (lf 5992772710976548) (lf 64868023) (lf 64868023))) (node (node (lf 11422415381) (lf 7895474912664592) (lf 11422415381) (lf 11422415381)) (node (lf 25414683285) (lf 30112006196) (lf 25414683285) (lf 25414683285)) (node (lf 113363) (lf 5005819820644360) (lf 113363) (lf 113363)) (node (lf 213279) (lf 15968178839612) (lf 213279) (lf 213279))) (node (node (lf 10069194215795726) (lf 8739900922829848) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8470158879) (lf 28361953288) (lf 8470158879) (lf 8470158879)) (node (lf 124579) (lf 13078212148236) (lf 124579) (lf 124579)) (lf 221525))) (node (node (node (lf 43855495) (lf 51199006) (lf 43855495) (lf 43855495)) (node (lf 27546121) (lf 14591636559912) (lf 27546121) (lf 27546121)) (node (lf 14651005453) (lf 16795911120916) (lf 14651005453) (lf 14651005453)) (node (lf 66969319) (lf 6626089265810452) (lf 66969319) (lf 66969319))) (node (node (lf 10611334667) (lf 17061789054992) (lf 10611334667) (lf 10611334667)) (node (lf 12343825) (lf 8950872402335788) (lf 12343825) (lf 12343825)) (node (lf 42567) (lf 16247771682858) (lf 42567) (lf 42567)) (node (lf 66975475) (lf 6626916047021092) (lf 66975475) (lf 66975475))) (node (node (lf 14592727393412) (lf 8736602387921944) (lf 14592727393412) (lf 14592727393412)) (node (lf 16930540709014) (lf 33333768246) (lf 16930540709014) (lf 16930540709014)) (node (lf 25475661) (lf 10188757149704) (lf 25475661) (lf 25475661)) (lf 199979)) (node (node (lf 30241275545) (lf 12530044393500) (lf 30241275545) (lf 30241275545)) (node (lf 25953925280) (lf 16246152157192) (lf 25953925280) (lf 25953925280)) (node (lf 61196965) (lf 5992769489751052) (lf 61196965) (lf 61196965)) (lf 209257)))) (node (node (node (node (lf 99973) (lf 201089) (lf 99973) (lf 99973)) (node (lf 91811) (lf 17070110579740) (lf 91811) (lf 91811)) (node (lf 8036632798268098) (lf 15972885909516) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8671741968485542) (lf 8316587332369420) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 13764332424324) (lf 99886) (lf 13764332424324) (lf 13764332424324)) (node (lf 14645746219) (lf 47737896) (lf 14645746219) (lf 14645746219)) (node (lf 6020121941324106766) (lf 14525085546532) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16271059509) (lf 12254120535076) (lf 16271059509) (lf 16271059509))) (node (node (lf 4464137) (lf 17474107494416) (lf 4464137) (lf 4464137)) (node (lf 8527149196461202) (lf 52465710) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 25473621) (lf 15971287879740) (lf 25473621) (lf 25473621)) (node (lf 203659) (lf 6626366559638566) (lf 203659) (lf 203659))) (node (node (lf 21649239701) (lf 6415945641256984) (lf 21649239701) (lf 21649239701)) (node (lf 65896125) (lf 65110136) (lf 65896125) (lf 65896125)) (node (lf 30257297624) (lf 8597237140579336) (lf 30257297624) (lf 30257297624)) (lf 203069))) (node (node (node (lf 5511685) (lf 11222520970264) (lf 5511685) (lf 5511685)) (node (lf 85543) (lf 8737565265909790) (lf 85543) (lf 85543)) (node (lf 10890808841) (lf 14523737596942) (lf 10890808841) (lf 10890808841)) (node (lf 28628523) (lf 8385169639098382) (lf 28628523) (lf 28628523))) (node (node (lf 72205) (lf 100032) (lf 72205) (lf 72205)) (node (lf 31855040141) (lf 14183613110312) (lf 31855040141) (lf 31855040141)) (node (lf 10892382737) (lf 15347303863334) (lf 10892382737) (lf 10892382737)) (node (lf 16868812368052) (lf 16240655521834) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 13380115) (lf 24465402896) (lf 13380115) (lf 13380115)) (node (lf 30698021) (lf 13769712373812) (lf 30698021) (lf 30698021)) (node (lf 59093657) (lf 32002333776) (lf 59093657) (lf 59093657)) (node (lf 211217) (lf 8316453919946794) (lf 211217) (lf 211217))) (node (node (lf 41760395) (lf 14594338760728) (lf 41760395) (lf 41760395)) (node (lf 17205417301146) (lf 30118821966) (lf 17205417301146) (lf 17205417301146)) (node (lf 120549) (lf 11015017211916) (lf 120549) (lf 120549)) (lf 212301))) (node (node (node (lf 6907426824589445) (lf 28505319452) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 10767881) (lf 17068241514526) (lf 10767881) (lf 10767881)) (node (lf 15971962424456) (lf 14522665423892) (lf 15971962424456) (lf 15971962424456)) (node (lf 25028545517612) (lf 13490531108884) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 11839114384516) (lf 66668158) (lf 11839114384516) (lf 11839114384516)) (node (lf 29122087) (lf 14179318127660) (lf 29122087) (lf 29122087)) (node (lf 6128983214411523092) (lf 14523744937002) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 62069) (lf 11429465836580) (lf 62069) (lf 62069))) (node (node (lf 4974933053049678340) (lf 30102568976) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 12943601780884) (lf 14044590807094) (lf 12943601780884) (lf 12943601780884)) (node (lf 114379) (lf 6624300948789256) (lf 114379) (lf 114379)) (lf 198949)) (node (node (lf 5155429569463331854) (lf 30104666136) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50691767) (lf 15346759126024) (lf 50691767) (lf 50691767)) (node (lf 30724709) (lf 16376747056140) (lf 30724709) (lf 30724709)) (lf 207763))) (node (node (node (lf 9804456457) (lf 27431573544) (lf 9804456457) (lf 9804456457)) (node (lf 10492233332577826) (lf 50355240) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 31863445189) (lf 29974151206) (lf 31863445189) (lf 31863445189)) (node (lf 62773993) (lf 8315214016566292) (lf 62773993) (lf 62773993))) (node (node (lf 21378702987) (lf 10877016751120) (lf 21378702987) (lf 21378702987)) (node (lf 40814270504) (lf 28499290156) (lf 40814270504) (lf 40814270504)) (node (lf 111315) (lf 16797527500842) (lf 111315) (lf 111315)) (node (lf 128747) (lf 8175028430464036) (lf 128747) (lf 128747))) (node (node (lf 14430743) (lf 12527360036888) (lf 14430743) (lf 14430743)) (node (lf 14445097) (lf 15420056715336) (lf 14445097) (lf 14445097)) (node (lf 24418845) (lf 5851894024521736) (lf 24418845) (lf 24418845)) (lf 208171)) (node (node (lf 25946305169) (lf 50355228) (lf 25946305169) (lf 25946305169)) (node (lf 50691232) (lf 16795907975176) (lf 50691232) (lf 50691232)) (node (lf 64342725) (lf 6696731814679564) (lf 64342725) (lf 64342725)) (lf 204141)))) (node (node (node (node (lf 99975) (lf 19337856528) (lf 99975) (lf 99975)) (node (lf 5262036981152760836) (lf 58769436) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8036632797480068) (lf 16385202773004) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 12673603213496360) (lf 8600948529221644) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 3938827) (lf 14594748753972) (lf 3938827) (lf 3938827)) (node (lf 28596773) (lf 27699223592) (lf 28596773) (lf 28596773)) (node (lf 27836386959) (lf 15350793013284) (lf 27836386959) (lf 27836386959)) (node (lf 13096848483985460) (lf 16239850215460) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 21242381) (lf 23123220496) (lf 21242381) (lf 21242381)) (node (lf 13919765) (lf 17070110579758) (lf 13919765) (lf 13919765)) (node (lf 25473609) (lf 16383604743228) (lf 25473609) (lf 25473609)) (node (lf 209815) (lf 12941562771494) (lf 209815) (lf 209815))) (node (node (lf 29167530645) (lf 7260370577680408) (lf 29167530645) (lf 29167530645)) (node (lf 49632923) (lf 8739907365280840) (lf 49632923) (lf 49632923)) (node (lf 30257295520) (lf 8316449356544008) (lf 30257295520) (lf 30257295520)) (lf 222127))) (node (node (node (lf 18098693) (lf 13424497027096) (lf 18098693) (lf 18098693)) (node (lf 5299825134215644166) (lf 17063668112414) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 14114132489) (lf 14526153525262) (lf 14114132489) (lf 14114132489)) (node (lf 62248651) (lf 6626363338413070) (lf 62248651) (lf 62248651))) (node (node (lf 10346576397) (lf 15420057501768) (lf 10346576397) (lf 10346576397)) (node (lf 31859235469) (lf 53516328) (lf 31859235469) (lf 31859235469)) (node (lf 13040392721) (lf 14525354507302) (lf 13040392721) (lf 13040392721)) (node (lf 65400563) (lf 13081975487548) (lf 65400563) (lf 65400563))) (node (node (lf 7400970914441363) (lf 14182019800080) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15719492117) (lf 17068247281716) (lf 15719492117) (lf 15719492117)) (node (lf 47691) (lf 16386429344872) (lf 47691) (lf 47691)) (node (lf 205077) (lf 8319477576945706) (lf 205077) (lf 205077))) (node (node (lf 8194894349) (lf 7895063669542936) (lf 8194894349) (lf 8194894349)) (node (lf 42428819500) (lf 33341632596) (lf 42428819500) (lf 42428819500)) (node (lf 120551) (lf 6624851241478156) (lf 120551) (lf 120551)) (lf 215375))) (node (node (node (lf 10231303) (lf 26213896222) (lf 10231303) (lf 10231303)) (node (lf 14103629321) (lf 8739764289181726) (lf 14103629321) (lf 14103629321)) (node (lf 61709003) (lf 15349715073044) (lf 61709003) (lf 61709003)) (node (lf 62245581) (lf 6274108103346196) (lf 62245581) (lf 62245581))) (node (node (lf 14041895736452) (lf 7469551592681488) (lf 14041895736452) (lf 14041895736452)) (node (lf 8468059687) (lf 7049404466883628) (lf 8468059687) (lf 8468059687)) (node (lf 32939281045) (lf 14525355555882) (lf 32939281045) (lf 32939281045)) (node (lf 33485089513) (lf 6274522567693348) (lf 33485089513) (lf 33485089513))) (node (node (lf 24333593221) (lf 20411594776) (lf 24333593221) (lf 24333593221)) (node (lf 16792832788628) (lf 17068247806006) (lf 16792832788628) (lf 16792832788628)) (node (lf 128723) (lf 6624438387743752) (lf 128723) (lf 128723)) (lf 207141)) (node (node (lf 25677872783) (lf 12079132) (lf 25677872783) (lf 25677872783)) (node (lf 34276212407) (lf 14525078206472) (lf 34276212407) (lf 34276212407)) (node (lf 28625477) (lf 6625950753114124) (lf 28625477) (lf 28625477)) (lf 217441))) (node (node (node (lf 4758337232222555140) (lf 34142485544) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 61692587) (lf 30089960488) (lf 61692587) (lf 61692587)) (node (lf 29715958413) (lf 29977296946) (lf 29715958413) (lf 29715958413)) (node (lf 122092) (lf 6908388878345236) (lf 122092) (lf 122092))) (node (node (lf 27824824975) (lf 21244165136) (lf 27824824975) (lf 27824824975)) (node (lf 40813744144) (lf 12531118139438) (lf 40813744144) (lf 40813744144)) (node (lf 111255) (lf 28366643250) (lf 111255) (lf 111255)) (node (lf 33349183) (lf 6909078220601380) (lf 33349183) (lf 33349183))) (node (node (lf 41759383) (lf 14588952203288) (lf 41759383) (lf 41759383)) (node (lf 31747625) (lf 14595959859276) (lf 31747625) (lf 31747625)) (node (lf 30122813644) (lf 11288268785672) (lf 30122813644) (lf 30122813644)) (lf 204081)) (node (node (lf 13215790084240) (lf 25817016348) (lf 13215790084240) (lf 13215790084240)) (node (lf 102083) (lf 29972568076) (lf 102083) (lf 102083)) (node (lf 29151847) (lf 8315212942824460) (lf 29151847) (lf 29151847)) (lf 218023))))) (node (node (node (node (node (lf 9735) (lf 215971) (lf 9735) (lf 9735)) (node (lf 18979) (lf 47737884) (lf 18979) (lf 18979)) (node (lf 5840189336398889988) (lf 15347297047564) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61198023) (lf 6909074999375884) (lf 61198023) (lf 61198023))) (node (node (lf 27015844487) (lf 24445217838) (lf 27015844487) (lf 27015844487)) (node (lf 16013867) (lf 47212584) (lf 16013867) (lf 16013867)) (node (lf 16245364197516) (lf 32002359406) (lf 16245364197516) (lf 16245364197516)) (node (lf 64875251) (lf 8386819711858708) (lf 64875251) (lf 64875251))) (node (node (lf 14175577117830) (lf 13763241594896) (lf 14175577117830) (lf 14175577117830)) (node (lf 10774258872239122) (lf 17478939338798) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 126687) (lf 16383602121778) (lf 126687) (lf 126687)) (node (lf 17557083503806) (lf 8597928093448228) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 41758343) (lf 7893139524179992) (lf 41758343) (lf 41758343)) (node (lf 31740441) (lf 15420862021710) (lf 31740441) (lf 31740441)) (node (lf 115423) (lf 11425707740168) (lf 115423) (lf 115423)) (lf 205107))) (node (node (node (lf 99987) (lf 13770105589776) (lf 99987) (lf 99987)) (node (lf 24338844293) (lf 25811243038) (lf 24338844293) (lf 24338844293)) (node (lf 52792967) (lf 29972569102) (lf 52792967) (lf 52792967)) (node (lf 61198025) (lf 13078212672526) (lf 61198025) (lf 61198025))) (node (node (lf 44898955) (lf 51211318) (lf 44898955) (lf 44898955)) (node (lf 14641547789) (lf 14045636759592) (lf 14641547789) (lf 14641547789)) (node (lf 16385086166158) (lf 16246159497252) (lf 16385086166158) (lf 16385086166158)) (node (lf 33484556981) (lf 16377557605414) (lf 33484556981) (lf 33484556981))) (node (node (lf 21647138441) (lf 37772304) (lf 21647138441) (lf 21647138441)) (node (lf 7126927893) (lf 65073198) (lf 7126927893) (lf 7126927893)) (node (lf 31765017) (lf 28371361860) (lf 31765017) (lf 31765017)) (node (lf 198925) (lf 16377544482854) (lf 198925) (lf 198925))) (node (node (lf 14864921996436) (lf 7049401782529048) (lf 14864921996436) (lf 14864921996436)) (node (lf 50157211) (lf 8739907902151756) (lf 50157211) (lf 50157211)) (node (lf 54887) (lf 16236078473224) (lf 54887) (lf 54887)) (lf 206149))) (node (node (node (lf 51712645) (lf 17480959458328) (lf 51712645) (lf 51712645)) (node (lf 30913938566) (lf 8949221255833630) (lf 30913938566) (lf 30913938566)) (node (lf 31325523593) (lf 16385203297294) (lf 31325523593) (lf 31325523593)) (node (lf 65918635) (lf 8386818906552334) (lf 65918635) (lf 65918635))) (node (node (lf 4830535840239196676) (lf 17482178690124) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 16243074877580) (lf 17482429013032) (lf 16243074877580) (lf 16243074877580)) (node (lf 108227) (lf 15972892725286) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 16243339876414) (lf 64874167) (lf 64874167))) (node (node (lf 11416121877) (lf 26881331216) (lf 11416121877) (lf 11416121877)) (node (lf 24340417173) (lf 27696077876) (lf 24340417173) (lf 24340417173)) (node (lf 63003) (lf 16799283079276) (lf 63003) (lf 63003)) (node (lf 215325) (lf 13494271379516) (lf 215325) (lf 215325))) (node (node (lf 5119330265992800268) (lf 8739763483875352) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25953659565) (lf 14518904167432) (lf 25953659565) (lf 25953659565)) (node (lf 120515) (lf 11703822603276) (lf 120515) (lf 120515)) (lf 212309))) (node (node (node (lf 39657095) (lf 13770109259806) (lf 39657095) (lf 39657095)) (node (lf 27546149) (lf 30106239006) (lf 27546149) (lf 27546149)) (node (lf 105037) (lf 16246155302932) (lf 105037) (lf 105037)) (node (lf 17074789935) (lf 8314801699702804) (lf 17074789935) (lf 17074789935))) (node (node (lf 6316368399) (lf 12526286288912) (lf 6316368399) (lf 6316368399)) (node (lf 14914706983) (lf 26888671276) (lf 14914706983) (lf 14914706983)) (node (lf 8600133718083732) (lf 15971283161130) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17144231350488) (lf 8174478674646052) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14588969297028) (lf 6344065068055576) (lf 14588969297028) (lf 14588969297028)) (node (lf 25683650215) (lf 27696602166) (lf 25683650215) (lf 25683650215)) (node (lf 8811378329097370) (lf 6624850704607240) (lf 8811378329097370) (lf 8811378329097370)) (lf 207143)) (node (node (lf 7824008685366414) (lf 28476198940) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34275683999) (lf 29966245896) (lf 34275683999) (lf 34275683999)) (node (lf 62247653) (lf 8314800625960972) (lf 62247653) (lf 62247653)) (lf 201065)))) (node (node (node (node (lf 71301) (lf 210303) (lf 71301) (lf 71301)) (node (lf 84643) (lf 52465692) (lf 84643) (lf 84643)) (node (lf 30791801541) (lf 15350786721804) (lf 30791801541) (lf 30791801541)) (node (lf 62770855) (lf 8386818638116876) (lf 62770855) (lf 62770855))) (node (node (lf 10464723799172) (lf 27431573550) (lf 10464723799172) (lf 10464723799172)) (node (lf 6051088909) (lf 14180660309032) (lf 6051088909) (lf 6051088909)) (node (lf 106063) (lf 15347303339044) (lf 106063) (lf 106063)) (node (lf 65922739) (lf 8601224480872468) (lf 65922739) (lf 65922739))) (node (node (lf 74257) (lf 15412515328016) (lf 74257) (lf 74257)) (node (lf 48064147) (lf 27699223598) (lf 48064147) (lf 48064147)) (node (lf 126615) (lf 14525360274492) (lf 126615) (lf 126615)) (node (lf 199555) (lf 8600951750447140) (lf 199555) (lf 199555))) (node (node (lf 78361) (lf 25809673240) (lf 78361) (lf 78361)) (node (lf 50166451) (lf 17070934782036) (lf 50166451) (lf 50166451)) (node (lf 115297) (lf 11700585649160) (lf 115297) (lf 115297)) (lf 205113))) (node (node (node (lf 5509637) (lf 51191824) (lf 5509637) (lf 5509637)) (node (lf 15691169481860) (lf 41439262) (lf 15691169481860) (lf 15691169481860)) (node (lf 102985) (lf 15346760698894) (lf 102985) (lf 102985)) (node (lf 17073763371208) (lf 5992632319232014) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 53288587) (lf 28505374804) (lf 53288587) (lf 53288587)) (node (lf 31855040165) (lf 17069305270312) (lf 31855040165) (lf 31855040165)) (node (lf 13040393805) (lf 16795915315236) (lf 13040393805) (lf 13040393805)) (node (lf 17075377129652) (lf 13491876431914) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 21512920200) (lf 24196966416) (lf 21512920200) (lf 21512920200)) (node (lf 16017941) (lf 7471618008837172) (lf 16017941) (lf 16017941)) (node (lf 56994457) (lf 31193878608) (lf 56994457) (lf 56994457)) (node (lf 206093) (lf 6909079025907754) (lf 206093) (lf 206093))) (node (node (lf 79387) (lf 13769705033752) (lf 79387) (lf 79387)) (node (lf 17205419926682) (lf 33339535436) (lf 17205419926682) (lf 17205419926682)) (node (lf 58947) (lf 6624438924614668) (lf 58947) (lf 58947)) (lf 214345))) (node (node (node (lf 43330181) (lf 51216412) (lf 43330181) (lf 43330181)) (node (lf 10767909) (lf 14044584515614) (lf 10767909) (lf 10767909)) (node (lf 14870436743304) (lf 15346493835284) (lf 14870436743304) (lf 14870436743304)) (node (lf 25028547102764) (lf 11291507836948) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 23257750149) (lf 58820192) (lf 23257750149) (lf 23257750149)) (node (lf 29122091) (lf 17484844941352) (lf 29122091) (lf 29122091)) (node (lf 15725791765) (lf 16385209588774) (lf 15725791765) (lf 15725791765)) (node (lf 8953906156129462) (lf 6274247689784356) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 4973805503337735172) (lf 8739899849088016) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32932981413) (lf 33333243956) (lf 32932981413) (lf 32932981413)) (node (lf 113355) (lf 11013942417416) (lf 113355) (lf 113355)) (node (lf 215327) (lf 16243057795132) (lf 215327) (lf 215327))) (node (node (lf 10069198377858070) (lf 27688737816) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062194735) (lf 14521856968712) (lf 17062194735) (lf 17062194735)) (node (lf 8530729332999330) (lf 13490529011724) (lf 8530729332999330) (lf 8530729332999330)) (lf 210263))) (node (node (node (lf 52252295) (lf 17480961031198) (lf 52252295) (lf 52252295)) (node (lf 27546121) (lf 17065547159592) (lf 27546121) (lf 27546121)) (node (lf 14649952781) (lf 16797521733652) (lf 14649952781) (lf 14649952781)) (node (lf 62770895) (lf 6907564244618260) (lf 62770895) (lf 62770895))) (node (node (lf 10611334663) (lf 37763088) (lf 10611334663) (lf 10611334663)) (node (lf 12341777) (lf 27693980716) (lf 12341777) (lf 12341777)) (node (lf 36375) (lf 16383600024618) (lf 36375) (lf 36375)) (node (lf 66975467) (lf 6697284791723044) (lf 66975467) (lf 66975467))) (node (node (lf 14592728181380) (lf 21246262296) (lf 14592728181380) (lf 14592728181380)) (node (lf 16929599868054) (lf 34139077686) (lf 16929599868054) (lf 16929599868054)) (node (lf 25475613) (lf 8313700577454088) (lf 25475613) (lf 25475613)) (lf 203051)) (node (node (lf 25946308241) (lf 14041878648860) (lf 25946308241) (lf 25946308241)) (node (lf 50691260) (lf 16247762769928) (lf 50691260) (lf 50691260)) (node (lf 64346853) (lf 6626088192068620) (lf 64346853) (lf 64346853)) (lf 199021)))) (node (node (node (node (lf 71303) (lf 203137) (lf 71303) (lf 71303)) (node (lf 84517) (lf 54041628) (lf 84517) (lf 84517)) (node (lf 7473132551373956) (lf 16246153205772) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 119401) (lf 13487828928524) (lf 119401) (lf 119401))) (node (node (lf 13764334260870) (lf 34142485550) (lf 13764334260870) (lf 13764334260870)) (node (lf 14641550861) (lf 17479207775272) (lf 14641550861) (lf 14641550861)) (node (lf 6020685853485732878) (lf 15349719267364) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 13096848487663668) (lf 12941315307556) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 21242383) (lf 11839089432592) (lf 21242383) (lf 21242383)) (node (lf 92725) (lf 17069842143278) (lf 92725) (lf 92725)) (node (lf 23374409) (lf 15972898492476) (lf 23374409) (lf 23374409)) (node (lf 205711) (lf 6626916315456550) (lf 205711) (lf 205711))) (node (node (lf 20574972553) (lf 13218338596888) (lf 20574972553) (lf 20574972553)) (node (lf 49637035) (lf 17488083483768) (lf 49637035) (lf 49637035)) (node (lf 15491736383648) (lf 6909074462504968) (lf 15491736383648) (lf 15491736383648)) (lf 205117))) (node (node (node (lf 9705989) (lf 13421544225816) (lf 9705989) (lf 9705989)) (node (lf 7394316839) (lf 23126890526) (lf 7394316839) (lf 7394316839)) (node (lf 14114132549) (lf 14525079779342) (lf 14114132549) (lf 14114132549)) (node (lf 29152811) (lf 6626088460504078) (lf 29152811) (lf 29152811))) (node (node (lf 6047408653) (lf 34142519422) (lf 6047408653) (lf 6047408653)) (node (lf 25412586125) (lf 14595931543592) (lf 25412586125) (lf 25412586125)) (node (lf 13040393745) (lf 14523743888422) (lf 13040393745) (lf 13040393745)) (node (lf 17075373451444) (lf 16378094476330) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 39660179) (lf 8949356815739920) (lf 39660179) (lf 39660179)) (node (lf 30698005) (lf 14044590282804) (lf 30698005) (lf 30698005)) (node (lf 65385161) (lf 32804497488) (lf 65385161) (lf 65385161)) (node (lf 220433) (lf 8386822664648746) (lf 220433) (lf 220433))) (node (node (lf 81563) (lf 17068239941656) (lf 81563) (lf 81563)) (node (lf 96829) (lf 33340059726) (lf 96829) (lf 96829)) (node (lf 124645) (lf 5780426305054732) (lf 124645) (lf 124645)) (lf 216397))) (node (node (node (lf 69127) (lf 30115938332) (lf 69127) (lf 69127)) (node (lf 27546151) (lf 50412574) (lf 27546151) (lf 27546151)) (node (lf 15971962423432) (lf 15347299144724) (lf 15971962423432) (lf 15971962423432)) (node (lf 62248653) (lf 16789066016788) (lf 62248653) (lf 62248653))) (node (node (lf 14038137640068) (lf 66684542) (lf 14038137640068) (lf 14038137640068)) (node (lf 16539151) (lf 45112364) (lf 16539151) (lf 16539151)) (node (lf 32940337813) (lf 15348378657834) (lf 32940337813) (lf 32940337813)) (node (lf 31779433) (lf 8174203796737060) (lf 31779433) (lf 31779433))) (node (node (lf 24333593235) (lf 8952243033784336) (lf 24333593235) (lf 24333593235)) (node (lf 16792832795812) (lf 14182029761590) (lf 16792832795812) (lf 16792832795812)) (node (lf 128735) (lf 6905775927597064) (lf 128735) (lf 128735)) (lf 199973)) (node (node (lf 21650814607) (lf 8952244107526168) (lf 21650814607) (lf 21650814607)) (node (lf 50691743) (lf 14522662278152) (lf 50691743) (lf 50691743)) (node (lf 27576901) (lf 16789063919628) (lf 27576901) (lf 27576901)) (lf 211297))) (node (node (node (lf 9808650761) (lf 30115938344) (lf 9808650761) (lf 9808650761)) (node (lf 5372023466279846922) (lf 26862443560) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 27567950477) (lf 28364587050) (lf 27567950477) (lf 27567950477)) (node (lf 62511336) (lf 8596688995374100) (lf 62511336) (lf 62511336))) (node (node (lf 27821153931) (lf 6414432739015696) (lf 27821153931) (lf 27821153931)) (node (lf 20896906498064) (lf 30109909036) (lf 20896906498064) (lf 20896906498064)) (node (lf 114393) (lf 14525089216562) (lf 114393) (lf 114393)) (node (lf 130687) (lf 8315765919867940) (lf 130687) (lf 130687))) (node (node (lf 8138247) (lf 25809670168) (lf 8138247) (lf 8138247)) (node (lf 14445081) (lf 17069324169288) (lf 14445081) (lf 14445081)) (node (lf 59095765) (lf 5992631513925640) (lf 59095765) (lf 59095765)) (lf 198961)) (node (node (lf 30241272465) (lf 28476202012) (lf 30241272465) (lf 30241272465)) (node (lf 50690208) (lf 15343538936844) (lf 50690208) (lf 50690208)) (node (lf 64342693) (lf 6907838048785420) (lf 64342693) (lf 64342693)) (lf 207213)))) (node (node (node (node (lf 75403) (lf 19344936976) (lf 75403) (lf 75403)) (node (lf 5263726381306497570) (lf 65073180) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 101959) (lf 16795909023756) (lf 101959) (lf 101959)) (node (lf 6489412817325690920) (lf 8601223407130636) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 11278859) (lf 51210292) (lf 11278859) (lf 11278859)) (node (lf 16013837) (lf 28504533032) (lf 16013837) (lf 16013837)) (node (lf 32132404879) (lf 28362973220) (lf 32132404879) (lf 32132404879)) (node (lf 33484564181) (lf 16789606033444) (lf 33484564181) (lf 33484564181))) (node (node (lf 21242377) (lf 12526286298128) (lf 21242377) (lf 21242377)) (node (lf 30698035) (lf 54041646) (lf 30698035) (lf 30698035)) (node (lf 31769177) (lf 16385215355964) (lf 31769177) (lf 31769177)) (node (lf 198921) (lf 8175715893671974) (lf 198921) (lf 198921))) (node (node (lf 29165431433) (lf 7471476811786264) (lf 29165431433) (lf 29165431433)) (node (lf 65895083) (lf 27701320776) (lf 65895083) (lf 65895083)) (node (lf 52837) (lf 8386818101245960) (lf 52837) (lf 52837)) (lf 198981))) (node (node (node (lf 18106885) (lf 25812611096) (lf 18106885) (lf 18106885)) (node (lf 5299825683971458054) (lf 41442334) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5912387943877872708) (lf 29967818766) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62248619) (lf 8597237945885710) (lf 62248619) (lf 62248619))) (node (node (lf 4829408839209325572) (lf 52528712) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 12942525941900) (lf 17482160576552) (lf 12942525941900) (lf 12942525941900)) (node (lf 13040390673) (lf 15349988228134) (lf 13040390673) (lf 13040390673)) (node (lf 66974455) (lf 15968193531964) (lf 66974455) (lf 66974455))) (node (node (lf 76309) (lf 17068237844496) (lf 76309) (lf 76309)) (node (lf 15717386773) (lf 50423860) (lf 15717386773) (lf 15717386773)) (node (lf 47643) (lf 16386432490600) (lf 47643) (lf 47643)) (node (lf 213273) (lf 8601227433662506) (lf 213273) (lf 213273))) (node (node (lf 9996488740972556) (lf 8739488605966360) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 21723555584028) (lf 34146942036) (lf 21723555584028) (lf 21723555584028)) (node (lf 124647) (lf 6906326220285964) (lf 124647) (lf 124647)) (lf 216399))) (node (node (node (lf 37556871) (lf 26213899294) (lf 37556871) (lf 37556871)) (node (lf 21029) (lf 27421874206) (lf 21029) (lf 21029)) (node (lf 53843595) (lf 14525349788692) (lf 53843595) (lf 53843595)) (node (lf 62245549) (lf 6625951826855956) (lf 62245549) (lf 62245549))) (node (node (lf 14041896524420) (lf 8736188997316624) (lf 14041896524420) (lf 14041896524420)) (node (lf 6319525391) (lf 7260510700989484) (lf 6319525391) (lf 6319525391)) (node (lf 8600134121530564) (lf 14526160865322) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484559065) (lf 6626366291203108) (lf 33484559065) (lf 33484559065))) (node (node (lf 28628560517) (lf 25809664024) (lf 28628560517) (lf 28628560517)) (node (lf 93751) (lf 50424886) (lf 93751) (lf 93751)) (node (lf 108187) (lf 9776440286216) (lf 108187) (lf 108187)) (lf 208165)) (node (node (lf 25677344399) (lf 24172843036) (lf 25677344399) (lf 25677344399)) (node (lf 34276212383) (lf 15349711927304) (lf 34276212383) (lf 34276212383)) (node (lf 28625445) (lf 6696319497816076) (lf 28625445) (lf 28625445)) (lf 221537))) (node (node (node (lf 4758337233296296964) (lf 15419380383788) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 61691531) (lf 23592) (lf 61691531) (lf 61691531)) (node (lf 31863442061) (lf 28369305660) (lf 31863442061) (lf 31863442061)) (node (lf 122088) (lf 12251952079892) (lf 122088) (lf 122088))) (node (node (lf 27824823947) (lf 8947707548285968) (lf 27824823947) (lf 27824823947)) (node (lf 91699) (lf 13768073439278) (lf 91699) (lf 91699)) (node (lf 108231) (lf 15971285258290) (lf 108231) (lf 108231)) (node (lf 6885977045520137278) (lf 12941294336036) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 40185479) (lf 15413589069848) (lf 40185479) (lf 40185479)) (node (lf 31747609) (lf 15420593586252) (lf 31747609) (lf 31747609)) (node (lf 49759) (lf 8174062599686152) (lf 49759) (lf 49759)) (lf 207153)) (node (node (lf 15414813339792) (lf 14042952394780) (lf 15414813339792) (lf 15414813339792)) (node (lf 104131) (lf 14521858017292) (lf 104131) (lf 104131)) (node (lf 27577895) (lf 8385581687526412) (lf 27577895) (lf 27577895)) (lf 199029))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10594df7e79f821de54db2f68d013ffc41e1178e232f68be634042a71249b5610797ca388869a6b682a6025856e1179f522f69b466d2899e1358dae5369f7653742a738886826c9869a6b684926d58e366ac806a56c9f526d187f22f0899e39e881223382a62379b4e2f98e7331f8cc50a9dab256c9f526d184926d58bc2388869a6b6806a1fc899e38d86826c98e7a204826a342841e6c78ff27d18be6117801a7f38e1e39c8eee3ff82a20a98d3205c870e1795fcf04f8e221a69ada1a09b2609a84926d58d0a1068e361078ed63c184ee1828c6e1b19b526c38c1e1234e7b09a8d0a1068f3e3d28e1e38b8f0639e90067f386097d1db466ac9f466d355b3388869a6b6806a1a09b2609a84926d58d0a1068e36155857211384526c78ff26d38c6a04f8bb613b8ed63b78e1e38a8e723f78ffe3c2860a56c88ce2379b461fd883a2669fcf34c86fe0a855b33289b4d388c4926d58e367f29b462f08e222f99b4e7f09ab224388de56c85566c78ff27d15fc3107809615b84557d1cc6a105813e2379f45388c4926d59fca6d18bc21fc841e1168462155856e15c80560279b1e3fc9ab26d39ada105813e31a88de26784ee2048ed64048f3d124c41e2fb84923889b321a785561165fa7034848d7b1ce524ffd0163bc4e231249ec61569ab22fb855e38d841e4ff84621a986926b69b260de806a106826a1dd8f223c98f2a3878e2238a8f063f38e767e2860e0a786be1b18b462d486f61bf9b0e30d848a3049b494ffdab26d38e36029844e0279b462439ada237837a4ff5ec71248bee38d841e116845e1a986920259ada6c99ab20de841a1dd8f223879f8e3c19b0e1b19f89124cbee38d841e6c784163fc8492116845e1a9869e0259ada6cc9f866ac44933fc9b1e1058bee38d841e7b19b4e31a9fa616280967e784623b58ede1a986923878e2a6b69b263bb8fde3c2826a17c9f8a18385ea08786be1b18b461359b0e3289b4a2338c1206b802e1245fa76c79ec66d38c6a3fc84161a7856e7f29ab26d1813e2378bba7d1df3e13b5ec715d9ab215c9b323fc9b1e1058e367b186a67e19ad93fcdb1e7c7859a3fc80d26af5ec715d9ab215c9b326c784162fb8e361078462006809e6b69f863fcdb1e1079f1e167848e3079b5138dce367b14e3b38e8ff1397d0123b04e371059b1e18b841e3978e362f9855e1164e5f1069b261059b1e10785067d2845538dce367f08e5e6d55ec718b841e7b1850611684562f980966d385466ac5ec718b841e7b18be6116846215c809e6cc865e6b65ec718b9fca6d187f21079b4e38d9b562ed9fa67f08e5e6c79ec61188056025809e6ac9ada04f88de7d19f7213c5ec738d9b567f08e5e6c79fa66d38bb618b9fca6d1841e2db9fce6ac856e6cc864a19e9b266b69ec67ac8fde7ec8e1e3b59f9d7f3c13e2379f3e13c5fcb10780a62fc84617f0ce366d5862e1078456027866e6b65fa738d9b566d3862e1078c6231a9b1e39784560078501397c5567f04e376d3862e1078bee11684620158096029809e6ac9b466b68e3631a9fa538ddb4e2ee88de1fc8ca23f98fee38a8e363d18e5e204829a062813e7e9dfa66c74ecb38a8ec93f1cb6238e8fc57f1c7fa035894230688597f0c6626cc5fbf31a84e97eeced63878eee17a5fb731d8c7a2b35f9f1419f9d7ecdb1e7c785961b39b417ebc5ea7eacec24048eed7e9c5561979b317d2c0966ac853e7d25fa33458d5d7e7df9a13a9ab231a85766d35f9b04f85121395f973b19f934058ed97e3c01a007848e2de85017e2c26a1804f0f38b8f0d7e1c37a04f85261dd84e67e0df723c85f7f1fd80a62fc88317dec7f60298bf220d5f7729689c97dcd0123b55f6f2ff8c357dacec23878fca30d491b00b8501243c91a2a7890d7d9c8be2445f633fb9f5f3ea8e5d7d6ce567d5d00a3d15f5310780a62fc845d7d3d00a3ac5f4b1cb9b317d1ce4e3cf818a0a688117d0cc8a1405f3f3288ed64048fdd7cecaee2948b2d7cdc41602e85be11e5f334088e95085c9e63a7900e3e84213084802e0855b1b1be870e4d25b0b02d8bfe11e5b036c29b021689b196c2c5921659b097cbcd162f48d597cacc1e7c9cc723395f232c38e062b089453d8cffa3d85f1f6c385926c75f1b2c38a622cb5f172c38a662cc5edb2c39ed97b5cb127b55f1332385017c3c7667c2cdea3798b9d22bdec20f3836a01448a322b89f22285f071fd89ba2fa8839320cc863208acd7c0ca720d45eff29c83557becfb2311d01a3e34c433118b3e3105ef72b989a67bcc3827bbcf924038e8d7bacade0e08b227b9ce8a4068fb17b8c8b22395edf2988b0e7b48a9e2ca5edb22d89497b5c8462545ed32118b0e2525ecf3788e0d7b2cb0e2bc8b293e1c8b62414f4329d83550d6cc922b343470d689fa0d1475b3d090163e147571d68aca1d55ec731a8c9d7b0c3060d983cd7afc36e0f15ebb4db96ba1bb96797adc2f20e7415305281522b35eb309d86297abc40e1105eab02481ad) (ReplayFast.packedGroup 6 0x2482ca00f81b9825c9923768d217ddc98a7dd49c72628af6271609326289c526fc81626f608f26289bd39fce8a39f484f0d882e67d0839d04cc30e2138a2104bc12e00681317f3cc527f3608b3508d4e2e760870a3a023261a021820c6121d7607f3348cda2e7607b29d834d81dd0223eb60732c687b681bc3120f15fb329d9fb181ac36a07a83c1819cd86818ca6e3168dd1407d022407605f3168d01816cd860c4a05718486d9814c7ae1f8604f1f083127af604b3168cfd811c7c66c7604321188a980fc88a3e3cf8e3d6d01a3d6600f29da00d3e4d00e3e4603b1a286d980dcf8e4068e7d80ccde235fa02f2c587b2382602b3e3901a3a6602326aa01f3e4900e3a38385803c3d60be834d7f7cc063815fcf35f8b163128b9e3778cd23815fb30c0834d3a2d01a3a25f9b0c08d961b65f430e19f3b3a590223a15f1f2c39f397c1cd527b4ca5a3725b570da83c5110c07e1105b4f2bd88162705b4b2319ed16d0c14e7d04c273098c222885b1f3789afb3658e096b6cbaa5f3cda630d55b302481b94ffc14e06a501315e87913acca6e372483b4ff8ead06fc2a66be81be6c7872e6cc865a14c883a7f38eb13b5c6ca300a00d06fc1be6d082a66be84be14285963b59b327f988393b5c1be6d085960a99afa14284be10397ca5f387361cc9ada56c8eaa3ab90124058ed63bc9f9a7ef85e66ac9b4e0879ffe15e81b56b6c2a66be850a12f840e5f297ce18b866619a9ada6d59fde6d284423aa90123b59f9a7ef84ea6ac9b4e3189ffe15e9b532f78cc56d2c2a66be97ca5f39f0556cc83a6cc82a66be84be807a02120ec2a66be84be196883906fc2a66be84be10387421c79b1e6cc850a196883a3aa90123b581be6d4859e31b84e906fc2a66be9b321969b1e14284be20e8eae4058fce3aa90123b595b22d08b4e31a9b4e0a99afa12f8cea06f9b4956cc2a66be9b1e142842a10384f213a81427c79fb256c41bf36c8c3506dc1b600781bd809ca760d45f072f28bbe6d19b4e02888ea7c160230a99afa103843e10e8bc67f79b55246cc1e322891a125601f0a99afa103868a1a19b566b68bc601d84453b6c8de3284ec331b85ca05084ed20ec2a66be840e20e45bf02e85be1038ec211e8b3e2d3843e801a0153b0c40e3b08ec640490163aa8eda10f8b42805483b10f9fda10e8bbe6d5883a6d3601b08180ce2885f2327c89f67c84f2f3fd8f2d805c14216f84ed804caee271600f103849e1738475204c7f22378811802cace05488ee06e60077dc8ea9800c01a0814f4f3ea8f4d7ffc8f22408acd7fec2767fdc0920b25ff33028b9d7fbc84e0145feb1fc899e2035f8716681427e15fe73ab93fe17a5fe30de9fd17f7c2a66be805601f80766d19ada26e82760b6483b2f782a66be805601f807601b9b466b69ab21fd89ba20e5fdb1038bc619d843d7f5cc663275fd304e822605f5f87103850a1395f4b02889ba0b64dd732c8b9d371cdc627d8dd53f4d00a3f45abf0dd837201455b36af8c1e0348495537c4167e14e534058e51401cede3b29f353ffc5b217a4ff33228cf53c8c3721d74f0710486c61814e5b3b090123bb85e50efc3be0814e3731f850138bd00a3f94e2b7ea85f5387c7f620ec8fe20e4d371fc8bc226788112d2c41e027869a11948f736b8c4123ac8f623a8acd124c5061fc84910a9ce3610782a61419f526d187f22d2845e1168056025809e6ac9ada144854614f9b1e6d39b327d28c7e1a79b266d584933318bc226784912d2c2a61419f526d187f238d8ba22f98bee6d39b5615185161509ab26c79b320259fc2053869a1a09ada6c981ba267807a124c8ce39e88110aad0123c142a70a984926d595b26ac82aa34d8b422d28bc26d19f527f2855e6c78ff204f84ee3b58e1e3c88e2a6b6868e4014e2b6ac9b3238d877f0de877d34dc2aa2f995b26ac82a66cc84926d58e3610790065378ffe118855e1a39b1e3fc9ada105813e0de806a1df8f223ca8f2e3878e2a38b8ed64008e5a13b818a2d588ce34d899a2679b467d1c7f620e54df56c9ab20a99b321249b5638d80a60279b466b6837a267877e3ca8e2a4008daa34e50070aa8be60a984921079b264018ffe116809e1ac500710682aa0a99b3238d855e6c78ff253742ab56c9ab20a99b321249b5638d9b4e2ed94da40187f60299fca7d188ce20e899a0aa868e6c98d0a34d90027f3ce2a3ca87797e7c0de28842ab2669b562ed9ada0de806a1df93d63ca8e2a39d90020aa870e34e5f474019fca0a99b321249b566d38bb656c9ab238d9f9e6c9868e6b6837a1df9f463cb5f9f1249b566d38bb638d8d0a7e78fe638a900234b5f9f1249b566d38bb632a50071249b566d38bb656c9ab26d188de4019f4738b8fea32a50076d195b26ac9b4e1249b562ed82a66cc94da38d9f466b6841e02784621a39b26342900634bcdaa34b4f4b3d29f833fd90057d1c8de01c87f22ed837a267877e2049f563ca55b30a99b3238d80963ff855a6c78ff2)) (q (ReplayFast.packedGroup 6 0x2f812188ac2e60749b09889c7ca887622300c82c9887cde2382621b3828e061e58cca0e9892e885cf7e3a86117349a115884c09206a620f2e7a20b2308cd625162070db83cd880c03e0b261ff2df8d593e3cf8e26861fb3a78f7a6c261f78348e0524fcc8224f88c987cc84625261ef22f890987ac84224a4b6330d8b623f361e7023882d878cbde37361df22e8acd876ca1a252431705181b90c2c3160c261d72998b29874c2e60d88399238c80626988e23db8f95854cae2201a15226943070c1805182ccbea20c4d6f3118f3a3a089aa0c98d26277a0b1358cd6e2db8d61873ca662ce61cb7ab883b20e85f9871ca8a24a61c30c1827986fcf8e22061bb307849586ddf4e7ab61b306f82a61ab61af3658e0980de0360c961ab05381b9869caee2948b29868c0a62fc8465249c8b2249619f2b7a18d866c6121b461832858dd185dc0a220c61633548dc582ce18222160872858dcd808cc9a33c60172f588297efcd863735f8f21188997e2c0ca2885ef7207a08d7bac09e272430b0c28051124c63e1245b0b2c0a17540cca5e858501b29da155405cae6808484f2c2884d403cae68214e7b18f8e7922bcb1a22b500b2619ef53fecafe7ba4c3328b8c313fdc5965374fe32bfa0b1110cbca11041332c681313f6c41280548132ee8811246c4262464fc31069f8912ec4ba6c24fab1059fbd3e9c4267e343a32c283a111cc41211c460b1068609181c41a181460f106860d180c41a180447b104847911dc41211d44ef10584ed139c41613944f310584f113ac41613a480b1fc8809203c7f2203443f103843d112c40e112492b2c0892926ac98626a49a326189a10eacb0a0ea439b2c283990e9cb0a0e94dff2c18dfd24dcb0224d49332c08931249cb02249492f2c0892d111c40e111443b1038439005d00a0054e774028e75390d00a3904f1b4028f192d8d0162d84f274058f253abd0163ab4fa34058fe13dbcffa3db49e740389e52a4d01a2a44f6b4068f693cdcf363f64f533cd8f51399cfaa3994e473ea8e453c7cff640c4e273fd8f1d2d8cfc22d84a933e98a91279cfa227940173898015865cbfe11fc41211f61930bc839f2c2839d863ca422c8cafe2c849bf2958af626f5fdf2c59fdd84fca7684f5b572c69b55862c3f68374d3701e8d353b0c4163b05fa71089fa56d0c4266d05f131099f117b3cb167b344671078465118c41e118482b1fd882920dc7f620d4d232648d2109ec99609e445b1078459117c41e11744571078455125c4221254b2f2c38b2d123c422123448b1088489121c42212149cf26289cd270c98a27049cb26289c9232c7fe232482f1fd882d20cc7f620c494b2c489492cecb0e2ce485b1fe8859140c426140494f2c4894d251cb1225149532c48951255cb122554e072c58e05383cb163835b2706f9b2518ac42a18a5eb310a9eb13d0c3023d043cb2c683c90f0cb1a0f043c72c683c5382cb163824e132c58e1183dc7c283d6097362a095861ca627b25ec32c69ec130cc97630c618330b8dc50f3cb1a0f3617f1e5a14185ec84a28861770e68a8a24a617322d89117f7cd927f7616f2bba0cd85acb122118a21859cd7e3728dd234f9fcd858c34e0d582b2836606b2c6a069857c88e2884f4735f8dd138bce2e3d14f5b2109ee22208f5a3da615b0c08351855cd7e3728dd23509fcd854cf8e21f614f0be9ebd852c8b62bc8905851c3da81361432c282e60e760b7259a12d3d7c41e82d4f3b4038f5d3a4cf3a3a44f0b4028f0984fcd86374613b05c9ba12cdcb0e0f88b3530ccc3203b88062225afb2c687ce6be61370688051269c986269613305c83892cacb0e2ca612f210888583ccaea83c612b29d8dc9849cdd23038a21808c29a808612335f8dc9847c29a0e14e330058faa38c5f9b1f19f99846cbce2e75eb72c287a27ad60472c5a045845c98609f89a9844cb0a1e69eb5828c846828502329c811a098825e05181ba02680922278a1a0d24e6f3ce8e6d3dcd0223dc4e371098e352cccb0e0f68b31843cdc28259fcd842c98628c829a34a8ae626a49bf26289bd6d3c98a6d3610727e8a1e37261033608c4a37060ff2888dc231688597e6c6127e660fb0be8b1a0f483c20d5834e07a82ae83642c70a383850adc2c60ad805183dcb1a0c4836e0f360f305c838183bc8b62b35b1f0a68ae634aa0211b5c7aa2c39b1d1b4c6d228786d583acaa22a9875d813cb1a81360e72c38b3181bcaa62a5a06d838c11a7bf60df2c38b35836c1160428051835c98620189a12ccca6a2cc4f9f4088f9e27960d33628d922e760cf2c38a622ca50274098f7f3fe8f7d82bc7be2c68de282b8e097afcb1a1f29ebd832c6121ac60c72648acd830cd8637260bf277832582ec0ea0c960b72f6845982acb1a82a60b328e897e2c860af2838a1e82ac7ae7af6013262a0113a9cf3a3a94e834038e81829cd8235e8b9d400d00a40060a3338894581dcb161ef83c62b28e093a5e0763a5609f3778dda2e7609b) (ReplayFast.packedGroup 6 0x10e64fb2c48b1a93e64ff2c48b1a16585ae678988e93ec15a034821993dca7637464f3197866678364ef12f84d665264eb29b8a7604a64e70568501938c0de0348949937c13e93564db01b9ead935cc6e167a4d317b9f9213b64cb02ea4c9933c5ee7b18181932cbfe1699fab17b9faa11e64c73d48e49930c842259892992fca6a0fc834d908cd1618a5cff02082469085ccb7329cfe1999de5732c63618e9cc992ec66618e9ded92dc0c20cba48592cccde2148945207caf622d8cba207890592bc8922f5808e20d62db258a2d9878cbce878415709c81560144f073428f0592ac08e2f5889220c64a7156809606e64a3157a435927e49e76b84b26bf649f12784ca6c4649b009804206a649713184ae1369ae9924c14e800e00206b648f9239e661429e01923c50e14c9dcd922e48a7808536705648b14f85326f264870218129920cda691fc99e564647b007803e0b3647700680320b36473011802a06e646f0cd811d91ac08a919cbe6117624f28aa24d918c3d60f1645f2fb8459916c09611546d71b58e9990bcc722f9a42e1196457054a2117b9cb227b98389788ddd61459e21914dbd61519e21912e44a145850a77b644f00f82d9912de5214e9db9911c1528fa81a9910e4421bf86f24c564434c6870a57e643f90f9df619b9cb990fc66a1999d0590ec5121429bb56c7ca326c75be36f8853676e64372f9845990cc0920b6642f009802a83462732ba817a0e34393307a2710dfc37e29f839190ac92e29eca7a2c841ff08081fe0146427026a42305181ad907c14e06b641b02780a6270623f88f8e99905ce9a05c8aea88f6413345a40f2f78d5d902c36e0ff64072a88aa61d8640323180518ffcac60f363fb2959b4d8fdca5622a63f31408c8a31f8cf98fbc5a675363eb024809a2706387025a385725c79a72563e7051820d8f8cce233f602f378a02d8f7cc3a8f6cf363af60530f7a0518f5c9fa28688a507dc85607d89498f4c53a77063cf2f48d018f2c7961f963c78b48809870c36687063c328a8ade3a69f323a28c463eb838226988d62c84fd73918fd586dc5fa2efa1b63bd63bf02081ad0c3c8b224b43070c383058eeccce71560bf82f8b2e27d89fa81d60bf2a98aa21efa0be8edc7be38263b32bca0dd8ebc36285063278c983a987ec84287e5c7716b85b21689c758e9e3a6142853614c9be58e9e3a66ec853e76f63ab142853a14c9e698e9c5121439bb98e8c50a14d9c018e7c09e8e6cbee11963970289f4587ec0ea87e63933038c0a288638f2b589a98e2ca2a28d8a2e4de63872f98576119638307e83c18dfd7861e894d18dec806269637734a925d8dcd2b638592a98dbc01e140635b050859a139635715a8e358d2c4fa2e7633b34a93a57e4df923bc42df0b795e98c5cc5a8188dc62858d4e22a95f78c788990b7c2de4c44d6f1ea8782184a0e91b5ce8a0e242df5728d6e0f983f64f995ca0b7946e0b9836228d828e2b9923a1b5a1423a68e9e3a28e820e0832605c80ea8ce46d71e995ad0b7c2de1b595f50b7e3568d295f10b4c2de00882d1519c97a05c8ff94c3c6fe5194d6f4f995ca8d693124c395ee8da95c68c595ee0a38ae6361a0625738d6e48e83de51ba3720d882e61e5839e8db8e9d35bc0ea3f8897e35b63730a38ae651b83620b987de1db83863a3a36f5388e8203c83258dac6f6538636729b8c5a22663631eaa34d8d7c7ae1f7635b4c4a35a81195f58d6e35257ca3571bf95c58d4e34a572634f1e087dd8d2e03257d617f85f87dd8d1c6221848d698d0c01e048633f299a0c1238ca2e238602b0e7a02a26a633b575a186573633705680518ccc7aa1f7632f32285018cac76e1f7632788589318c8ca9e2ca4d6f3ec8d6e3ed631f0239f458c6d5ee57da31738595f18c4c1e20e6630f35fa0618c2cad62c8630733889458c0df323eb8fe18bfca1e0f362fb3018bd22e762f71e681ce0e962f38278e058bbc9fa27d87aa81562eb02584658b9cbde8b8cc722e762df378875d891c1d2891892d8b6c1d209062d70748399578c7ba8278e094c3d30e4c28a42578530f28d8a2a4c362d33d48ebd8b3cbe220c62cb201829a40262c729a9ec98adce063828cca1e5a2b624c62c30d89eb58afc3620e762bb2168a218adcf823a983a18acce867cc8f72892e24a0e662af2df8d5d8aacbea20a62a73448d5d8a8c2fe049629f05181a98a6c3020d5629721189458a4c3620e1628f35e8d218a2c09a20b6287287834d8a0cac6244627f2fa8835249c842249627b07d805189dc8362f8891189cc0d2125626f092894989ace962c8626735f8e05898c622348625f2fc9f45896ca1e0d562570be8355893e24e26a6253269a24f3118fb22c8624b2778929891ca8a0e662432988b3988fce8a0e05f172bc9f1588ec802239603f2018ae280f89a588dc09a20c61fb0b981d20c98e8287e60bf28783c5221c842074888687e603780d89a9221cf3a221488b2228886267a0bd88cce323bf622f))) (q (q (ReplayFast.packedGroup 6 0x561828660155872c48b1a2ff847a02b80ba5fb815a08652172c48b162c69f2a60185a65fb815a56150eb2e88a0a066850618b858e05390ea3ad8eae3cb8ef24859826621c62e1de58432c48b1a56158272c48b1a68f97be0a199761699872561c0be08650eb10f90ea2ef9a35547c252643521714185e943ac40e110843a10f9fda01d8bb22ef92152e8c50628290ea18b8ba2547856a56185ea18b85aa16d98266218bbe319843e3af8e3a32758272c48b1a084a4fa09197a9561c56a18b8ba21418b122c6982616d9586084821e17e5587018843a3af8e3a5619885609c62e1418ba217a551f18b8a0a54790e9607cc6e13b551f1418ba254785e95fdcbb22fea3de10f551f2c48b1a16785aa16d996a61980d205182192e8c40e1418ef63bb9f4e7dc844210e843e001806201d8ba22d08bb22f18bbe485856a547859e13b551f67098ae67a88fe26ea395485d51e69d50eb282850618b9826485843a3ab8ef243a52172f198422ec982a2f2981e01880765e292165fd50eb2c48b1a43a582718b8b122c6843e3ab8ef243ac5ea17e85b608790e95f7c0ba1749455561cbbe7f541df2c58b1a07787d1560c246084557f0318051547d7de6349a92696921726ea4ad282c19a60092165478a09554ceca11e553b7eb8475547c78a64785062c48b1a1608cea6568c6e167953a0849856050951e934553b1678c6e1418b122c6821e064a4d2179800a0508ef66158eca08680d264594573008479282c19a65292166479802141862e2c48b1a54e831e282955208498561669455554ca1227b81a60faa0e20d5834e09182c261599428a2859a64e886e53b4a0b652991e2828b0e2c689ee6388406094824a5e8994222a9856166887a53b545736c94561c6553b6528b122828b0e2c689ee63883fe069825265088aa5e8887a5569552257954d515c5ea3898ef9485c19a600814e1418b122c6945613a995a485991616a8c0254e9856084821a08780ae7ea553b02e9fae11e521713a995a2c4a4fa61585b648594f1515c56a515828633d551f08b99410a1cb122c58285515c5062c48b1a0a59856084824a6384297645994a169829693242873228285485c92265044eb2c48b163228c06339419b066855a13a8b122828b162c38b1a27b9216567958251684fa53e8cce078983a5fb8ce60848c06093982a5e288aa609887a5565217066855a15784fa2c48aaa2c58a96485958e6098912257957d485c41e38590f667295a143ac2125fb503f0d88ade0e0419b06690ea40f980e13a85062c48b162c38b1a48583fe087824e16297ee050859a93485e62d38c6e3bd983a3b29f367ca9805485c4ea066903e43a92160fa98262c4858a5148cc2515896e25e9569515cb122c395822589571514ccc264252172c48b0e2c68402101811a609954254e896654c50eb40f819a13a8452113841e2ac8aaa2c38a122c68a9627b878e15c86821a7869a100840660c827a824811a042824e20d81666098912607805223490e940fc4ea2c38a122c689ee40f878e1a6920540fc19a2ac8aae071978a28489ee40f97f5481c352100503f0d483224c041cb3eb8e95066c56e13a819a07299ae40f9206077cab22ab81dd40fd03e5148b1228289ee0bc87a238583a63a89f323df8fae6a2951e485958655a8252092987e25c94565545a8b0699225547d51e484990a2b688b22c889d224a551f28289ee094824a61f8966257954e55d945731688a940fcb122c5958e48a81a6092903e55f54532c48b1a51591e6069824a40f9451481cb12481951e069824a546903f257987d072c19a072903d672ca0e27b99976658dd166bcb0e56659973728c4a82258f32c595a53a5ca2a8c241cb2c3959a15b8ab22ab81ca1e58761077c6121d941cb2c48ab22ab8a9627b8766184868e1a4a092562952a565896e0bc8a2a8c28e960e9419b06684ea0778252072903b40e903f2c6945d40ecb1207495890a5cb122c6944607494f1077c19a050859a15d85062c48b16077821e93485e63188b4e31a8c6e3bd9a8a3b29f3666582873078ce5077c19a050859a15d8506072822a5f78c6a7ee84ed072c59a48041c71a38765066c4ea2c48b0e2c698f206697b2071986608a81ca10181a667281db550953a2579535072c3ea48941c72c48a0e2848b1a27b824a051820a034996a0d4868e66b86de1b19529066d8f20c7844e18b8b122c682520cda50e06681c69429865071cb122c681de07191e60769215071cb122c681c60729455077c5060778126031996a169a5121418b162c3922a48785e63bd8f1a3858719077d8ae2c48b1a27b9b4e94491e640f9216471903a48681e207782860a5a232179651308b99c9943c25273f9866672822e642650b02f8209642cb122c3921e485895e48458f32c48b0e2c683fe06999ca566958a257957913ac5065fe855a15d856e63c990a13a990e94287ee53a44eb31a859e17a8eee7dc84e9942c59a164984e63aa5073079fa5940c06e) (ReplayFast.packedGroup 6 0x1c88117eeca2a2b5a2516a4c2fa6a455ab29495a97eac3e682f5f371a9a39d7bfc30292f5c83254894e215a4016d3c3f27c75a930f5a0a9364cd92362a09e81f8e0d6a2cace24fc15e24f5a7f0f482fa0d5a06a8365a7722ca4c169ac98e1fe8a7635f8a21696ca522bba08d68fc78e1fb5a370cb8a2168be43e18d9cd5684e4969275a038f59efd67ac74e2b359c32b999c1461dc821669e5d45dd186257897245d5187461896645c59e31ff87fa8c159db1fd87fa8d959d329689c1672ca7626387fa361830228859c30a6836280a59af729865272759a729da121457d15a201915d667df0a1d7592f07b88c6252590b3328c2e33c55ab2bb89c148dc9ba20d500f28d900d48bd22e56a81ce48d522f07881d248b5903056a32d634c19a5fb94e2612920665297fb5fe99b614c991d5fec50e642520763485321509951387c09a2f88e1d20ec19a572883a612920664b850e150991e6529951481c19a572883a612853214298d265299b520ec19a572883a1178096027808a481990214f97f920eca0e27b8bee20e598f006801e0865127449912a2e7597f5cb8cce5c4596b07594c5563d58e569594b053a355650c42a109876564ecd222e759173258b9d12ec41212e590f18487d1642c50a64b58f300981b9634da3614e992d60cc09691945232f68096117451f147980e1489831147c51e15399d9629d802647852e654589f801a501621cc121225873342860d612d84a6058532600584b14d853e64b583b2f697e5601c33610052072c38a122c689ee48157e7022845d5efd7be3ae57d723693dd5efce4603d57b3144a4dd5ead7be130992d5e8d7a25f584c265257a3131990d5e4c06a7f8545313484be5e8544346b8e16467503b3048495341c4a612f991520ecdca642426730480c612541df31a84ed066c78a5ea81de066826640e85b2168859620e999e65a84d613a998d20ec5b263aa4fd099c19a5ea883a099979120ec1de2c68b161f4819a20e97aa60e94421fb85de28389ee61c8dca6278d060fa8daa1bd93b1510c7ee06685de1078ab22ab86a61a494521d984fa5ec99ca6278d060fa94421bd92c55ecd05e42c83ea51057ab60e841e2ac8aae5ea86921d984fa634912a67241df8cc81dd099c5b616682660a18c1e12384d203197b1099c26613497e55eaca0e27b8dca63454432c38b1a0de98865ea83fd50ed43e5108e1650e57ab12984d260182525ea545312998a5341cb162c384838dc92b1099c4d669f41df64e86be60e8452113841e066850618b883a61281de1d084f613e82861de8f2a3c282661209452341860663c9a11099c48e2e08c12014826618084d6680593b2838a121b886de1d081dd643c4da5e8590b2c58b0e641d7325c98e165ca58f32c48b165899732333971563acc1e12258d32c58b0e62ed65259298af385964d627cb162c398935b696d638596dd5f9c7765f9588f3cb8779621c4a663a5883034848561fc61a348587312999a5619c24e1fb579361984d66208c1212380c61349791619cb122c682127e98c12619824e1359905619c4d213597d5617d61e0749241615cc66328503b12984d2135903a65f584b2ac8aae820584364b849a65d583b5fb819960acc1251457ef12fa4ee12984d264587765e8578b031848d40ec48a1218c1203197d53c6c0c6121483b20e84a665d483b13484d65ef9a2e1ddc0c60a5cc12123419b066878a0a5883a1dd8b122c694fe56281e2517483b552878a1fb819a1e2829620e92260938f1a40e8f2e3be819a1e2829620e850617e4f1b066878a0a5883a14197be17e8ef65e28f1a18b8a0e27b8da2372871a1a9832262e578b2c398f2563d5a2385959940ec506621483b2c48b1a087903a084877761c87761a99586612477728389ee6248dca5e242975fb878a066816a1418b122c6857e0a58212056821a610821e1d085fa02b821e18b8ef63bc9f4e3908f26940992e5e8877601680f603e837a0c7989e91d86ae65089ba21c99390a5c78a066816a15f850618b982a563983a13a828620e829560ed95a20ee5020898839563c50660a958e53f8b123339589563cb122c58b1a518958e078950160ad8569408eae3bc85fa08e987d609c22617e552f60994621e6952d609c7a61e794495fbd51e552578b36a95a1561c37a4f555831b193c1547c78a1f75453123803a2e7521702d945543ac0c6282cc1e12345bf1b28475066c78a282819a18b8506018843a3ad8f2e2c48b1a16f821e08a82121de98712e8c0b611f45bf141819a18b8a0a018883a10e419b2e88a0a066862e2c48b1a43a858215f85be5148146485821a5ec80d216497a9514cb122c594527ca951e6198592617551f16685a665a5453678859a62345bf14185be5f9951e485988e69a822e51452172c48b1a56045bf2c48b1a33a921667497d616f958262045bf33a8b122c585be7ca998d485cbb27f9843d43acba2282850618b90ea15a983a5e28cea60a8bb210f8eaa3979216)) (q (ReplayFast.packedGroup 6 0x22a69f2f684619a6c99626282d99a5ce165a865371a9a535999c0b2016822203e5e4f842829a3e68e920df45b316885b2793663f999a63d8bfda8a8bf66930f8a24116fc4a616f668f9a39df61969e819a3c63218d9e0d9a2c7b61f8668731f8c761d86683251894e215820599fc02e123667b35a99d2357667701a837a05f6673131a4d999bc13a060666b02e85a611e666714e853214d9c1998fe666150a63d999dbce14f9e05409cc268ae4b2f0a2884d2a3c2720b24a83262899235a49e307e8b2e0f88a9e2a9894a28683c124dca820ea43a70e983a227789e22a28a8e24d902637f666325ba1c62748a7f3eb8a7d997cde2381665b008801a18a8b7e125660b1b38391948c55e93064630a687726de60fb83e836669f4c93324850190ac6d22df8d8e94862470a3884d42ac2e2286a4613dfc30236190a929fc3a60e889d629f4ea33dc9f3289149d33a8a42a3df89d224c5ef73528a5a7bd4b2f0f88b2d24fcac624f638f28aa38d911ca2a9826263363a261893ca2e8934f8f0918f8d83fe10283f488b2928889124c0721246317262a4458b2ca6e8c555e328ba2c9365cd96578603728da0353d6c95a3d64a7b28e897e0748a79995c692994cd1635a618327ca18158ec1d20739639072c96e87181c996bc1d296b892d993cde28994a7b2108a79992cc5237361c725ba1c5991c6ee5af5b0b25b81d228e8fe22108fae29e8f726c26643162a51615f663f1519bb9486d21a03a955598ec09e11966371c786e198ccbde35a5b6308c9b6198bc996264862998aca5a271566731688a157ed6661e995f9989c03a01187fa0818949988cc5237161c73dc9f3207483a60e889de8715657595932e1bc9349986cc5698664bf025a4bd987cf0217b661b3138b9d985d92e014661325995dd983ccc224463df10aa3dd982cad626860ef2c4a0ed208c82227060c72c488b692c8f8632e8cae831660707892a1980ce164ed6247074a246277893197fc8b68a54a7b3a89f323df8fae29e892997ecb1292ca0c72e79f0a8314a7f29f8b21384cd961ee8e11892c8b2074a24997dc0ea090642b3a89f323df8fae90a65f32148a2197bc79a0d8a19197ac76e7f96097825a07d896c9f689665e70a389a9978c15206e65df82489ce2959f7d364cd9238265db22d81f57d1cbe27d165d709da5d302782d948dc0a248d65cf27c89498d5c09e11542af0aba355972c42a10886e5971c5325fd65c312a92153eec42a10987553d8cf623ee65bf330858d96ecb1222d881e92c9f0a2b381f66af65b72f88bde82365b302482cd96bcf823a9839988ec8b288e56f733896f596ac82224265a72058909968c0be014659f0b982f24d6659b05c8806402659750d941e2019425964d2a64a388064a563570dca35589de276242658f2ba817a0e2658b58f81d24935f630609f6232865872ec8449960c0d2081657f8fa81ad7c8df223388a9e2a889462858e05249c95a249657b6af8acd957c80295762b307488b28ac838995ce5725a6617b366a17992fc55a92f65772f8882995ccd2a5dd48cb32488c97b8c9627b8656f7a388de704656b038a561959ca023816013294a011958ca62211889d7fbc7fa7fb56571c286fe595655f09f95a982cca528faa0b157dc84629895f68e7655b2f88bce2265f233389f222ca65573658e05643c7666438761954ce323b3654f2dd8b9a357654b025a3e18abcb668ab654700681b1950c14694fc0be08151bb4be80ee46e625f029a25d94ec70a1bf966194dc09e1186533027a4c194bc146081652b7df9a59367cd1a3676527121848a0368c2582cca52804a0b256a652312380da1b6651f107842615f651b27d89fa1b753574d5870e1bf9521945cbe611853574be86fa4d5651327d89fa1b6650f2da8b8a357650b02f811d86bc7ba86b64ff2da8b8a35664fb92e9cce93cc63674064ef3658e11937c9ee2b364cb2f78be2273430f33381d60c364c32f9846592fc14e06c627b07ba2798f8cbee11861f77cca029110cce2110602330ba021110c4428f88ac22308c5687d64a71ec9ecd927e33a4d164971ee87dd91dc7b21f8646f1ec87dd918c39a07089558e5cbe28e564032fb8d5d8f7c41e1aa63d7006801e081639f298a0418dec8b2074839a88589298dcd67e34a97218d9cdae79f419f1fe898e2884193064819e0146357185a309788de2214e850a79f630b0bd82798bdc9ea281834d8a1c9f68a150c76e0853a6db50ab10a84221b750a722a889e2f59f453e3c0be020812521fd0a642a8051041cf8e21f4103040800204150c343090c6014629343590da01462533658d8a18a4b2f2cb89f227e894a2b183c1893cae28de582b10898295fdc4c65fd623312ba4c984ccaea84c493f2a7893d80fca2e80f615328ba15182fc08691b4f0718f8f05828cad6893608319ba4f180ac2f28bd5fe72b7a29169acb1669a52372fa92357f8c2fa9185fdb053a4a57f5ca6684844432c5a0a1103c40e1104813) (ReplayFast.packedGroup 6 0x441a1669e293e657b95f25728a3e0fa923a9298ce256b95de25ba7759e2c39657b93e62b79312100a46e56b876e1e0879a2cb95b59ddcade0d8a26a84464ef3348c95365c7ba93b8cda3656773270a76f35482c99a0c03a013831a06749d72968dd10e6c39a3eb89d62c864cb35fa4ca93d4f5b2018f590fbc3ee8736327890a0ce2bb82dd80fc0f20a3a03d8accbd2356a00b2df8c5d75ccae68915d670d8a325758caea8ac4adb2b68b213f5c0b221d80fa3f58c41757c7261ca9ffd754e682084452f145852d749c09a8025ca336c8c416b8cbd688d5a03297a08d4bce28693d452f9db9d5e2ee92f2217853a7498c9a141852e75c9d627548456116809e0228bda7289ae26809d6619b84de0c892e514bc50614b8bee754845e02585297fac07a7fa5d53754869a01e9ca19dbc53a749a4671419f512e8c26a2e85d631509d55754c69a1a79ca275c9fea1a79d72267868239e9d514bcdd626b8853a7498c9a141a7729db85420259d569af9f521159d66757869a21d84da72883460c892f1758c53a749850660e9d662e985427558506022a39a75c983a7599f521159d5e18b86821a69d527288d0a01e8dae34c886e7585d9700b81a96e3c15206a587309a987114bc5062fba2ea9dca76d14ac52e6e59b8e14a9ba5760c99e01c8e7a2045baf3708d8635e86296eacb8a35a5b6b9438cc5476d1da05b8176508452f14b9d6a1499d8114bc55214b9d556a7cdaa36c9d954a6e77e9e3a466022929a1449ae208c91de4a4c17a4a551db4a4817a476529b9dfa78e9e285064a69bae4c5c69e917529b9dfa78e9e2a4660229a9e0299b9e141a7762f98b4a6da8d26267929a4c592a608f9ba14c5cd260229a9e2f98b4a6da9b8e02989ca2978cc631c9baa167866e0c893159e3e78e6e3850a6e2678f14d8512749678b9e2853e1449d559e2db961439b8d919c506919a7754a6dbae1a09b922f985062d29b6a6e7807a2678bc239e8d367fa8cc66eb9b9e6da899e31c8c7a9e295aa27289f22519ba225d895a25c92999e2d2a625d9ba19e1c5062f98cc59e0cb8a331677f14181b59decfd23b76777141a77206da76d8e6c69e8e66773151851275a676f6e985166e3676b7d489c99c8c2c28046297298a3228a562d30fca721203cbca203a2d210367539d4a24d9d9c98a2968a221b88dd23039fa59d8c0ea25a82419d7c306288675b210896a24c610f35fa10d9d5c28e26967533e28f7224965e735fa21d8b6cae69794e6b05ca24a39aa2d998acd5298a674f02081229d2c02e06b67472bc89090e0cae60a383819d0ca669cfc3e62ce4dff3338dfd7b8caea05c9ee19cecd7e889673729da0f99ccc3ee3d2672f073a72b1e983a18acc36205c89628ac67278928e859c8c78291d671f2f58dc19c6c2f681e617f0d8a17d9c5ca6e22a65372fba5351b4c42a10886d19b2c36e37887ca1d85f6b3008c6e170a6c911edf6a11e671325c8e959c3cd8629da13e3728bd29944d1f98b9eb23478acd1f6c7aa1f642230888325052c14a06b670b18d9e8500dc036010820d9c1e706522415f057820d9c1d4d234a94c99c0c2fe7e263774aca3764a963738dc97299bfcce2899605b1f0a0599becd867c15e078ea9e061459dbd9bdca360b98b2e9bcc66267066ef7cea11d9bac63e19a9dd98c9c84225a81d28c9611f2b9a11d866c3d285360570f68f49667cd861b647e31eaa0560c0a19a36186128bb878283087e23748d4e9028c126674f7b7ec8f4202182d93a9cd861ea83021b68a76830a13e2f4a3450f2cb663048d6a37341571ef83d60be9fe205583c92c2c2da0d449372c28f7a3e089e63a98935877e1de2e766e7162869a1616057361a0559b8c0de12364cb7f38dda89963ef2998d7e370591732e8b9d5f7cbce371500717a8ef63b297dd3f6d0063f64a5793289ce82488fe295a2354ddcc127e9528b26389922ad8aba64551bb46e921b48680f2039928946ed1ba4dd48372f588357a0df723ea4f4b29a8b3934cc99e7fa8f4a34c464f193865674f5d0731a84f119eccc224346772248a7119cc6728fb9c5519cc5b616a9c49194c02e0078125192c55e60e46471269d49190c64619c865219d86427414647192864678386567764647191867a77d464b72e9cbe1929cd5194c67273c8652744467319f86721939e81980e6024ec66df00b801e04766db77e849a78d66d72f1867e01d84459b4cbb21114ba31b18ba19b3c49e1114ed33b48eea9b2c47a00284ed909e42673f889d7fbcaca0f34a732f58c5d044ca727fb8052044889d9b1cada25ea18d9b0c0be8f962a30fca0e5892cf727cc8362892434f0d3a2a20d166bf15b85210a7c26a0a741b3011802a06c66bb1a59eb19adcbd236e8d5d9acc03200f820d9abc3ea1fa66ab0faa6a5949caea5d657a3949848a30497a19a9c7861fb64c71f2836e8879ece28799020f34ba339782aa2e88b5218260772eb8876040a4c6202415781d89f60d5834e02f808605566a3)))) (q (q (q (ReplayFast.packedGroup 6 0x8b59b0a0d890a1424d0ce42490d203a828e6b05d8b1e5a2bd726c1e29ca50fb2bd99d116cc5b21fd8b8e2e09d8a339867a0559c9a44b85d643e5d8b1fd802a2e08b7200ea046125867a80d845e76a90f5726c04600e821a4648b8e2e58b822dc90da44981e2333a03672645b34648b8e2e0803a985a04e125a73a339916a1eb914e2e58b722e38b82764a31e44b85b27625d93449879e3339d91985c3de45a66131e087e58c4c2e60d8a3113a8c7ae8d3439b2b7836225b81d22748ea20e665af0fd9f1d951c3f68ec42c72b782c5421d056421802a00e812245e80ea6ac643f1fd87fe2bd890972ac28e72a6417798853277263e707590bd838c3d20bea0e141ce32641c467b06986798f0d5aa7cd9a597fbc7f600a87fe0118af27b2a186294a2762418cc206a47cf1f39afa0c49fed8d4d08a8c9c0ea45f631f259a31b676918189ac7be9e25a2f68b863e90f622b3eb8ad9770cc5a04955eb57a9dc21449bbd883ca0e37261c79a386629ba61bf89aa2bd839c02a013804600ea29182ed19e2b790b148cc1d248c60b70fda1cd414d15a0fd905180dd19225999da45f60231fd802a0138a5a2bda7728234adb2578ad97bfca667b25e1f1fd802a01395aa9db9a5970ecd860675c2f811a2269a0492b35489291eec3f200a804e7bf87ba0b6492b297892968be43e18e9a2d067cb0e299819d6fac3628f0a2c16d6cd862c6831206758af0d8a4168af55f328ea0b557ac5361429be9579cc7e93955df1e38155576cdaa36c9e1e14d9c39375ccbe37555d7027869a11555af2fba65551bc7de1fb824e4f9c3ba94f5313051a5468f9530f3db88e54c2c28e4024fc762b9651104c4123008fc548eccc233e4e6b6bd84aa7684df336386221b6492b0b089c9221c2c298a47db2588e691eec7821f6415757287ba4c381551eec1561ee88860c79309221c7ba0559c2e4c447bb80d888637c81564f995ca1ee95de2bc9f1e24a923a27887ea1fb87961db946e75c95e924ac21e06d892937cd5d6055492b25da139221e0de055488303a8a460b98db222147bb2108df229187ba05595f280d95e625a80ea2208f567cc8f7288a95ca6d6a3b256b81d624c892a33388b25765b5b6d68155579e03605595ca4f9923a0fd9f1e57995ea2568aea22c88420a3a75285488e2332a02180dd3120558db657255f3055a1a657c5b5b0f9946d57cd5f26d6880657a5b5b0559b5a70bc3f25725b5b055a0e6575caf257555f357a88060b795e7055a3b257555cf2b98a4a86fa755571dab2570e1e670b53e30f8a1cd37cd3e257c4a930d89015276caea0d88b0622c89628dea2d696b89da3a68df22a455bf0d8a72683c55bb299a0ce316a0622bb8dc628595c54f8d5ca05593e20fca1cd4f8c15686982de87353db292a0b91eec7ba572530f4c3a326573530f36d81551eec7ba929530b86982dd4b2caf28a8523305c9b591eec1561ee8db70fc8f491eec1567ea93e237ba35236d899a0b787ea1fb87961ee876e4f692c936dc15636da1a64c24db70558dee8d48db686995e536dc1568c99faa3388dee8d48db236d86fe48ca1ae2a8930d48cd2ca56e95be48c82e603a896a22153e30559faa37ba3520fd9f1e1fa87ee1e587ba1db8b3a29a92ca4f695e64c286fe57053db4c49d724f886fe4f6530f055a1a60b7a0dd4b2d46a4c392c97e7cae60b155ef0ee8211571c89a9c58bea8c755b72858d7a88350277e79025041ca2e201895a2108105440c362403439f0d89fe67ce839d40fc36205ca2c23a68e8a40f865e84c4f4335ea1290d6c35a1da48c7231894d055c15657b4ad7345a6b929fc3025e28355055c1565728ad68c6a6163d04a7b0748a7a8718a7d3d0ca7644195ce538a7a248e83ea44087ee9848f424c59da9441cd823128dd13d0c3ea122978a3d0510353895ce0faa6121fa87ee440910625995de80d86a256d86ea1ea95c5984c7ee440910629da12a371a0c28408a1635ea2868968c522e78b4a099a20a9849dab12f84a676a67a353885de56b668b60e82a5985d10244181568c6a36b8188c5a3608d7a80e8dc5859cd8235ea03b340a2e633f60370faa07a0d18a1a0bd82fe045a6152b5c15657b93128c6a7a22b595b548bc7ae9e24ad72b5a36a5714ad75728d868199f0657395ea2b5a03a859946e48ba035859c0f2538603b3619f060b795ca1ed83129a2a03a85960370b9a036349a2ee8304e7f39f83259e8d3121c094e19e7c7aa1fa61675728d861ed9ed2859679b1e087ed9e5c7b61f7678b0f787e9891c1467aa4a3f0fa87ed055d5ee28f8156572522f0a393e5055c99a05582de48ba0ae51b522f891923a811922e571624726681560b793122b5a78a1fb87961ef876e51ba2464f9415781195c64409106055946e48b923a9e4c7b29ab522f087a4a63328ce256b922e577879a998678b1faa6ae0b761670b787e928fe046572910244195c628f946e055a36a4c44a3f28f95ca1ec87e928fd5ea571a78a2979102) (ReplayFast.packedGroup 6 0x460c75267a517f08d80f945ecd8e7fc517709d82cd45cc36e8b7515f96281ce981515b20aa2aa9c751572b9a6f5454c06681d440f01f840d451c15a4f941072b88105414ca4a4144ddf377a4ed203c07e203514328da75544ec53699c41d3074a661050c5160505137195987144cc246950512f28da2d9448cbc27fa511f343a6b5446cade94950df1ff90dd24fcab624f511715d9831232c1622324c930588c91444caf67bd510b678819d43fc5da57250ef7e98b7a93950e7067a0fd238cae223850e3069a5bd437e62606750d32bda5a5433caee82c50c31a6809e0b250bf7cea13142ecd82304a4f5275c9d635a50af2b7a1bd428cde6898509b98f90971638155424c32203f440f2f2a3c6103507b0268e1e23fa3f68b341df2ef9ead050c59a05081dd41cc53a1519b89208caf6208506312984d61349b11415c4a612f84d676b504731f9b512c0cb6a6ea49e76db9cce15181551eedb8618f9b7516cdd2218d9d450b8c2e2753859e75042e316a859275b420b29d83d6895419f45a819e08294421eca0462e085b20e59192011803a0b89146086849644881e21e69c7211b90ed0b8c19e08294429298cca1eca0460b890b216c83964648b8e2e580462e08b7200e839a4539126417821a078879a0fa9c4d0b8c20a06787ba0b890891eee04651042e31bf914d082cb962dc819e368820a8698d59082c20a1fd9a5a46687f669690b2464819e16c82e21ee8b022618a3245f88424538d720bc8f9e2798f8a3a7a10a8b0913e8b491ad0b8d17e41182e246250471fd9a5a233802a01382ce1fd919a201904642283f672a505325aa1f9413db7a14c9b6d40dca6a0fe45b340d85b24675047422905e42c919a462917e8d4896221088065735037436904640d89fa2ce504b287a225411d0da40da0aa45a50370f9916916cc5b24364adb82386a627049d31a386922734643038824116cd16a0678e1646b87ae0db804600ea0ae88983de287820e0f342e32bca18a7fb420b29887f600a87fa00ea24222783f60fc811d067c5b283991a62748a662c39192082864245b8d7e979a65e0679c2e1e58cca67682e20fb909e4559d66412464308289d2469919280c90b60d886427bf99da463905246088428dea0b641846430b882f270e9151082c9d2469905645a820a2bb8b962dca33e35b8d69082d1a6415916a2b690ce424802a00e89d20fc81222bb804e0b380462bc81ae16c820a464905237b8a662c38b8e2e0a6824118ce61258cfe36e864286c904241390360749b61413e32603c904d410d072410464300a8b960138b7218a84621909daa438504700a804e0b38b8e2e58b721e18782331846635a862a3409a2e30b907a426913644c913a80f90e12b6c9d2415802a0118af242481ae00e85b208291a637b91924288cce2b6904648c9095428d1924289c5607481e241150a32e38b82339509327491a6421e0b645a50770fda241414ca661fd802a1fe803a87383f60fc9052047889d414d076414896a45c5077258895a4135057469a1d62744adb7bf911d0e8c3620e845b32b691a616c87f600a804600e9efe67681ae9d0904a4569156427817241583da4209e1e04880ea4579aad415d04a45681721fd9f1e4579b9d16cc5b245887ae21f85b242b87ae6a48ada415802a01190fe06a816e41da20628785b241591a6464a06245e896a42150772b6804600e820d2b6d1a64f889d346785b327485b229ed22e45a45b3839919246985b227499da45d916a80c99da4248a3a4288ada3eb8fb27cc8f723a29a760788a7a44b909641da2c29ab87aa4444a7b0b9909629ea2be44287968d350a346383a6447509346083a64464a7b0a2a5ea85f492728e89263dca229274d1a6464905e2748a7a3329192437a0e529ec96e2e38b962e08b72436a64e46b83a644949d345a9a9242287ae274914e8d386ee44f49d3011803a428487f1e187dd0e9c1e233387a627483a516cd1a616c905e46491a616c8b1e21f909242e90be430a0ba434896e2e0803a676918229e9b0a1e582e20bc9152361848e1b850d3430919267690d2437c39a42c50d325b8dfa29e917d430d09283950bf80c840542ec03a16c8046424820a464802a0138b82434984e672849671290e628790be43790c211b90b9437d19242f90d200e85b2011820a2e084967128b8e4379116339a3ba454511780c9141437c96e80a89d2332a65e43750bf42f91124f6912e80c91154f6c96e1e88a7a6769119439d19242490d200e85b2011820a2e08b8e69a8ce64399c55437c96e33385ce4378a7a8c650e746b8cce44a50d3074a3e5424da9245a487f42291a643385b200e9092011887e428c20e83d487f464a022424914e290896e2c7a0ba2c88fb63a08fae2c0802a013804600e82ea434887e4288986210a73a3e78d7642d50d3434828e46650d30ba86f64f690e5433d9da469509316c8b1e464a0ba80899da290896e2c88fae7cc802a01382ce2c783fe00e812242482e6)) (q (ReplayFast.packedGroup 6 0x15f887638799bd01dd8ee12f8472015996626280a209980c61a1808209498aa01d840e141853a06d99d62338e1e66f8bca1118eba3d38476202440f1a198aa01d84be11c898a10e8ebe3cd87121c599ce92b94e266f857a10399d623499c51c5c4be72847130159966031808209484772178125099c0a212f84725eb847609999ce128858721e99c5128c06211c84be10e8eba391805665997f60a099de941986111dc062262850614e99d638799be6718bca21c84463ae8f4e391880a0a088ce618824a06d42675eb806212f84720159966108898e265843a3ae8e46099828261880d2051805202498aa0c887110a0c0b208a80f9099d7ae262885e0a098aa024883609942835eb806211c84be10e8eba39183222cf826711d99bd028c4be01599660288c126028536108842e264898e5388dd616140a3602806e11c84be14d843a3ad8e26673871a67384be099898a26589fe28089ea0c782825eb832262a86a20b399e637380a236b99be22988765574283602805665984222af8ab6263898a26580c60a0871666f808e014816609384a24a9471760284be14d880e180c86e67142831a198aa2ec806e11c84be14d843a3af8f363ae9f5e3aa82aa0998056659828e0a09fd2618824e1c5808e66f899e679868a66a8b526778bfa30d86fe1804b532808a060e486da0eea3d51c5c06e11c84be14d843a3ae9f5e015996603184222638996014813605f84a308e99c5099c4a262a826612f847226295060a393bd099cb525eb84a262a807611c8056659899226284be2f1a4ae099950666f86be2f2899e11199e63ad8bd238987163594bc712884be62a807611c99ce9b48eb638999ce1c6cdb21c64b5312898aa11c8a0627a80e213283220d492e52cfc98a02688362178713671823e040460b1618155128c47226282d20c789960b680865eb84ca02899be2f2854a602806e1118eba391823211d810111cc62e199866a18d98aa67999aa11c99ce133854a60289967d29c5666f84a25eb454b024a699128da6a67584726738876153919111ccbd22a040572cf8056196863666c871e66a4057127898a0158eba39184722f28bbe2f18bb266f99d667999ce387a4ae60297ae01b80b608c80fa03d885e0c8923662a447312780563ae8e4630e99be01f84a260284721b199aa10a860a71397ae02d8549182c49e01598622cf84721b199aa1c799b23ab8ef214c85a617a4473128980a0158c3a66f807e3ae8e463aa82aa3978b3e12784725eb80b65eb99be152c54a5eb99be27f89ea671889e21c823e483454b08780fa11dc8726714473152847611c8b5200380ba182986266a842a713454b169986244c83ba63b44a30158eb6389849e15299e612886be36a8711128d8ee1288b3e0158eaa0aa90921db842e15289962649c2e66a862a1ae80862629c39152cb3e0158eaa0aa84a23ad90921529c2e66a8f2e715877e62a5c57262899602186960b65c2f1db8abe2ae85fe1d959bb0b3917f0cd98ed424d9b242498ed1c5cda21c550931a198aa1c799aa1b18fc13b1cd3623599c51a1c98a265808670e44a30158c3a66f807e3ae8e463ad9f82127898a5eb80b608c84a203d98aa0c78ec60b486a21a199e666a8d0a34b4ec705a842e66c854a15f94e130ecec6602806e12799c630e808e02897ae62a80b608d84a130ed9c66028ebe3cd8eba3918ab62628a9a42499ce2ff8c3a217a27620b5093262a4ae20d97ae21780b645f4ec73af8f363ae8e46127898a0268ec6673a4ae20d97ae217806202d80fe424831e70b98a93b1c98a0268bfe30e8c362178dae89f99e5015c056127898a71c4b3f127846a2628a0228186e27158b3e3b18eae66e9c732f28bbe66f99d6387980a14da50166ecb3e3b18eae2808a0611a86e271580579b3805601880765eb98aa3b5dc4a63b4b3f2808a0611a86e271599ba1b2849e2628ed60aa8eaa71ca19611f99ce2cfa6ce01f806266fa4ae5eb5c73127898a00080b69b3a6d25eb8bca673a4ae66f5c5718b863698b99a93b5d9ba1b2849e3b585a211d4ed771599b266e86ca1278b523b599aa182800e72a4ed72ff99ce66e8ed667786ca2808a0611a86e21278992265842a18a86861a298aa6798cea9b599d63ae8f4e71c9cab168847171cc98a02e80b661897ae92b9c4e66f980a2378d35715cabe2ae876e1d85c4f020898e26581469685c4b262899670ec3360b35c2f262899696c57c362f83225f057bf62d83225ee498327aa4dd128c4a201886660c897be9b3475b202875a2605bb323592116eac50e7065b9f6e7853615185127745b9f6e79bce1429bf96e7c51614e9bb16c4c536151994d6c2df7e94da08d6b0c66a9c25a772379a4d69acbde2a059eb2369a55678d2161c79a2d61cca2e835584f2858e0225158332a7894524ecb1227f893a2b353e70568205485d2168209cbe19a9d114f6d6f2201972148cc03200f8205485e08219686627355193237840d463cc6e17092167e584ed) (ReplayFast.packedGroup 6 0x104998513bc41e0289a65128c41e18080a260e85060228bc201584a213b4b3f167981d13bc07204f98d61678c6e13b8ede3b99f567d7880a060885e1c4c21e089812602f9845128c5861284603161983a05a8589161d83a200816a2ad898a2a6869a1a085721e389161dd858668198b265b88de26784a655b45872808a061dd86de05a8a9a2008ab6245858626798ce23798a212986c6546458705a8a9a2008ab6245898a5be898a2808a0623787761b7999212984731b1952110fc98a5be40572628056646843e11c858660ea6a292b856e15c869e1a6868266f980a67599e662a99aa2f09d81161c056646843e1c499e616199be180980a01c99ce2eb8ba22cf869a1a098aa66a899e39e8ec52e8c056646843e1c499e66738dae13589ea2808dce180980a16199be2ad8a9a2f999d624588de55d4b3f015991a11c846302284611c4c9922628a0227a8bee1a78dd2359460318080566468472022843e15ba39a679858666f99ce2628a0227a854a62a8dce267866e36b9691180c0566468472022843e15ba39a67999ce16199be2eb862e1a6868262a99aa36b807a342860234c4587015991a11c808a10f8bf2161856e1174587262805664684722fca25e022843e2ad8a9a24485721174477237915111cd7ae10f80566468a0627a8b3e62a83520c884766738ba21c4980a025856e11c85868e6933219b99e51c4c476015991a27a898a27f87125eb82322e884766738056646843e2cf98aa0c889ea281835213489fe66f88a645488762379332675866e69a99e52e8c47667397ae015991a10f8b3e62a832227a8a060d4898a27f8a021a799e63738dae4e8899e66f871322a9f7911dd7ae015991a10f8b3e62a832227a8a060d484d21078ab6264898e2628a9a2f68476602871230492fa2e78ba21a799e626799be8979f5232d89112e8d80a10f80566468ab62a68f5e7f2857266f891667588de4bd4b3f2628996027869a0b6471365980b60168232134843e0c880f638f87122cf99aa18e8ba12cfc9922658a02281a63618a4713134843e015991a18b86822e899a911dc056646a6be10fc056646847610f84a31a3868510fc71212899b22cf99d615095ca015991a107898e265954a12984d265997ae0319c4e064986210f92812d4c8ce8974b3f128805644599191c4d8aa015991a11d86861a499e61c48b3e66f899e128841e2628a0627a93a60d4a2f60f583ea71394ca4a9986207396452cfc05664684761a499e6128862e66c898a8978e1e23399d61508bb632a988e3fa471367984a2015991a107898a28089ea0c897ae63b9c4e09498621c499be92b99ce37399c636b822e4ac47136798056646841e12883225eb9c4e61898ee094898a267843e4a946872ae8abe1d944a3015991a12899b2602853e107899226386861628b3e2d484a61c44b53128898a2cfa4ae66f980a11d99b2015991a2808a062f198aa0de93ce26799e61a48b5266a4bc7015991a128808a3b54b531dd99661b795812cfc05664684a2022898a26599ba67384d660299b228089ea62a837a3748db24f44687015991a60e94e213599cd128d80a5eb823212899b214f8476015991a262899628089ea1c5858a11384d22cf86a667986866738dce36b98ee48883ea0b3468713486852cfd7ae13499b26028a0627a98aa0d4837a0c892b91a1c056646841e33a8686677996604885aa3964687264898e1a1471713494e1128d9b2602853e11d805664684a211395c9128c98a26584a20b38715203c4a61b195111c6c24e942471712899b26028056646841e2af8ab6263899662a837a4af83224f197ae63b84a665980c6014811e0938165128d9b260284a262a837a14f8056646841e264898e572858a4f184d612999ce1c4d9661a1cc1237544a345f97ae134954911dc056646898a265a5d266c89962648aba2af876618a86be1d887aa1b3996611d980a62a865e0de93f911dc4a6015991a107a386675854211da6a271399ce6188bfe169953911dc056646809626289965eb84760b598aa0c8865e4cb4477262899628189ea2c2447327f89ea22a44472ffa669103c08e7d1412316aa5c1028cc0611c407726788de574405710b8056659842201d99b214c84be0288c120488eae3bc8446179937661885b6677840e11cc9922638bce8b8444710f9376618443f08b99c5048c4be01d99b214c847210e843e0488bbe67540a301d99b214c842e028840f1608155028c12202898ed048c98a01f806e66f8e1e60240a3015996602897ae03184be11c807666c85326738bb210f8eba7d78422263898a26581220239f46387805267188ce602813608e8181048c0a25eb807666c8532673842e66f8122099c57e0554123015996603184be11c807666c85322ec843e3ad8e26020825271298aa099885e048831e1c6426712f847201d99b214c8bb210f8eba3d380566598422264898e971912267799e6307a2e5028d9ce12f807666c853210b898a53884a2))) (q (q (ReplayFast.packedGroup 6 0x289a2a31c89922638be62d58b9e2ea8dae2fd8c1e1358c3665c8f36164a61d040c13e01a823a144817e7d78efe05a815610a80a231c84e2264898e15f84522e78c1e040998a1298592179410313585f9004c00e004851204f84e205a899226398b204099ee0de99fa08ea6767d78efe0628c72055857e114841e2e780a230799fe65b859212b85ed062d9fa05a8ab62a69a0616289125f54103144806a138813e04099220718eba7d7898a27f89ea06299fa08e818223388da6819f4695d802602380a222a41c718b8699062c4e204f8512040992201a862e67d8bca1128eba7d781c60628181071c8d667e41032628a0227a869e685810267d81c62678dce67f84d636b9591040c06a262a25e7de88ce217818a0608e563f48e420a897b6134832204042a3217898a92b99fe13588f5062c23a67e400f004851204f862e2628572139818a1db86821a79a0e62c996e685859e31b8b3e01a8c021298ede4638fda3b28e765ed986a16f945667c800e63d87d609383ba0fe831e0a8899e67da4ae10594e1062c572004851204f818a683996e1678b3e7dc8eee12985e9062c57213987f206298d6666837a16484a64ee418b15c84e61fc8692144813e138898a1678b3e3b99f727d78eee1048b4662899a2662806a0de81c616181892d1c51215c84e61fc859e04f862e129a4d608e94de63147f31a4851204f84e2262997268e9a421298b464639a2a5ee81c692b9a21139c5720048512138816a18b87f213982651fcc51204f9a0e65b99222cf849a62744e7144813e18b84e665599121678b3e3008ede3b285be17fc71e64c44e714484e63aa8699139c51204f9f722cf999a16484e515cc01217f8572144813e18b87f22d58b5e1a29a962d6995d2d7c51204f9a3a64a8b5b2cfa0061a64b571a4868269047f300485fe15c84221388992263898a1fc8b561a09a2a3048bda071928a2e79a228978cb67d44b5734986ba1448b531e281551fcc572144813e18b8b461a087f265584d61a68eaa3af9f723cd9ada2d384f11fccbaa1fc4b472ea9a3a1fccb3e9de87f115cc51204f84e218b9a0e67b8b3e3b79f4e3f4869a648869e685857267f84a32fe8baa12845731a79a161088c122f681c64a299f615c9f511fccbfa12845ff144813e17f8c121fc98d6632859e2cf9f723bb84111fcc76e138862e2af8aba5378766184859e166988262245ff2af876e138862e2ae85fe1d98612537859e1668496034988917fc01262c861212240131388abe2ae85fe004876e1d947171628155183c992263a2e5161cb5266044171148cca10784e227f8a0230a841615c9289105c13e1448b3e7dc8eee167841268a42ab2aea565005c44e0554013144813e105862e00482aa3aa869a161806a09a871644d860e3f08b5e2d586be1b184f23b7801602ba1ba10f47171058f123c38ee274184f21398b5a1648e3202b8a0a65c9912664860715c8155161c62e144813e00482aa3aa869a264898e62d989a107869e1618f0e3b89d0613c84e66338c621648be66288c1e2e745876368d0a18b8f0618198a21af98e90aadf720aa84f2139a35a2d58592181860e1af826a61183926284013004851204f862e6359a3a09a8586655869a3aa9f720aa84f22d5860d161c51204f8992263841e1a79a9644d8f163c38f363b89d0613c84e66a18c622d08b4e1648be62e7999a3049a7a128c4d65f34013144813e138816a18b8ab62628a9a2cf8ede7d3801212898b61a6989a1a798da07198c2897a4ae16189111a6c06e12f8439128cf0a7d3851204f841618b806a09a91363f0860e1af86c62d18b5e112801602b903a10fd972668869e6444013144859e04f8b3e7dc8eee1048ede3c29f4e31b841618b80126329a2a6a0806a09a869e18399462d184be7ab441313585e9004cd0a44d860e63280121358bfa2ea8dae2d8407705a8a9a2008ab6245898a5f680765e541c7104880205a8bda0158ab62628a9a14481c624584a25f688de10f845e574809e267979510fd7da237816a2a688022ad8916162a6e61e3843e5e544a305a80561448bc22628a0627a82321c5a6e60d484d212898ce180c99e0c892f9128c51201c813e2378c6a7d8443f267843d071c412015851210780a2128858604f860207182321a6868e93598d51a6c41201584a214485861a141c72af8aba0719795180c41e2f6899226384d212997965e9809e3048dd611745871a685721c59795128c512349898a28189ea09f899e0d484a215c94e213482de5e644a327a8a0609f835218b898a1ac84a20de8ff64f392c226284d25f084a61bd97a61b39409128c9ea281835226297ba5ef84d24be4413015841e60e85061618602028841212888d6689899e015813e262837a1fca6763939f722cf9a651fcd3ce17793ed13bc31e1c644a301c813e34d8f3e3d49f723988b3e062837a68e44131808bc21fc84a223584ee60e8506104868e6314413015813e1dd8b3e3ba8c6e1048d0a67e4413) (ReplayFast.packedGroup 6 0x2458076028800a10497965f197da0de88de4f2441305a829e0a8807610481035618101104c53e05a8a9a0a78ab60a8891601d80a24f2837a63598ce10498c22ee80b1104c05a08c8fde3fb8e5e7d7812206098a204e8c127e99845002da325ee98b668e9a2215182320168bba23780b23f98fee7d58e427d78812060818e002828e03d429f2f68002015816a2ad8a9a31f855e7d4890a331418b159815501dc4a601d800201598a2062842e0a7850614f85467d4997210f9992660872e31f8be6124996d0a7c18a05a8ab62628a9a106841201d841a664818a10b98a201a80a2666816a18b8ab62a699822458bba23780b23f98fee7d58e767d78d3610f99a20de86927f4818e4f7996e6168232113829e5e984ee639441b062800201584171578155062c07612f991102ccc663b640770288002015818a01d841a12f8c1204f9b124dd898a655985202c8fee6538c6611a993692b841511ac1e62ee8ca104fc426264898e04f40b3089813a01a8426264898e7d78f4e02c99360798d36060995e6c48bde31f8b9d079c8d664f40b339985b6089813a262a4ae5e780b2079844b248993d106c07612f84d66514417134979d099c4be64a4077099978a1058002015826609a841a13497ba5f697ea15585467d480765f1441b1a784d25ee44170008056099818a02884d20de842699f84165f89fa64fc85b65e344172638996022957d0a8cab62628a9a104426b10989922638c7e2f98b9d099c4d2304826613597d1099c0020158b66022845e1578c120288cf5062c18a30484d6632418b5e284d25e5413f31fa11904dc4ae11140a3000805632284262808a06028818a141853e640826604f85021c8874200b813662d986e68a99ee282806a135841a09a99721b785a602e84461b1910e954413f0288abe2ae813e1a786921d74267264898e3018bda2e7413f2808a060008056028818a141853e04f846a1b889ea37282666909a1e1f78daa1b296b9099caba2808e0a27a8dca2a689ea2ca81c71e0990504fd90210b8a0228189ea071872e04f86da10f996e65e8dca36a86c261685ae58541c71ac99721848919062c0a200080560628556055413f2808a0604f418b02880020158c8a1098992263818a3078b9e2fba0ca63a418b02880020158c8a1098992263818a2e784522f682a2538418b0288002015842618b898e2658c060a8818a65c98a2099837a01a8f323cb9f5e3be9fd2616815a640844e01480be17e82325e9418b3018bf602881560a88002015842618b898e265855e11384f601480ae06280be071841663298ce5e58ba608c805a17e8ef63f48eca3908c3611f86fe03d441705a8ab62628a9a0de9a2a68c97ba5ef823211d9a22104c91289741c727a8a060d48a024ee92ba16897c21d086de4f086c662c83225ed418b105818a1df837a3ca8f324ee8eca7d785a211f81c61af8742104418b61b818a68a4417611818a63244134f093ba1b185a661a42a312984d666241c768798be5e49875028c0020158c8a109816a028850607186ba16380121838bf630790561aa8002015862e18487420a8869a64a989a64499320de86ca4f042a33aa8eb63978f2e09982a2687877e62f42a316885bd099d9721df98a1071c1c612984d212f991243a979d071c0a21e39549062c22688c410363388de63040a3000805632284262808a0664080a21cb86b6040813f24687221b64103004800e415853604098521699911040d9122808a061a299221b786c653940a3000805632284261aa86ba184891a004800e14d853e64a4013264898e8be400f41594e1000c01214484e205a80021a0800e182408f01b806a626400f00480021a2868210a800e144813e05a862e2ad8992263898a2808a9a27a8c720288dce040806a0629a5e64f9a6e07184c69618dae3ae8ebe7d78f4e3cd82a208c97ca1049a4e2f882660238b9e89d8bf62178c3d104cd36267817250c42a301a898a06088ce099a47e693426726289fe27a8265062c42a028851204f898a27f89ea08e818a651869a3ae9f5e06088ce2358266694418b13581c608e851204f818a0a88dae104913a17f441308e851204f898a3ae8ebe3ab9f5e3cd8ef20608c4230d85ee23388d62178bfe166a57661e9a4698299810a8c71e69241c72ec8baa657418b165a4d22d38b4217e8ef63f4a1ca5f3995d040d8c662698ca08e806e2ec84c68724003004842a003851204f816a2ad89922638a9a04098c608e818a31c80a263281c6233890a2f88b9e2fd8c1e628859212b85ee9338ef60009551071c01210a800e040818a02898c614484e205a898a27f89ea07188d663082677d1a57602388a9071d8c610a80a2632898a27f89ea055857e89798c222684d621b954d062c16a14484e21c5410314484e205a81021c5417f23599e9040c01210a800e14484e228089ea02881026899a5e0de817e1a48dce69b84d636b93d105fc16a0994103004800e05a8512138823a040837a099842a)) (q (ReplayFast.packedGroup 4 0x251993e242957255a8966553406b00080560029b120288536626850601d816a2ad8a9a01a993624299462628a0227a90466578dc2920406b31f99561098ab6264898e27f8a022f88b9e30a90ee255985216d90ee614844a53c400b028807600280b20408002015806a538855e33c406b27f8a02141853e0a89f5262d9a2a2f9826a688806a1178c2a02290ee5ee986e08c8fd5040c0b200280a2000805627f8a02040850610482a1040c076538845236880b200289922628d5a04098ca36b98d9040cda226289923569586040441b16d9fd27b185ed0a8c53e1519a31040da2a36b9a4102cc00a0288002015869e02c82a2106810269c441b15589fe28084132f9826a1178fa630a42a327a800a1a78a023738076568429f6339a8e2679a55040cdae6a340b31518002015855601d94e1002c07600080560a7800a155869e60e80b215194e102cc9ea281835205a82a226298ce5f69a561809a8d002c16a2a6829e2ad82a224580760029a3268888de55e400b002816a0a782a201d810260e8506022816a2a6829e2ad82a2245807602893ca0de98d663398c26258bba02c80723f98fee7d59f5e202885e1c49212060824e04e9845002c16a2a6829e2ad82a2) (ReplayFast.packedGroup 3 0x5e59146625410318b8076002808e01a80b210e8eae3bc8eb63cb80a20008056609877e68e986e3ff85fa687821e08c97ba45198fd03dc06a2d440b7312990502cc06a028800201580b605580b21598cf102cc06a00280a2655989a023807664a837a03d985202c93c6644a36262040f7089841902dc0b60288cf902dc00a028989a01a8076000805604f8c12644818a64a837a02cd95616a93b901ac00a0238076028800201585366c4989a655806a02d80b264d40b704f8c12644898a92b979e08c812202d8ece391832203d40b304f816a20081e62ad89fe2a689ea3138b2a))))) (ReplayFast.packedGroup 1 0xb54087a2511400303d862e01d800a023806a02c843a3ab8ef2028800201581026358ffe17e982662f821e08c9846))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28367464461),(2,8947696658045992),(3,15966047651884),(4,8636626584839842),(5,24336730668),(13,27691655311),(21,55399466),(45,17486080491712),(65,4088545417140809),(68,1857435438436982527108),(72,39489129993),(75,26883465353),(76,8670227179323015),(77,39487557135),(79,16317849118379),(80,40025478671),(82,14039614823044),(84,8811378329066123),(85,88108),(87,14183496228486),(95,8318037950503437),(98,31859234348),(100,3500891359399975558),(102,58550957),(103,105667),(108,14044990873741),(109,27425579149),(111,24060665864),(113,17488091904693),(114,3418735867608593),(116,3876957338484241),(118,7895482990895656),(119,10281332988987908),(125,27836097159),(127,3735817413582200452),(130,17137095488136),(132,27690344591),(133,5174290599591316502),(136,2584130318511991168525),(153,14525085546537),(158,12252775786643),(160,9293627406422532),(161,32136582823),(165,61165190),(167,4403831274281687125),(169,22181617672),(170,66968787),(171,47526547),(173,3843905110712587398),(177,5119507910001701913),(180,28501422229),(183,14591656800300),(184,16378096074799),(193,6836922120737924),(194,6838365632402564),(195,6021283025603812881),(197,14041896262276),(209,21515020424),(211,3898157968156336260),(214,2310084218940546442394),(223,19524392069132),(224,9998206727893516),(228,32125832847),(230,3876957330356753),(231,1749582213826227220),(232,19662099986958),(233,4475091802676767),(234,10066995192540174),(239,6730611074864262),(240,11016497343630),(241,13078217176214),(242,2301059709731463063719),(243,13078081645710),(251,33479275153),(259,16315023723145),(261,31854512684),(272,17551302427810),(273,20217629527567),(277,24204364420),(278,30648916133),(279,30646815364),(280,30648912521),(281,15692245060228),(284,7471605115277351),(286,1108699751950153960966),(288,17488091881488),(289,47795846),(290,60386471),(291,60378758),(293,30917873286),(296,48349109865),(302,20217631100425),(314,32139230891),(316,20492642702858),(320,31452124810),(327,8318859110013477),(328,31317904013),(330,8316453933619245),(331,22859012653),(338,28367202957),(364,6274247718627878),(385,31859231276),(386,16240656586796),(394,16654588274322),(400,9579574518357004),(401,6626090876424741),(402,16317833628297),(403,8596278272615957),(404,26881365641),(412,16377557621807),(413,17073763355273),(414,27566103185),(417,28369314986),(436,49901219),(437,10104245042033676),(454,11084274406020),(469,25550742698),(470,923799119578130554884),(477,61165193),(494,4401786243832358924),(499,34273574542),(502,2784860963086856),(504,2300661701498616759440),(514,11406618723912196),(515,25817540135),(519,30791802573),(520,14872049166469),(522,15696548434117),(523,14595962014340),(524,15695473642116),(525,16040144767620),(526,29980981429),(531,1659510221278818836),(534,15833181032070),(543,50691245),(544,2182562408059122193),(545,17139791915673),(546,1551520861901215186039304),(552,31191304328),(555,1792762621681473227908),(561,31998155915),(562,27702433451),(568,1948551218563944980),(570,4511953607518947994),(579,31729223820),(585,7572182309449),(586,17139789556377),(587,11759150178276366),(588,11759150178274318),(589,3091958432413905595406),(590,8811239142405263),(591,16453804856975),(593,31998186694),(594,27836124302),(595,31998186638),(596,31998184590),(597,16383071587470),(608,17209454072986),(616,11970670340647492),(617,11969020535539732),(618,11970670340647444),(623,32805067465),(624,15147331848340),(625,16796599294612),(626,16796599290004),(627,16797136160916),(628,7755225462302373),(629,4494257453208291508),(630,2290613471667301393),(632,30253334161),(633,4257461050132154388),(642,62738054),(655,25953383057),(661,8601302889474189),(668,17073763356869),(670,51199633),(671,8107273593110681),(672,32943220404),(675,12390349482628),(676,2092772301066223133),(693,32931145365),(694,7755433906367141),(704,32945055924),(706,1996073756165868687492),(712,24202299093072),(714,59095256),(715,1659510224232135193),(716,30256742041),(717,30256742033),(718,59093152),(722,15693453019797),(724,49637932),(777,8142874722520726),(780,5912985871642284561),(785,213845),(800,8425243860378778),(804,53303467),(833,29974153257),(839,2051558879628159169685),(840,17212950832818),(843,25579378755636),(856,33350330548),(859,29712805557),(868,8989225404431522),(869,8987709012274850),(871,8953906152959155),(877,59081369),(881,65399016),(885,8530935482505890),(887,17555203658922),(892,32664809110),(895,6885977045511994415),(897,34291182830),(898,34291182782),(899,34291178686),(900,34288009911),(903,31865277069),(904,117413),(906,39606308880),(907,187205),(909,31854777994),(910,208749),(912,203529),(916,201485),(922,3392558813812904484),(923,221969),(924,16317171194027),(927,10033596720490504),(928,215833),(930,213789),(932,221981),(933,47270111824),(936,50686623),(937,17139654553241),(940,33484826825),(944,20493313791503),(946,203559),(948,3746602165178009931815),(966,47795849),(967,204673),(968,17205419926675),(969,201533),(973,208745),(974,215881),(976,33484301977),(977,34290913496),(978,59064473),(980,208709),(982,850138490570293909512),(983,31320004773),(984,181065),(986,213837),(987,217933),(988,211791),(990,4493056915609301650),(991,33468270233),(993,16247378778820),(995,26881104521),(996,215893),(999,7444104811786046486),(1000,201581),(1002,20493045880875),(1006,49903779),(1009,34156364334),(1016,24202299085329),(1020,31737106603),(1022,1750498381620848652),(1024,203637),(1025,3908632313875983),(1026,1588262417285523468),(1027,4087236378506265),(1028,16312335427725),(1029,2092772301066222106),(1030,8989152118129817),(1031,211839),(1032,7191447648416401),(1033,2272956331818542517910),(1036,1968078748044876128906),(1037,7931421658528912),(1039,1173118358319320021521),(1040,7050295154593801),(1041,16868134967467),(1042,66928279),(1043,3392487346090027020),(1044,2784586084132881),(1045,31182112809),(1048,31182098473),(1052,11291505777197),(1053,30251778705),(1054,8354665730480776),(1057,33479296657),(1061,16243072505900),(1062,31724750988),(1064,64087735),(1065,3898583210733932676),(1066,5160506106352254490),(1067,1750498386051349014),(1070,33480855193),(1071,10103214249882641),(1072,13010166950546),(1073,4257178474545162252),(1075,7931148401453197),(1076,14664816235148),(1079,51199120),(1080,14112771098769),(1081,1178142607094646497160326),(1086,17139791923348),(1087,25814916625),(1088,4087236379032089),(1089,65392344),(1090,130755),(1092,33480354509),(1093,62212749),(1094,30118296093),(1095,33216123572),(1097,16661580728366),(1099,23380213643801),(1102,20080206301709),(1104,11969020128410137),(1109,2994939356789273),(1110,4494255456309579973),(1111,27686616591),(1116,17549017310367),(1117,14592593963652),(1118,4457805617201508002),(1120,7826077127376555),(1121,3537448471198988335),(1134,7472851217065993),(1142,8739762410117645),(1153,16247776430125),(1157,16792828323893),(1158,7472850127565321),(1163,50675345),(1164,21245010063),(1166,62495405),(1188,7187513558179853),(1190,14041632284717),(1202,30252827289),(1212,17142330241684),(1218,1588262417285526028),(1219,7659361836674353164),(1220,7262022546824845),(1221,32932976805),(1237,14592996602452),(1270,14595422984773),(1272,33479278225),(1273,11772274744966),(1279,11842739051140),(1294,34156429340),(1296,34150123129),(1300,29973614633),(1305,1750498175462418449),(1307,13288129500297),(1334,61983397),(1351,25953921709),(1355,8949358678269480),(1379,34156429352),(1386,30254925972),(1387,32939009701),(1388,14041897835146),(1389,4494291604902610082),(1390,33479301321),(1391,1443936741721647121),(1392,1959036855622700140556),(1393,1959036855615046555656),(1395,785430348292074779144),(1397,25412323989),(1398,8600951756747309),(1399,25953659436),(1400,1533938093599765516),(1401,31854777999),(1402,6696735056362541),(1403,14181890072719),(1404,11547633910583816),(1405,4187377981426866377),(1406,4582073155104303135),(1422,8739896604500495),(1429,13218614423673),(1433,33473005704),(1469,8988466268380236),(1506,60378761),(1512,3898511325588951081),(1514,7859056284825641),(1516,7633643773965),(1527,33484298981),(1529,30646815369),(1531,58542121),(1534,15349720893485),(1537,7894515137981065),(1546,16661581514919),(1548,32001859270),(1550,31317904009),(1552,7859056560601129),(1554,15349719308333),(1555,17556672713919),(1557,12814753958238252),(1559,7261194129260047),(1561,13288130027145),(1564,11970670339856969),(1567,17212950832821),(1568,47795855),(1569,61172903),(1572,17488091900982),(1577,4259255867573033508),(1579,1389292250501490705),(1582,34156429358),(1588,29979929252),(1594,62745767),(1596,14041901505162),(1600,32123213455),(1601,34156429504),(1602,61922921),(1603,2347246865331524287642),(1605,4367839246761165986),(1611,27835048587),(1614,1182864974000693092902050),(1616,33603798682),(1618,62215821),(1626,7258844643729935),(1631,4584397127699979823),(1635,27690344069),(1637,4494256693794400930),(1639,17136699139222),(1641,34290919577),(1643,3212344186721561108),(1648,1071499418283345197590),(1650,17140997254809),(1652,17140733544596),(1654,65376963),(1656,16793230977077),(1664,16797136160921),(1668,15965241806889),(1675,16791486146613),(1677,2272956331817456446089),(1679,25951558304),(1686,32808217284),(1690,32945579700),(1693,7437386178927117),(1695,3897947000169374865),(1698,2310156276534588028047),(1700,50675353),(1703,32810025081),(1711,13353362459780),(1712,8601228505279013),(1720,16039071025805),(1726,34291150495),(1728,6696735323741704),(1730,3970782161138698901),(1734,13218607067689),(1735,4263158245243418),(1737,18274608136),(1744,32123213453),(1746,15489718099083),(1747,30254924441),(1748,16868142848172),(1749,13078217174155),(1750,17140191948447),(1752,5005812305239049),(1754,4476207318684493996),(1763,2309849960698871880324),(1767,16240656586797),(1770,4258022345424524812),(1771,4494186187607598738),(1772,3680009421064249357),(1784,3212555566740691498),(1786,1173118641306393655828),(1811,14521590422153),(1813,16864638741129),(1821,16377552862767),(1824,4294723363639204996),(1829,2253930516869057101326),(1830,10071468406488602),(1842,12254117404725),(1855,27417975433),(1865,2309849960702234670221),(1876,8387783135665802),(1879,4277237836005866125),(1880,2784864855931409),(1884,2994940296313369),(1890,19679414073878),(1893,11839114382980),(1898,22323175465),(1904,8776939651533956),(1921,8316453934626861),(1927,17141404632728),(1928,8601227446249517),(1939,4263158245243404),(1952,26746518263851),(1962,14038809516682),(1964,16654588274325),(1965,19670830431770),(1966,8738942892454008),(1967,34267545238),(1968,25543124622),(1970,59093197),(1971,66968766),(1972,33484826837),(1973,31998186126),(1974,15489719176334),(1975,30253355662),(1976,11686650724760081),(1977,896327513968148231180),(1978,8599858836490885),(1979,174877),(1980,12004196973291532),(1982,181077),(1983,65389261),(1984,13833189533832),(1985,33484810933),(1986,17279518606498),(1987,2125489690048142591130),(1988,33733826186),(1989,33479301792),(1990,30256763552),(1991,59091616),(1992,66962127),(1993,17486887374030),(1994,17486887361703),(1995,17075374762163),(1996,211743),(1997,32928516757),(1998,147229),(1999,10527631930857516),(2000,10104245042033684),(2003,203557),(2006,166669),(2007,207629),(2009,16247378221195),(2010,5378642594998538279),(2011,12674634408284199),(2012,199467),(2013,17143954770068),(2014,28506688165),(2015,27432946341),(2017,40008174095),(2018,4439367835568378503),(2019,15971963998916),(2020,156459),(2022,34273585817),(2023,9998210889430041),(2024,17075373435059),(2025,60378767),(2026,34284602015),(2027,39606310952),(2028,17135753573012),(2029,8354875116201114),(2030,6677218756628),(2031,17143959761079),(2032,25414421133),(2033,32130567823),(2034,51734693),(2035,8989158574228642),(2037,34290919649),(2038,27425327757),(2039,34291176167),(2040,13288402138265),(2041,9999035523676692),(2043,30252828304),(2045,12389946041485),(2046,12393570708109),(2047,4511953607518925965),(2048,7188488948357770),(2050,17075106334920),(2051,17137095488148),(2052,32808217236),(2053,16040145817797),(2054,1163753641890538370178698),(2055,12004201134830612),(2056,17139791922840),(2057,17131724417160),(2058,19661164658193),(2059,66972865),(2060,66974401),(2062,8636832474039458),(2064,15971963998856),(2065,130743),(2066,65395913),(2067,48054431),(2068,25953386129),(2069,59063961),(2070,33468279455),(2071,65394889),(2072,65400009),(2073,65376951),(2074,11016496292491),(2075,15212553781407),(2076,13287462878874),(2078,17132664728724),(2079,8988677133927586),(2081,17143959761095),(2082,4494221511301360290),(2083,16797136956100),(2084,16797136956052),(2085,4602273061315110050),(2086,7190004537305741),(2087,8989294401258658),(2088,7984500744212),(2089,8777913827689634),(2093,33479295633),(2095,11083872014982),(2096,33484288183),(2097,3970464950958769306),(2099,59095241),(2100,8989020060222626),(2102,3500503712831706249),(2103,59095200),(2104,27019522705),(2106,29712021682),(2107,8811239547181722),(2108,9997656972077073),(2109,48053902),(2110,3897948306243662481),(2112,33484295896),(2113,65398935),(2114,23380884744733),(2115,4602449325162325154),(2116,19661164658202),(2117,11979542804607061),(2119,9998210895723034),(2120,34290919640),(2121,4494256488447059094),(2122,33484826777),(2123,5912387943879447048),(2124,9997661133616145),(2125,1894291770786889143430),(2126,5639131018574353),(2127,33481125529),(2128,19662099985433),(2129,30247042713),(2130,16248049867460),(2131,34267545241),(2132,1876493624525753364),(2133,8989155074337442),(2134,14868009003144),(2135,2273154701721233337481),(2136,33481140917),(2137,8777915305133218),(2138,8670227180917398),(2139,59091657),(2140,16247378778764),(2141,15695473642133),(2142,4169151857939541654),(2144,65392839),(2145,59087561),(2146,30256759441),(2147,24202299088921),(2148,19662106279450),(2150,34267280017),(2151,24202295917081),(2152,26488166565),(2153,115413),(2154,14041903602308),(2155,34291155639),(2157,3838125593075716),(2158,32125832838),(2160,23932512403),(2161,16792832002101),(2162,3521466244276228),(2163,65389216),(2164,19657938711054),(2165,65389276),(2166,27836100238),(2167,310071218169265385156247110810),(2168,17144229513944),(2169,14595962014345),(2170,11757088458445326),(2171,15145850968203),(2172,27836125838),(2173,28388538203665),(2175,17075374246100),(2176,12389946037892),(2177,25543126158),(2178,61710022),(2179,33484291800),(2180,11839786261130),(2181,171807),(2182,1206513730503195102030862),(2183,66972862),(2184,12389946035844),(2185,66972831),(2187,7047339143139972),(2189,15695473642125),(2190,5987717959399545356),(2191,10104240880494604),(2192,59085472),(2193,14038809517709),(2194,7442766773364734481),(2195,23376050819604),(2196,17556665624210),(2198,33193800328),(2199,28507736741),(2201,34291184366),(2202,34276195985),(2203,7297072974078605),(2204,5118802502559740948),(2205,3970640873626081412),(2206,3735817411837107844),(2208,16247378228876),(2209,33193800340),(2210,14595962014349),(2211,17213353486002),(2212,5569182390880286),(2213,32002907849),(2214,14868010840712),(2215,11839114910340),(2216,30256759449),(2217,17281938999476),(2218,16864779538629),(2219,33350340276),(2220,17075374762184),(2221,1206513730503194565161998),(2222,1163827537165161588665478),(2223,19662099986966),(2224,19670830431773),(2225,59087513),(2226,17139657446069),(2234,15692245060237),(2235,29175934645),(2236,4602343361617167522),(2239,605631542721451687497252506),(2240,19735533097489),(2241,34279888070),(2242,12252776573075),(2243,66974409),(2244,10068165572442649),(2245,2309849961116699009165),(2248,59093195),(2250,50691133),(2251,32123213450),(2252,50690231),(2253,3500820990655270020),(2254,7469548514339352),(2255,33484292791),(2256,7047339142091398),(2257,16866929110707),(2258,4367592538999445154),(2259,50691253),(2261,24204364437),(2263,50690207),(2264,50687669),(2265,4403828446706324010),(2266,33473004706),(2267,31452124805),(2268,17070934812789),(2269,8740317004098064),(2271,8953894178684471),(2272,7294181519731857),(2273,31856872077),(2274,15420046226005),(2275,23380216818196),(2276,8213862748890262),(2277,16315023723157),(2279,15973171958408),(2280,8596687921633829),(2281,12942121703469),(2282,16243074030117),(2283,19662099986969),(2284,59087520),(2285,17557085586079),(2287,14038137640073),(2288,15490522110117),(2290,25953386559),(2291,64346341),(2292,3428728344696871466),(2293,21244223109),(2294,185125),(2295,25280464532),(2296,32930613892),(2298,15147331820165),(2299,17556950864097),(2300,45176458),(2302,28642218644),(2303,13975596903566),(2304,17075377105061),(2305,29712021674),(2306,15414812553360),(2307,17075377134260),(2308,17075375794355),(2309,6626366296447530),(2310,15147331832453),(2311,14041762306692),(2312,16860746704530),(2313,3898301529181986445),(2314,32664809138),(2315,4602378615635663013),(2316,14592727393421),(2317,31856875685),(2318,6274107029609003),(2319,28642215564),(2320,12531143864878),(2321,23380216818244),(2322,8315766739854381),(2323,14592727389828),(2324,4403828036941666852),(2325,2309849960698873192589),(2326,24204364429),(2327,32930617509),(2328,1736665005568474495500),(2329,51726893),(2330,31854774921),(2331,66945724),(2332,27431622797),(2333,34276210848),(2334,28494080651),(2337,13764335571590),(2338,8175715634696237),(2339,8175716446294061),(2340,7189384180866701),(2341,34276210871),(2342,23128252557),(2343,7471476821518872),(2344,31856875173),(2345,66968769),(2346,31326309001),(2347,31328406153),(2348,60661450),(2349,26883205769),(2350,8315765919869461),(2351,14041767813261),(2352,16310720350852),(2353,34270697119),(2354,8989158027117721),(2358,10280714513697293),(2360,27836108423),(2361,31452124815),(2362,17140310936708),(2364,4257671051461544468),(2365,33484820633),(2366,8315765930383413),(2367,33350342356),(2369,62738063),(2370,10464725373572),(2371,33350342324),(2372,29175148210),(2373,31856872068),(2374,29173310630),(2375,25278367372),(2376,16310720088708),(2378,8600477313896613),(2379,10877042236038),(2380,16310720350869),(2381,64309909),(2382,24474874393),(2383,10877042234505),(2385,30252827281),(2386,32930613901),(2387,33350314147),(2389,34291178679),(2390,16317308572358),(2391,30254860821),(2392,15489718126728),(2394,15489718126601),(2395,3537446405188655676),(2396,7895892067936864),(2397,16315023724741),(2398,1182643179879890703420548),(2399,3970782161124006538),(2400,11497396838026),(2403,9997661137811994),(2404,7473132537416208),(2405,14595961948700),(2406,813190677333598021649),(2407,24467488279),(2410,7755226675746949),(2411,30254924433),(2412,14588969297037),(2413,16317309628629),(2414,1040888994796137601376900),(2418,16930540701334),(2419,29179614350),(2421,14592735267477),(2422,27836883591),(2423,8600133716494996),(2424,2309849960703174187652),(2425,66974398),(2427,19661164658205),(2428,4439684908055109270),(2429,4902736164227914764),(2430,2162384094298133578906),(2431,31998188233),(2432,17488072983064),(2435,15145852557964),(2436,25953921696),(2438,8530729728574626),(2440,65399013),(2442,17139791915668),(2443,28367743155),(2444,16868814727348),(2446,15692245060245),(2447,16243072505901),(2448,6627054722816132),(2449,25817541145),(2450,17144231348952),(2451,66974446),(2452,16866929109171),(2454,12531150966405),(2455,66972910),(2457,9293627406424585),(2459,4830535838628321796),(2462,4422057950488651924),(2465,16318107056282),(2466,16034766823432),(2468,30251761297),(2469,17478938051124),(2470,28367202948),(2471,31320001156),(2472,31320001161),(2473,50682528),(2474,25949450897),(2475,25953907345),(2476,27687461007),(2480,14175577119369),(2481,24202295128593),(2482,34274890911),(2486,3537448199273871401),(2487,20438914697),(2488,60395175),(2491,10103764011989530),(2492,813190148746605509142),(2494,33476144821),(2495,34291184335),(2496,4439367835569164935),(2497,8740317007768094),(2499,8775501788309145),(2500,24202297252425),(2501,17142341012616),(2502,17132664727699),(2504,16797807241881),(2506,10071464107324430),(2507,10071464107324433),(2508,59060881),(2509,4492423457056567953),(2510,66974367),(2511,30255710879),(2513,15489449953420),(2514,14038137638532),(2515,7191376240384649),(2516,3876132708717076),(2518,11759150042456590),(2519,595841864647958121852769412),(2520,4902700979855825932),(2521,2301059004803573427343),(2522,8599858830199444),(2525,1750498385116020253),(2527,27418237485),(2528,16730702321836),(2529,16317976496685),(2530,25953910417),(2531,11704364767277),(2532,34276192913),(2533,25953398431),(2534,50686624),(2535,50687648)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30872,get4 s30872 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30872 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b94a4350d93a607497562be977629087ae1b1922e4a9817225ea6c63ef8e6e45496d21bba34e5a5515345ca0f681981c297d9741290d77607497564548a4253296d246586ee5a551974b9a34e1e5898d290ca4245c94ca0b9919246590ad454d1525dd52e75d58972466e2ca5d05197465919a25c895e5d084425d952cb378a1ad074c1d24b992ca5dd52e74bea3b24b952fb4b9a1860fd83e64a99efe4be97664e994ca5d088825de52fb7b289f28618af222d92f77b6a3d689da29e3308b614b9c1d25dd52c3070a1d12d8cd022418b6224452bb2c68f7e672a7352c2cb0a00c848d4a2ccc219ea4ae340442f10b92a548dc3fe1fb5223330a05d074c1d250d52138c0a72d45fccae6454b0b29d91062c251339c386d9074c1d25c84b0b123978a0068b09255c95606741d344c917e074920f811917145fcea6074da9245f91729298cca33894ca46485260fa92a60749765464d6d21e6964545fe0325df9a922b796d2465919a532a2c27cc8fae45f878228f92a63f8a36a5d0517f5a596d21ba959544cd4365c8913245fa04e0f792a68cc87860b785da591518f2d9a346371517f44c93a6454c7aa8d3915145cd77e3859779454e0461ea977e2b794ca5a596461e9a32a2cb5147065a13544dc78693151335b493a61bd9595448e0a6288510f931a6c943be0a681850eb05b837d412d04a7af46c737886c5220c96a22046c70db8b1a1f2a2261b19ecd42fca668554adb2b690bd232c8ca4604adb7df8ad942fe41a6c2a3e2977493b2dda54e1a7434b29a83da0be8349057c0d627f8ace24e815d424c08a990447f025a69d113c47e11392bd41ccdc6641503b07d88b63cc4fff31ba4313c3caa61d94f0b3c2853214d9c213c2de0e14f9bd5146e4163c3851a3c24f0f3c39dfd3fdcff63f6853a6b04ff718d863e9144bd72f59b6d3f6dbb61519ded3f5cb6e8024f4f3d3a4493f4d65e1bf933d3f0e43a6f84fa7788863e9124f4f18e8ba13cfc63618f8d31195dc3e1959c05111c5a638a84453ccc01a00b81b92eac2521fb40bb2ea8da602e4f2f719859a76f4f2b79b85b671e4eaf1ff8ead059ca9e2a981653c8db1679b8f170489e293c4daaa70781226f74f0f143a4153c2c50a7984f0774b850a7554eff1fe87fe251819d3bec1563bade068ea850e1509dd1396ce5a0554ee71858f213b8c7fa1ff819e3b7ced62514edb27ca0853b5d9023248949389ce260554ecf0b9912e3e287de7cc9d893b1cae261c4ebf33e8c063404ebb766850e7684eb714c850a78a4eaf1fe894a0674eab590870a4c8404b009804a0b3a3dd39ec04263c4e7725c90ad399ce66708851279c4e6714f850e7004e639a88d01397ce5e66d853e6034e5f144850e6054e5b3968e5e1449ba9397ce5a79a853e6fe4e5b15085461459be531bc03e00881b92e8cba21428c6d395c5a678a4e4f19b9d3d391e78e055433f0cfa69a68d4e3f024809668b4e3311595d6246452f14b8e3214b9d6938cc50a74e4e2741c9d3a14d9ba5364dc021519e7d359c5121459b81355cd8684186e134dc0824ff4d336f585127754c6f2e88516733454f1538c6e6004cf314ea4ba93c4cb714e86367014c6f14e8636682454f1538546654454f18d854e6824c678e48c5d310c4be1349aa130fc03e00881a930ec01e9134c2b05395b1300c63e6484bfb0cd8bf702182c92f5c51272d4b4b2f68b492f1cbc6784850a79d4bc7145a3d110ecbc610e9cf52f1c63618e9cc12ebc08a1154ba720189727ee4ba373a853a72d4b6302688352d7c16e7934b5b08f822a6d84b5770a853a6ef4b4f2d9a1fd2d1c7860554527149878691d452705587b237885062d19d8e2d3841e2f9852631f8d920118501149cb4e1ec8b4676385067568b566e6852675ea02e929878290b4b571eca6128e14b4f1ec9d322d3850a7564b4f1ec9d322d19d8e65285366e64b471ec852e141853a151854274c9b9a75e814e1e085022daa2e92cfd3261bd9619263c2e629090ad0dac022047420f02f8212083836a7f8a6dd248d45e53f87a6569400b54b800a539491b0fa81160d148f72bd8a5a82348ab42fa2c1204cde236447f30d483460be84051dfd0261b747171408c920dd8acd1c4c3626c746cb05495b11b1ca028bf46bf2808c82829469f696a176804469b7bba24d1a0c7ca45c460f2ee80722024603056820d17fc22e08f9ab5179dae608c9ba116fd2ee54486fe55145af109874264e45a32bda0ed161ca5a28843bf2bda171033c0ce0ef457f145822a15cc59a05085577e485ed13bcd5682444e71bc92d9124c01a888447f0a6828a4da447b007a20111de40294a446b30986e5113c292504417f05fa0c1112c9fa05fa10510fcbd62f4a08d10ec666777442f0e68ce25d9441b87683cd104c02204942a30ff87e909acade3f841e70fd87ed02ec0ba2ff85a611e417f2f48dd1040e1a60b440f7027a69d02cc57e028e3a6055408f1609e06055407729da0c101ac17e69d9a61) (ReplayFast.packedGroup 6 0x61ec15a96040c3030811e0cc87ed4f7dbde4f79e4161dc00260458737929e362679cd961adaaa08e82a5618d8626aa82266ae4e5b1628e59618c22a08c9b5d275cdc68998d7e37689d5617c12604b8a769c044db13684aa78f585b3628e05614cd1a1ac58476909a2226798b5609db166cf9b0616485ea3bd8eee3b29f727da581f04885aa7eb581713584d26cd580b6c59b3a0509ab93cacf2a167859a7234e6b39a84c21269b0516dc5aa16d9c6d5fdc23e08a9c855fadda214e9e415f8cc065e24ed33cd8ed15f5cbe288d571b5bf971a20196e95f4d7d261781ce07892795f4d1f252881d651c529305b92915f3caea5c157cb47c817252757c722e85015f0c53674b57bf26d9fb52ebcbae115809e0d154ef91794ee11557bb5fb92b95edcb6e9e057af8ce93b15c2dd625c257a709da4315e7d66e201966949dc16e05e927540cc19640c82f60bf91455e6df4287457931e9915524ac2be24a578f4a093ee5bc577f75897115ded77a48280f249c577b03a80e654c57770a381d1575df0a57557671c086ee54957431e1a0515bec28e4fb56d31e1a3315b0cd2a5e1569776185c275556935e28255597cdb2705564706d8af68c5564322d8ce558ecae62ba975558dc28e4e9561745f8905584c27e0388349580e23a56a55d78d28761433ca522bba3ea06b847a43355bf25895bd574cefe72055bb0659f6556dc24a8a7417f361817d565c96289252e737892e530ac56230a460f237860d411cde661f444b2878449159c56641151432b9914144ecbb244e42bf29782bd24fcaaa24f55933368cd2338819e2e75587361a7650f2cb7e0f2546f056946d560cd8256d5007169900555fcbde6da55772bb8a521638582053a57d11ad52e366846955ce1a28f0556f58e947b51e81d65304fd33338fd155ae046641447333584fa11c42b32c48d9a97c411322fa3fa20582b2044554f22c954d557dd561649d49255c7fa1ff8955555cd7e5548d3e81fa64d54bdf0a0d68b9d24adabe546488729d8d520b0888624a83468a1952d554ca5a352a649553c95a87a55234468b2d51dcd52548482331694750afc2be2085523841952154ee6b27b0415f0db8b1a0575523354952154be4aa373415f361815d548c8860b0892a809a4aa37149430358942180551b26291122bd95077c2a1dd540cf7e672903153dd6325b2846e55e54ef8689ee9539dd5674b850a05553a72b993a5538ccc205553bb4ee86ad2c2e70e2c254df2e784fa4834b0b29d91060c08d862c286dd51dc11a9c5543350c86dd33dccc2438867a33d8c5a7de545732b890d1b6c7221cb86d9511c6de2a092b950cd2ba2a6a1d5504e0a6665540b3608d7a375482b8aaa62220a53ef05c86994f7c8de78d53d319e81554f3cc5a7e3469b1a6837d4f2defe56e477f3168a6e7e3415f83d815e28843670be8b1a29d83d269f877e0d9a3814f0d2ba1b743570bf810a0d553bf0c982360e0488b30b88894eee1161aa52bb2888c269b8477f0be8a7636192ba7ec8f7a838899609d877d4e9e01e893421735d8b068b082f208553a31b7a0264ddd0ba5e25133361830244c535728ba5994cfc3da853533b210895a8545333140801e117532302f86014bee2261f28a1e88152e71f2836e1da521b020865206b520f160847e16251bb00c82f68ae519b160a54a1624efb1608ef9464db9e18251734ce93322499335277c8b2078a2b6277a2193eacc6a7cf8fa9454c1d25c84fd3075a759325c49a77f41d3074943511cc8c2325442f0fa8f49074c1d211c9a9253241d33f484720749756454842e80c96d245c92a6464969640f977d464e0320d897562ba977e5919212466517345496d20d883ea1fb87ea1db87861e581568649f3a963442f11c8fd24549172929919233285260fa842d454cea64834fd311c8db65dd491b90785810aec2ba2464a430fa9a3d11cd4364e98a4211c8eab1eb83e61fa44733aa8a4211ca24207492a65d591525d04eab11c87ee29084723aaa0b61e087861c88fd2358977a055a78e098983a6a74fd329084722ce89f28628a9e3f4894a3aaa0b607487821e1871e358831638f96953f4ceaa1ea879629084722ce8a2682d94ca0b9a3ae3a78e8246e83260a287ee1e08fd25de51bb07480e20978262663a6a60c54eab1fa847329081d20fd91ba11c8a6283388462a7894a8f5a50a429447329083f63aa87aa4a981d25d5921a4be8a66441812e122932211c89764b9955511cdb266c385de11c532353d86f658452fb4a99646177935656451bb29083f64a981d25d591ba565484b2128ce53aac87e3aa52e71bd96c146ec0e617794761f69635315ccbe3158d013aac1d25d58a420fd92a605c81b60b787de1e08eaa56e92e68f5a22e11591ba6ac8c42176897653b4eab074975629083f64a981722ba876e1e094ca0d8838a3a19f3287481ce3aa96014b9ca4207483f606d97564a9817256e91ba04b9a9a08b9ab1465c01a9d2515325d80ea84ea74e)) (q (ReplayFast.packedGroup 6 0x929447f03483ba94b40c39418255023c0c233e98d6023426709997b9023c08e3404287829a4f5023ccfa030a50602397e20958c9d023c0c233e995633e80c22ea808e0a18c8a63a829660a80da428899236392ba36f9905023cbaa0308cfa941808e148847e6218ca60699906316a6fa88d970658993da4614ca70308cfa307978a94197f64a04c9f61892812eacc526414b4384f993d250e13e42e8495213c01a76546773298b4232a460f28e8e7513ac17279341236228e2a6aa812270743bf053a3f104dce5658940cf1699fae04d40c334080ce34b80c233e954a3148c4a31698be0ef8a3e53f84ea022a6a204a87de00e80be3958c8a19d44eb2ea90990efc0ce34b80c233e954a3148c4a31698be04b865229d87ee0f590de53fa53e0efa6a25048c8a39543bf04b8a7662f909a023808232284ea049a0a662d41e7022a3e1033cd0234b80c2552a0320308d2e33e80ce78e81e66c19e4208f8942316922655287de1fb8a3e2f68c064c0884e0c88e5a7368c8a0278ce69a783be18398fd250de425fa8c9e76840cf0308d2e33e80ce5528a3e31681e61fb87de0f787962508ce2517959a5589302562896626349430308d2e33e80ce55287de1fb894228f8c4a31681e64c0884e3968c8a1ea8ce60ef890e53d484f1e583de0878522092850615681a617e911a3bb9f72602945e0c8884d250c0ce5528c52312808e322909a28f98be07987ee1f7824a1d08eae8298b9e1d49916348930253f81d235085a60a382d271040cf2508d0a55287de1fb98be250852211f855a0668c5a48994fe5fd85920519fc60ee95ee033805688283fe4379121250c08e322909a053954a3148c4a62f87ee1f784ea80c87ae33983fe437958229da12a48980125fd89428f598c534bc0c2552a46e5634d0b4fa9225327c06286d48331359e3d12bcdba36fa15e617418314181a904ec4ae12a9b35030cd0231880c21298c9e9a88bda0229e4208798be3428e5a6f78ebe33e9e3a32288da04e8c5a18381821f7946e3ab86771d4a0a682285ad183c90e1fd99864f741835b896fe20c89665bd413b6f79e4278e88da3af8e5a60e85062f6993219d8c5e51b9e362179c6e01c860e04e8181342c2527524c9f4269da20948645318c4a61349b050d0d68a0a29391060df5a06040c366884a61349b06022997665c9e4262f84d678f8bda60ea6a2141862e0308da2316812e049985e51d803a36ea0a692b9e4a3188bb63278fe64008d2e34e8d0a61c868e78b40c366884a61349b061359e3e24587de65c99762f6808a03087ee0d08cfa225888e2888e0266ac48217798b90d0c12e0d08c6564ccebe340867664c890e5c159a312984be768599b2fb8dc5662dbde12c9aa953dd93253d445b11684562daa36d661ca5a29b9f79660c44e4cb597b2a9a2810f3c2fa0f3596f78a84b26c5596778e84b67a6484b29ba7168108849655e04663a593f3748a6e04b58c7631a01921bc86e64f576b4a0995625f896a5da59575b9896e5ba45cf6c585ce6cf51233148a764484ec33b09c655a5d6966cf594721b9e9264fc87a6cb555b7a484b678d486f21b88726cd497b25d897a5564c376d79c6e7228c3671944df1339dda18e9cbd133c6361999cf1132c4ca78084de6bd44cb13284ce6cd59377079bde1709be564cd9327a79936706433b0ce92b930dcbfe2ec8c368f6a4d964ed15e51f56976c58ec26ae45cf1709b05161c98a16145c75a59d4916ec5ce1719e4616e9e6d173de5a7a285c278c45c717385c678a59372359e9520cd9065c18c52316883264ce56e23688d270358ff78e9b0678d98fe64c4adb2948ad964cc8725cd5923834a02d646db161649b05644c3420cc8a2162fc41e109808d4f7c41e50441e74f7941680c81e5627c02e00781294f7cd0264494164fc93d617581564f78e5a4839a3e094824a134989d4f7c1e63168cfa30194164f5991a32298be6358ce64f783bf7df83be7de53df243942612993dd646d9125058cfa42693d61f787aa63a8baa39a48cb2be88c9645cd3e7b441e70798cfa505991264583f6340a2426255917505a46e50e59134f5986b4fc85de47753eb6269869079c1e691b94153e1caf610f41e7505943a0798cfa426808e50e93d60538c8a3408ebe33993ea06ba1862bc8a723e153eb00680821238e69474d3ea4f185de47444c7131849a12b9e01131dda21319e3d353c522115845e3538dc563fde3a2349e3563dde621649e3963cc22e63bdc6e1269c6543fd0fe17894e9639d28243f9625635e33263a58cf8229045632c41e822a549631cb1a9d758bf1569b4162dcb9e264a7010c1c3060f34917245962562ce22608458ab70584ae6f758a375f84ae7524e573959c7a1649c6d395c59a395589f6ae859a6c5589b08f823270458973018bda31757f75fd9b3208b9ab9245d2820c2c5de552418f0c286dd029c0960298915061c186001818d623d4d238594d503ec05a03e588b70785aa6f7587f827a555) (ReplayFast.packedGroup 6 0x2359559111c08e02e82261578645089c08e02e850601c8cea131958e36884da30d822611185fa53f8ef61699f4e768913a78f42271318c3608984b9136c0720238cea13180ba15a82bb39594fd02ec08e0aea46a02e44476f78446705428712085da62e40bb023807205584da8e999023ab842633a84c60ae82aa31c958e0a18a3e4f580ba32ea0a6140a06262740bb1318156331957a2f7817a02e428701c808e33a84c65638156136a3a664084260ae8c72489885232e828638d48531318156331957a2f7817602e44db023807231c8cea0ae84c61368cba055958e21482526528f05214c082926828606a40cb0328899136ccc62f78dc656342bb023807231c84da2f98cea0aa91164fa841e04ea436117958e48987de0ae802a829825609883ba3b244db023807233a813a05584da8e985ba640825648944db01c808e33a813a05584da23f88a2214808e01c886f33a813a53f994a3954853640a48e146886e55844db023807231c8cc633a813a32a958d0aac08e01c8cea223990645a84da02f88520aa44db33a84d9223c08e0aa888e04dc55e04d488f02382aa2f9807231c96264cc8e5502ec4c602ea48916dc50a79744bb12e9b5d0aac072023812333a84c6552407301ca4a6048808e0aa8be616d80710aac08e04880720aa8cbe16dd16a31f8426834a65d0aac08e048807231f842638d814e05698e655280460aa8b161318e6a2f3a0d20968e06376a09e9868c0e644989d12ec22e70440bb02e8f09127c55e2f98c7e4cc402f00ba34102edbde02e9b5d01cc07233f44471119b5d0a1c0460a1a6dd01cc12201c808e192855e31f8efe65285ba0c68c62120431b2f38c7e1098c4a829a4a26338b9d058c23a0899c8501ccd3a2238a3e04884260238c7e3bf8bce12e8d3a058850615a8cc292a888e1278c4a2e7a0a6087812251b87ee1f799160c683de1e581d201c930238a93d5127c21e048958e3428073325a6da235807251b849e16d85f23bc8e5299b98ed223c4ba0238162330a4aa048856a1418d3a51b831a22392264f5817255e488f325a6da235823a4a5431b7079bde34290066d741630238d3a0488d366528e36056825a0fa8d3a34d808e048994a12e8e36056825a0f7816200f801e00b84263bf8e7205585ce6128c7e6278c5a2238896224a61a434958e07482ce0c68a2234384a661c431b8cc831934dc08e05584ba0488c7e34d8f1231686521404f13563848250e816e3424e730238bce39c812134ed90612e808e048954a3258d3a3c4856a330a4aa5c1a6da2358d093c4c08e6108c7e1098bce3bfa0a6312813e316994a3c481160428e3600f815a574825a21699113c4d89e38d4d3b31696f234e8cc25c1897625c92a934ec1561789281342dbde1269bb9173d92a14d981112ece6a173808e2f3812231f84263128efe8298b9e55284ba15a85ba4898a3e09883de3b293d64c0991607482d253f828e34244bb0488e6a0238c7e12e994a318e4e609544bb048808e12e922516ec5ba08e989a6cc45cf39a958d16ed89a6aa44bb31f994a140815a618412333f85ba023812212e85cd17dc4a66f744bb9a8983a1078c4a32c8efe375a08a5029045048c08e16e911634e821e17d850604885ba12e85ce0238d3a28f91163bf841e08785f650282620f78eca945809e3128dd61418c6264593024f581d20a39cda743981e6b34ecb1f787963189f064c093d60748e2b75c945d17dd1160558c6217d4d3b02385ba44593ea318922512ec5ba12e808a173841e023916a04d80be33f8c5a312983a9a8812a375940a350a129214c08a2f9841e117a4ea5028dd1136c13a55244bb3189549048c13a12e812104ec13a1369b05173c5ce929885112ec5fa6098ef63b28d3a7919e6e7a8859212e48531738852191986638a4e776de9c0e2679c2138acc625634d3b5ec8f1517dcd3a17d8ef63b28f121448f21380c48205b9439214c85220cd58e1298831214c08e16e864621485ce1078efe563848238a8cb24fa808a9a8a50a02f819a04987ee223a61a82f89926448d0e614485302385ba15d80968a78645173d90616e81362149626173824e0b845cf02385ba64196265528e0232c8cc217384da0239706107916a2f9a0d23818dda55291169869f7e66284a678e88d678d4e0316e808e55291162f98156117808a3804853107808e2f9916a204954a445928238a8cc232ca0d23818ac237694165c1817262aa61a70488525da4e2b178815534ed9361448d39048c1226f74e0365b85126624853251984e214a2f134ede2a16a9e6d342dcda16a9d0d191ce5662e45c75ba895a5c345bb16e864617180b116ec0b21918d0a0238cc253f8e5616e82e234bc3ba465a52d342c64653f8156176922532acbde5f74ca737e92ad191c0b239a8ca6094864674b4ca702c8e6a0208ca60518f8e9b0a5fe06b4ca73258e5663c924d171d4fe395824a1714c9f1779281325cc9678e449f791849e782447f092847d2ead956))) (q (q (ReplayFast.packedGroup 6 0x52b9d620d8971684c9ede3a181c25899f329ca46b74548daa403467f8699151193cd860c086dd0f8cfd28859c990b7e2c60f882de8ec83f64dc43e30b79eca299a3b20fd972a0b7a3b20fd83e21dba1a645485c750594ae36a910116dd72a5c5888252b42df7bf82dd131c16e2d142df2bc855e0b7a0de0f99eca27c9eda8698af283788b68618b628f58cc256da2750b7c2de4ec84c60b791c1131e1a615781d20b785c6131876e1e181562d79345131c78215742df86985c60b784c64a7a1865ce80ea157876e07484ba17d94c112ec3620b984b9131e1a60b785c615784c616d85f70f9a3b116dc1d21db91f644087828dd44c7171855e07482de0a3a1861dba3b20f987821318f9a3a49f9e0df836205b878651a44c70a3912e9c190525d142df17185b64a885c616d855e869a1868ec81d21db83e617d80ea131816e0b7878e1c2968d131c4c60b994c516de1a615785b68ec8647074876e0f987828dd870a440948916dc55e861876e8ec9eca29481d20a385f616d80ea25a88021918e8e0df816a05b890e33082dd191ca4e3ce8f9284b8dae44b45f71e085f31c29681171d43e15785bb1e0825916dc84203a896a573455f4dc82265ca44db0ba84c5132d1fa53294b652f94c628c817605844c728d828e39f837d130ca360a3832512eca367e7828e39f438794e8385118d67e111e6464dc43874d186f24d642bb200883e219889e5bb42ab5959eb9099c31e6c686f65ae41bf0a981be1ad425f1939d7619f9d29096d4021c292c5089c70e55241632b88f5904fc22e08e9a9904edb1a16f407f65f962100dc03601fa506034829633f40bb4f69705023d946058407f02380363c680ba55a8036023978a30880c60a58f1a01f8b4102ec036023978a3078f1a01f8e1202e98ba56385de12040bb5e28c220318296250993d023d7f6023807e02e813e04e80362ea928104ed8ba04e8481076cb66089413f02e8036023807e5fd895610892264938f2a31f849e5ea84ca3048bce0a5988660a813e45e80da4ae8dbe42840bb01f808e33a97f602e413b618994a3ca41232f9857633140df15d81b5033ccaa43b40bb605922501fc07e33f807e3ab8036108808e3048bce621987e01f813a023994a3ca98ba023807e04e994a3ca962600d98863618c5a0238c125e2829603680de01f813a6528f2a445821e53f87de5fb826602e86ce1618dbe0558e1e87186ae14680ce57f887204840bb141856a17c8eee7dc969613080b901fceae023813a44580361088c1e33a98ea5e2848e132807e563954a3658cbe32e8f3101fc08e33a8036307978a09798ea84f807e1f3a496100407f023813a00d8c1e5e28cea12380de41e9116132994a0879f2a53f807e141903904ec13a00d81da33f42272de8cc5076cc125a4413b00d8c1e5a44137171897225796e5048db161429af5033c5b677e40bb7828ec276f407f3cb918601f8bca8724073007803e35482cd018c9f2285a1e100dc08e01c8062338812202e80ce00d8cbe32e931100dc06201c8ce202e80ce0238cea048803604d84c6652910a20495ee55794fd033c0720238cea04d84c601880ba65281223388e5648094fa53c896e7219e9a14680ce78e4137018807202380ba048910a3368b1631c841e2f9809615d95928278cc626489026e340bb048806201c8ce204e813602c9322023807204d8cea13180ba076413702380720188ce2048841e4428be604d8c7283498b104dc08e2f9813a022812202e8136117413b023807233a85ba04e81db048922504dc55e395924d048c0720238cea0768122445994a09184c60ae4123089808e076807233a812209398a2552412302380720898122076808e2f9808a04d845d089c1da61981da018808e01c910a31c825a0fa822602c84260aa8e36627a02e27d8a16956a0d10aac0b2109910a31c8cbe64842270238072018910a31c841e2f99921076c06201c8ce20238cea04e8226445994a0aa824a0e194fe63d94e633081d90e1c2260aa824a051806201c808e652911633a813a3388cca1f987be08680d641e88a25398cc2566957a562892655842ab01c808e21b8227023807233a813a018910a31c825608980b2109990232f88121ec9549089c41e2f9a0d280b9549058de9a6cc88767a340bb05884b9018c08e02e8cc232f82aa01c8cea08984da0188a3e11181c24c0838668f87e654387965d0945e54893d50e1c3de4f5911a517a1d20d88e9a3a283860a2828e543a162074444704e84620939a3d018c4da023807202e80629478cc2089893e32f82aa33a8c72111846248985ba51b909202c4463131846204e44db023807233a8831018c22602380ba141807233a911615a84c6136821e09194fe64685f61649da20189e3d17dddbe79980632ec806287244db02380ba33082260aa87ee34b87dd111d51e1fb8dc657b83ba350a4b24378b9d089c08e02e822610780723ab8446502855e39585763308cea374998653f963265985f6) (ReplayFast.packedGroup 6 0xfc80e601f878e4f293865a1870255940e701fa1ce0e386b604183f60fc878e0ae8aea039876e470925e2cb88331e9924d1adc1060fd86b51edc36258d46b70ac80e647e42bb039807e04182de82d929506fd5e24d140e701fa1ce039838e1ad82ba01f81061db83f220c836222a87b6157a1323a38f9225d81720878a664fb95e23b1827e349a0c24ca812e4ba80ee06f483304183f20ac92de1edc106039838e1ad876e12ed6fa15740e701fa1ce1ad838e0ae82b2041807e299876e0fc87d61e380e64b5836222a934e830817e8698d6a345a429039c07e29981061ad838e0ae876e1ed836222aa1323a38f92157912e12e8d26039a0c254547b70ae82b252d478f1e081051adc07e87381061ad855e04183f20e382de4e482b20b7876e03a84ba52f46b70ae82de5cd438f01f81060e3a0b6477438f01f838e873469f86981d20b4829217c438f0ae81060b7942650789761a783f21ad9402869838e074a5960b4829274546b704182de509821e1e3a1a606d815605d86b51a7c1060fc92c5157e1a6074446b0d897990fbcf962a2930d0d7e1ce01f42b301f8a669cf810504cd6727589481041d73204c9416041876e0b7807e0aca73286982ba0d797210e3e01695d8d010d7d70619194ae1ed96f10acc2de1db97060d782b28698b0a15742b32668b0a1a7425b5c292a5057cf963e68f6e3a488e62a2838d04ce056041813201f93e250582de1db82ba5c1815e86996b259d86ee4da415f191978d04cc07e4f894161e48a660b78d861f0a1466d6831297281325c1825a0ac8aee05742b359d936a1c0953d096c7c20c48d869728a666d6a14683d93e22c3899a19182d245683ee0968a220ac9fc62ca92ba2a886e61888dd611c8cee3148b9d0fbc12e5e598c25de88064d741331f08312361a0f64f8836e2998b0e8338c5a2a68aa22bb8dc204ca16a85e86021da86228d1a6322da8ce633b4107505807e041846a81582de1db83ee5c1869f52b83624a088aa5af446b041941601f846a0b7876e86993ca4dc869e5ac86f654f469f0a38832216869e1bd944d216d4921ed96a520cd6aa527869f1e89d71157d4a64a9975615796b1171d54a1bd96bd11ac1060b7941601f93e286982ba11a91b64d881724d7936246d89764da880604b92ee03b9ab28a29b4511ae1a64f8846a5c844db1e295c911ac2de1db977a0a3970611a93ee48286f6498446b49c96a605c84d9041c07e2998d86372868a1a881060c0a15a4dd86dd041c07e505846a0b78d862998dca1a28d263748c2e9be8b0e2caa0662a68a9e171907e42092d24da93624d799960d88ec60418f8a4d99f3233590aa4f045c79be8a66361876e3728d265c885bb44094ad11ac07e3618a66372868a36183122998b0e50c416328b8161057d5521a78d3e1f0898a299836e2c3831211a8736057435f0fea1cd0aed3ca01f425b3618a2240980d61b990e62168b668d1407f01f82ba171842e4ec825a01f82ba10ba5ae16e82d20fd8b3a27ca18a2a7835e07482de41d85c60a3974617ca24e3e29f325db89e225292c253445bb1e0807d0d7c2de171975d0aec5c60d792b101fc5c601fa1a65c7407f09685c60d7927e0b797029cc936e1db899a28d807e5bba6920ae94aa8dc8a9259e407f0a385ba278971201fa75116ed3a60d894a90aeca3626185c6096972e2c182de5c0835e49f876e9a48a6252a836275c82e612e9f9e37d878a0388e863e781560ae85b91edc3624e94647266828e66045f32568806266a7527458cca805a57633b45c7191a732171825a191a5ae07483f641d82de1db88321e08d620b485f24d1a49e21493820a6816a20182628799d1917cc5c6191883241d878217c85c6096864696b81d21db87863aa81561ed83621c2948920cc2de4e487821f3c70a5a246470d7864686992a5191c35e171899a19187823d2925e1c291c1191c5c6096835e0fc864647045c7096835e4a0a73286991520b797ce5c1876e4dc85c65bc93da1f395ca1e2870a59f47cf0a3a24e3e58f6e05e87b62a2836223994ae25689e25c545c79a485c51edc80616ec28e4509eee89c425b50f835e47784ea9cc825913ac782505435f86984ea36d84ea0d7943e0b7876e1f381d258e93b25d7969e0a38a3605c837e4fb8e8e5d18f921bb912e26996da20085ba9c183e61eda06e7c645bb0a393ee5d19d6212ea56a5db435f13a8db60d785ba05c91521db87ce20c88534549e4e4d1483305c876e793870e54347cf1e084e916ec5ba13a46b7507a59603a8976571435f1f382de5d584ea1db835e0d89b1e1e096890d7c2de1f384ea1db939252f83e61ad835e81c86fe5b247cf0b7942513ad72a13a97311b3c1723a18f660dfa55e7b8469b5d5966e1c4949d13ae1a613a455f0d888a913ac2de1db84ea1b3855e29a821e0b7876e1e295ca06d941649d97065c896f24f6897681594ae0d888aa1a696be09f95c285644eb50597065c884ea59f46cf15782de1db94165c1a056)) (q (ReplayFast.packedGroup 6 0x958ebe13e81fa339489706d910e3a88b1e6418ea2224a05a17148933a89371223c1b6814487741385322679bc121bd6da1bd95a1219d2261bd9269216d6de1bd95a5214c8be5f1483b0258d4d208c99a5eb41131ff81111f3c1b6404465b2bb8ad9133c65a13347b714190fd11ccdea11c404b06d80491e4c1b655f478f00387ed1e2cd7a64546b306d86b11aec1b61ae46af06d86ad1aac1b61aa478306d87911c4c8fe5f546d706d9a69152c1b615246cf06d9fc11afc1b663446b706d883916bcc8a16b423708d9bb11a8cdba859469f06d990d044c2be044469b06d93b91a2c30254043673df836519fc99646e433f021833d17cc1b638c435b37a835916eca0e1af45b7360a1250f2cd820f244eb3ad8eb90b1e3a234c42272929f9e3a18e8e3a08f92261828e4508f9e219832506dc00e06d87825c941c7003990506dc1b607187825cc41c7071876e1e28782055941658994ae2b78362089928205b86d69cb42271e081b600399061e0941607194ae0d89626459916a08994760b197225af898628a9eb6085a7763a6883e31188225bc8842218971612ee4463498475071c1b600381c6089878a1e0916a459a73663942b338596d9089c2261e082b1089c22638587825ca42272d4876e81687824dc962650594ae0d882261e984b9132ccc2069997912edf3a850447784a8dc631495810b1c3020b1443f23e9d250eacc1e33f438733e8cfe312917d0d7c96657c8f6286342c701d8d861a8868a4e841b71e081b60b1910a45990190b7c42a10992e50b1c78281182b10aec98a29692b90acc5c64dc41eb22b805207a840a6d5425b1f5852d06dc1b65ca42270d89fe60b1a58e09f972298a970506dc78204c9f9a05dd6be1be954904cc6b64dc407f94e87b5003c00e36d8131003c35e01f81b6378813286b81767c8819e0b7800e089835e01f82ba06d8de204ca1ae7ea9f220b7876e07482d209690760ac87b64e393424e6937e0a685f10acd07652e948653092da1a794b1096c2ba06d82d204c81d2089835e01f8de286b9faa7c8876e09682b21ed91be75893990acd4860a682b10d7c1320d7807d0acc21235891f69c1947a711425b04c82ba07482de089807e05d9faa1db94be16d87864c1422701f81b604c8de286b8385003df1e2948aee85b893a1f588122d98b6e10f8476122878600341330ae807e06d9f221db82269cc83aa0ac84ba04ca1a609641330c781329cc9f22132888e97987965f484db0d8a11e7ce83a1132e73247c9472177944d0acc1b608983aa01fa7320ae9f220b7876e13284da096a16e13a9f2281197d216e927a49c92624908a46210954e0bc8d720ac45bb0d89d6284c96ae587a1f63a144eb85b9f2252891f252686ce3dc97d255344db8698699132c1b608983aa01fa7320c782ba0b7876e266869a04c829a8428f9a3a487125f2837d0ead33e01f422786991520ae84ca869822612e81b601f9f221db84da299a5e61e5a0468488d2616e92d204c93664d2931e0d882f2078a6ee0ea44db52a936e8dc9101132c07e06d8de26be82aa9ce807d089c67e36884ba0ae81b601f876e13284da0d882266c78131136c07e06d8da213294821c292d1132cde26be82a906dc17657784da05dc07e1e3a0321e384ca01f9f220ae876e1f3817606d84ea378a1ae86981d24ec87b775c96da1e686ee58141b736d817a378a1ae869a53a214417701f878e7ea94d20ae87ce01f878e13282de1dba02e1eca4a627d8a0205d8db6334817a3789faa1419f220678b0e41a92ce2049e4e0748aee96b957285b90ce96d87b505dc55e0c7817a7ea850626681760a38d629c182d241d81b66e147cf0b7975e132878e0b787ce36d93911edc7166e7478f13285061e441337c881324cba73249544eb9cc976e75892b1132c78213241772ba9f220a381761ed846a5cf81e258a41777ea9f220a3817686283f62a88b3a27d8e0633294c69d494b505dc99a0c78da205d44cb1e382ba132807e1db885a13a933e21b8875223d77e49f44eb41f84ea4db485b869915201f878e1329f220ae876e0a3885a21d8362440a2723498e867f59f325c4a312588487743284ea52a485b9ce9729096c25a529478f1e382ba132807e1db886e1e3885a01f486f7c897164dc9d629cc9281216d4ae4cf93711e3c07e1ade0461bf96bd16dc3627c891023499f9e3a19fd67cc974e8c4962d13ac07e7c8819e42f44cb1e084bb0b7970506fc1be5bc42bb0ae84ba13a807e0b7a0b69cc90765009f224b1870a508941a1a7942912ec2ba13a807e811a7320e3d4064fe86ee4af435f97987d687342bb4748b460d7807e0aea03250f435f477807e0ae87b281187ea13a83f2176a4410aec50613a87910acc79a24d41bf4a085b64dc41774b791fa52d94d203a84c9041c17647740e750f942e477941e22092c501fc35e0e380e60ac81060b7876e0fd807e1e392b60fc97620ae81720d884ba06f855d0aec3f24b8948e1c0946101fc106) (ReplayFast.packedGroup 6 0x5b7914a453824258687a64848a7607296c608896cd0c9c04a034947e089c5de517422381893ce8b2881a560418f177958d01fc04a0748a2a063836201f93460b98222867822687481ce58242270a38e9a3a78e8a3a093bd088cfb63a08fb23a28fae7cc83620a382e687482220e0418f034948a01fc04a06d8b1e034821e48d404b089807e01281d22c7a37606383620c9829a8e384823e2a0467cc926a844924d0c9c04a01f925d089c22680c807e01281d228a925e0a692b60c98ea617c92690c9d2b64708832455422701f818f03491f901fc1d201f818e0c9836213982260faa79e19c87b214987e61db9b1e5b6879a59346730d88a2a5b0824240582f21dba3ca6704227074807e0638326139836219ca0461ec82265b6870a4d646735e1870a98044e70a68a2a37b84e698083ea9e7824217cc7a20bc99c2198839d139cdee4558b1e1e998b90c9c18e034988e9e4807e034818e623a0461ef86ee139418f074807e0a6a032208832606396de0bc86ee4ed8a3e9ab876e1e5839d063c822074807e0c9a03201280d206393b6455852f1c089210c9c8220d881d201f829a0128a2a21283260fa8a3e29da6ae0d5876e1e191061e58722125901605585f20e784da349852e0bc81c23718cea19c96190c9c29a28aa59e0c9885a1e8a6f1216c76e4d686623b343279679fe60e78e8e3a287a23a08f923ec914a0c98e95212c1d20a687aa0638d860b487de1db87864058156349a10637186da3d7866a2e89cc233a8dfa734482301f80d220894962108a3e1e1947e05585d6517484303486ee4b7482301f804a034818e4b784c71c0945d089c1d28ca8a2a40586ee208407f01280d25228226811807e0fa8526598879a582407f80ca046034804a52281d291b876e01f9345089c22601296a1089c04a07482264d18a3e1e1960a05585d6543422737b82b6034948a2bf84c60b983621eaa0665a087de1db9d7237d8225012cb1e06d804a210a46e120484301281b628f81b691b81b69808b1e1f787aa09088271bd958d1efc0d252544bb06d8ee5012c1d280c804a12e92b51b1e08a11d44bb03491fa28a89862b78b1e1b1926a0bc82168b087a242b8e9a31190de1a687be12ea36a4a344bb259886212e92a11efc1b648d46c71ea86d241787e1012c1b680c8a3e8d387aa012885a4ed404b06da34e1ea86c60748a3e1e5804a28a898696790ae8af8e9a3a78c463a0832608587be8b285ba0a391426fa88625cd47bf9e681b68d387aa1b181d228a898628f804a1e5a59e42ba2be3a68c463a78e820c982162c780362b787be26a89a634988022188dc619e8c5a055962a17595611efc83e06d8a3e01281d209f828e0de908a8da938221a8966218939e91188b62528d26093824a1ae9f7a6ab432728a914e4d6a36a0a391425b188720c946c7034949606d8a3e4b786f6517469b10a841e1a6468b9c49efa3b145bb4e0860e4e4458b94d81e60d143cb19a9c9d063ca760fa83563df8f7a3619fb200f8022013827606383ca123430b4159549034c1ea0c281ea034858a8669281162c1ea4598589168c29a16e458b2c781ea64181ea245858a07a967e03481fa552858f1ba96bd162c1ea162830b0c2962507cc96e0758cce3a58fae3dc901e24b8a8607c458b03481ea4a08a7629ea0f90d9d47664143139d4990a4ce41132bd881626f811234f96150b7c42a10786ad0acc91a16341fb0be83d281a8b1a1a299ca0d941eb6a480d303481ea07e82de034937107ecb1e07e80d2102a04d034c1fa07a80d237887be16842430ac96dd034c0d21628312090468358a922258c44fb5b192225b243131bb870254a40d3162824207e868203484fa3f140d383d83121eb8b1a36186e266795860349fa60a5918d090c58a07e81ea49782b609084c759886f654342432b7a0f681981c25a080ea25f8fe23ef8e6e9e584c609046831c0922513ccc6a7cf84f1171cdfa6f445bb1dc90e9168e1ae8ed8e0e3628ce254e862a4b991361a0458b07e91c24c984fb1eb85da21f815513dc98a16842bb296878a44195190aac2ba1b841fb07a81fa37884f66bea73a0aa44f789a81f90b7e64659f41fb07a922e59f9372991922e0b7a0f681381c207e824e2c79906589971613d96f2316a05e33f8c7221244f725988428678fae3dc89323339731114c77200d42df48b93710ade6965a741f335d879e37f41eb3a881ea2c7840a4128b1e64193724a085c62b7a6fa81997225bc828e25f80ea3f8a0a23ed8d263ce8e822228dc507ac89616284fa2c78ea216e915244281b61f286829b2a2264be904a13d82de1858a1e07c824a093881207a82b6114882602a45bb2c785ba2668afa1b145bb44281b633081a619e8d023afa51e29c881a1f28811162c4fa3a88b1e64144fb9ce88922258ea213e97229be85c5132ca5a26284ca48e91122bd85ba320999513ed16645a81b6266828e13e97062e996f229b8c5a3158d0232c941113eccc233d81a64a2858a)))) (q (q (q (ReplayFast.packedGroup 6 0x16e41ab067803a087916a0098a3e3b8a6ae1ca872601384f6012c04a42c404f0098b8e2dca4723318821011c4960b8403b45a90de2e38026011850200a81aa20c88222e38026011850200a8b728d3846644a804e00a8b8200e811e1239b0200e8b82123802a013811e3bf99da33a9a1241048332e38026011850200a81aa0558b723ab83ba117a78d208c026055802a2dc8e5a6e781b6119404f20ca1ce45a80260558832208819e2c499ca00a8b96013804600e90b2467905e453818e034a03205b88868a491ae18a913e0bc87a26e4877218e839d210cde29bf483343783da0f59162034909d1fdc7f61ffa745208c02a01181aa06b80267bf916243780d242c456b15aa1a91f9e25e1ae44b712d9f6d174c4268d245cb1749d9a1729c59174c5d21709c5d1b4cd9a14bc6e21c786dd147c7425fe44c714798a5104c50e6dc899e6fb43438118b1e0d0841213182de12044c7009a04610481561768fc5104c7e61ea83420c0818e00984122978d8681991061b88a7e0faa32a009818e53b898a05584c63ec8e8a0d78ade034816e0e28362178945d131cade0d78fe25ee95610d7d7ba48943431f987aa1b4a0462b780d2063802605587de1db81b60ad8d868198a5a554878a374910630b835e42292de4e08b9e28e83423a28fb22c8897225993924e78cd60e143430d88ade0e2834205a8af645f88ba244435f8118ade034835e14b84c50d7e0661ea8ade063950e44f96822e780f20d7968e2c488c28828cd62869586253452f14b8b2d0adcb1e0ada602205c70256347e74f5802605585d64fc434305e83427f947bf6e585326e242df0faa79d090c98a2bd81a295e419b98f93fe3ba40271f9a34e1ea819a00987be1f981b628f93aa5b586f6566419b1f9802622387e606d8026090a34e28f8796205818e1ea8d527c1819a0b78dc63148c5a16e882220c945e1bd949520cc98e0b9860e259918a5609751208d6c61bd956116ed2de96785b9205c0261f981b628f92c68d387aa50386f64f542431f981b61ef802691b96d20908a42209a6011f9c7e65b48816598881b54386f64d148175b487e620593021bb9529205d6d21f987021ba93591f9e6aa00947bf009879f0fd878d1e1caf6680477b0d8a23e8eb46c734f90a1136c4da415467319ca3ad133c4ce197863272e469b47991c63b391b10bad0b606391a109ac2ea09a46832979fca906a3e2680467b2b9a10a0a69ef117cd1e206392ad149e5725e044e77c29abe014875e18995d50bac5f247a879e139426b49b91fe1e69251044c6ba09d86ad009d6d209aa6a64f5922654a811200383f20f987de4c0945e1e582ea1bf95a27bf802655e81d20a398ad044e6a609a93d654a922643d90f2566818e2b780d219e83fe51795a656394fe297836251d9106484950e558903e0449579009d3ca7bf800e009868214941eb0f581ea4bf426b5b4a6a609a83e60fc800e2c7986a14187de1e5a1a6074869a36886c6386902a1c086f63c994961de9d711b1d1c21778b3d1a6c69a1c3886d1a6d1c2177932509ae6a609a83fe1e1a35d09ad6d219ea6a60f5986a1e1802666a826a4aa85de592426b29d910612287861f7879606394761e286b23148c5a09a90da37594dd09ac18e1e28ade0d8869a09a96de58692125b146b33719062079905509ac3628649f323eb826a177912a58a8dd6817469b49a86ea49746832999106787878a375467b1e1a46d19cc2e63a78e82130465b29d858a3718dca9a8a25917cc7a213945836d2a3bd149c65a55d40270108026107842694781ae330858113ee1863308af22d88cfa3af8c8659044ef834a21d121c48a1218b7e00c8629139d23e1e991ed136cf1a5e844cb4e083e24e7447718aa1c50aacd860aa44130b08a5e1848d6e85686aa13b97e50c9c2c22978d520a8c6ba1ac868e9da41f318e9d29066c1b6069819a9478cc219ea43e1328d023af881629c41cb00c8411063c0d2074804a072862e0a681f20a88d62087832606387b29298cca338839a084915e5db963e5b38d2a725418f2c7818d0c9c0d2074804a072862e0a681f20a883622c787aa81198ba073a32a6c784da1e997850a8e706828988e25ba4a633894c507cc1d228a81ca0a6804a07c83625198ade0a8832626aa0a24058f8a25f87727cc815613ea02a1a04327074804a80c81f20a881ca2c78d263718c5a0c981561e1866200d43270d8829a28a816e1688ffa3a1897e7cc96c68b0974907ce03203494d643590da07481ca0a6804a51f82a252581f221094c60c98d26828897e8da94b50c9c0d243590da11d42a3012821e0348b1e1ea8ea60a842231ea9131072c04a072960a177950d072c1b691b807f01f804a0748ade2c7a3620c9836213981ca063c18e62e41cb0748a2a0128a7607291aa46b96529dd897e25b974a0889771072ca7644182f2012821e0748a2a26180d22b787a28b0821607290ae3a6883e25f8c46437869a149a20a1b14527437a36a5cf44e7) (ReplayFast.packedGroup 6 0x466815533dc5069784cf31418ffd31bc50631b4cef1418e79333c5063cc4cc71418ed5330c5063b74cbf141a45532dc5068f04b4b1418b491c5c5061c54c3f1418c3d32cc50656d49ef27b8155325c5063d74c9314195e5321c5069a24c8314193151e4c5061e44c631419b51315c5068684c37141a45d308c5068ba4c1f1418c91303d0e20554c03141a4c12f5c50694c419306481552f2c50660e452314185212ecc50690b4baf14199012eac5068cb4ba7141a4352e7c5068fc4b971419f352e3c5068264b8314195b12ddc5066d04b731419f1115dc5760554467141846515ec57a055456f15b8155156c55a05545631588155117c5061174b6332c81552d7c50633141bb14181b9140c5061404b5732f81551e0c5061e041a70698155054e2121528c3a2bd81512d4c6921a3841120cc02605589ca20c4b47015850e14299292d0c6121ab4ae32b88b3f14f850e6a94ae314f850e0c89b7120cc1d2116c45a14f854270c9c3e2679b81104ce661048e761449ce22679e5d104c53e10444f720c9dba18f9dd5116ce761519d0a7a5899e7a943bf00285e209a404b11680490c5c31600981560968026055831606d9b9e31b83be13d82b60b78bc69e28ae22c883424d1948a1bd95f913dc02605592ca1eca02e2f1a25291286c2598429307482920a692c50efc02605583166e78c6e0ad81b618e866e9129e222cfa4210c5c2b60098b3e0ef872e1c881b6009815613d831614e802605581b613d860e2d086c216e4b4314d9c2916ec1b659844f73f6863a13d9bce78486c216e44f713d96612cfc3422b84b2354393020a293d52c2d43a0a28b0798093a92b9c49292142b70b781b60ad845750092c61c093d50adc1b600981560b78ae61158ae20ad81aa0638a5a1e291063408cfa31489e7322842d0adc2de0ad445706d82de00981569298cd20ef850211e84562794aff00983bd2b9db9e8268ba12b8cae21e795992b8c1b61e782de4ea879e1c09699090d22e1e794cd00ac02a09045d300a85d1139c02a13941ff00a81fd2b6c02a8da42bb00a82b90e1c02a0e1431b00a8319033c02a0334a9300a93dd2a2c02a632430700a83052a1c02a504492b00a892929fc02a5414a7b00a961529cc02a54b4a6f00a9555292c02a5024a4700a9519290c02a4514a3f00aa09528bc02a45f4a2b00aa0a516bc02a16b481300a8811287c02a45e46a300a86a127bc02a37549ab00a9581269c02a80e498f00aa4c925bc02a89e496b00aa10d1f8c02a1f8495f00aa619255c02a831494300aa5f9110c02a110419300a819124ec02a6af493700aa08924cc02a836492f00a9fcd249c02a834491700aa09d1cac02a7c2452b00a9f0d10bc02a2e7405300a80510fac02a2bd898a96e42df9e4802a14a842e0b783ea009959a43c95a64f5818e2978e16568a79a441878a2eb903245f8e2514ac3ea009902210b82de6a48a3e4f5876e009852a05545cb1c8871e3d345a71729db21699c6914ad11a566957a558945e05e897228e83627b9433f1439aed0b7c2de0cf89169ab43571c887e90cfca3e9ab87221ca83ea9e6865a29d83564418496341842e00981560cf8a1a28589fe81e8dca248852a7578259248c026391433f9ab833e0fa891b9e680390cfc3ea9e6865a29d8356441849628f802605584324158d061c784a6767863e18e84d276d9cb26ba911e0cf491710b802605587b217598b9244c6ea1c196b9239c02633148c37b0a0f6908466710183cb0f2866639341f3230866607c48c3729863672743cb0f29cad22fcbde99448af12f84d26ba48ab22a8c0265748ab18d866a685489706d86d65efa631224c512600486329d8dcd149c1b600385251fdc2c60b8866e19a9eb21fd8861222c48a415488718d866a702487f2bd90fa90389cd21bcfc218d863a2f5486b2608dc9218deb218a9cee008866a9309cb5216ded284a82d1212c9ee883483319a8636795482300a910637547ff603853664747fb0b1866a19b8bd51fdc5126db44ef00a81aa1eca5e694384ed1b2c6ca19b863a7a146cb747863e740460f3f6853670145bb4fd817a596452b13786c913dc6c21518b550c5c72e0c544df26d8af9133cba219b9e21115c536431431f6478516654431733c8c2a14d8cb50bcdde618f9e150bac0260559a2e82682e33cf8fc106ac1aa45941b313384dd028c426107a51e02841ab00981562e68b922e18b7643c85d6449419f00a84268cd404b90d84560258e5900ed67e543802605585d6582402b45a8026055803a003802a2e38b72012a18a0fd8eae3bf8af20c599023318529012d16a009803a003819e1ff8b8e1fe8b720128ede33181b2396404b1fda3b20129fed00ec03a06787fe1fe91a68c19441013c2f2183404b0928ead00ec03a421803a08781aa0c7916a0098ee2013a022012919d06ac19e00e910a06a908e45b802628f8ee29ab82ea1ca872613d804d06ad19e00e912a29e99da06a906e41990820d087a6063a022)) (q (ReplayFast.packedGroup 6 0x17e80d21349d2a6019af1001c006046a1c614d804e6b0863619a9a2e009814a01b800e08c9d761029b2901bcbbe12f806e872414b2ef84be01b821e872400787185360139ac2009863619a800e68b862e1588e3e13d84be001814a08781de71f824a75d41df16685567e1414b8919eaa05286e271f847a0be857e0f083366ca400714da1c6233804e6b0856213d8c6a12f8bbe32884f23f980067d381dd1b8c40675d453718d866a22aa1c614d8e3e14e850a7a19e5615a873a1cf9ffd1b6c7828714607181866a18d9a19181d96218f9925046c886046453714d8885055c1b629d83021b58d860e2852e181a29a7ec8156021a69a07192b9181c0b60c08d861b681b629d86d6009800e101858a181945255246d794d81e60d446070c0852e1b680b61628352182854a4ae458b0948609055c71e361802629d81b68a69fb21629c56055457b9088ad69c6425f1ca85d21da41c7638863663e40b701380b606d8dd9055c3021b897ba55240b706a8b56055881202d800e0099071062ca5e680a17682440c74e5938a256937902dc04e06a80b627b8d163468026031a12a042d54a0428389055c71e013410b1c09371031c0c6036c00e009990502dc0c6003802602d40c733a8b562d881aa16e404f2d58b6206a81c603189260138cea3048916381404f0318026181818a0428b562d8804e036411b6ed863e6f540db0e281b627584f6589859e77c863e789404f0318026181818a04281c615e804e2d581b606a8a3e1b5811a811a1b9031c25e009800e181810a071804e2d58b6206d80da134811602180c63c68156641a4ea7ef41171359afd036c1b606a982a0a5988626480da28790a204597b9102c336102457b2c58b126479f2a656859e589430b2358759071c30a04286060719d3606a8b622d58cea15e85bb249a65d15eccea042804e2d594e22d8818a18181b606a800e009954a641970658988e25bc9daa2928c4a216a17625c89ee34f971a16e859276941c72d58b6206a800e00981c6292892664141c70098606062804e042830a1f1832a20694e215e800e0718cca0878cea997830a042804e2d594e22d8818a181857a003802655299065c188e234184a61b993da85d9da5071c026181818a042830a2068cea2d581aa0db92e60718c4a1ca876a0ee85a6589481b76b9dce415859253a47c7009804e062857a06d800e0b4840a100821e4b9881a1f1826e0ed8bfa095481b06a800e0098a4a64147c706292e62c6830a042860615e800e00999061b9cb562d881aa16186e627b8d3e20646e73128c1a6f29dce41597b2786430b30b86060098309097c02655241ef921a4b67e2415706a80865e28b7e8aba4ea055411b06a80da0458c264ae8d0e27b411700c801a26b8d6229d82d5042c02612f9549013c10a06a804e29294e218180260e2a06202e882a50597220a69cc618d9cf9042c04e06a825e34f8dd5013c04e062802600392e6641404f181838a0038026013840207c404f09786d618181aa009804e0c0810a2928a764f097ee552410b0c086d606d800e9038d623438a5e04292ba1b987c6641410b0038b16641404f18180261e694e2181857a00981aa0e2800e73288ae046810a3c68116013893a415a30a33a89325c1813607b88c522bc256620954a12988ad1e6c38a003840607c425f06a8b562d8802609781c62498a3e997425f0978a7606a8a4a8408819097c0261e6825d206cb5627b872a348479b003881d097c6060e2800e0098402097404f53a881a4f1944e544953654c879a013425f09799ae72b4deb345a679376cb5606aa6523459fa2375ca5a05549d706a892638189d68a94dbf1ca8769332c4066e2970650581724a04bb32aea62e1da48e306a800e33f8c5a25799063769859206c00e55045bb02e9dc5136dfb62f88b5d0e6cc7e2d7438b003838a06d96990e2c1b659f81b6500838a2388dbe06da4a63328ce2136925e0e6968d136c38a80b8a1627da4a63388cca06d81aa1ec8812063898a16ea0320d080260b7881a3758cea2eca55a13691721bf9509375c9f620694da0c5481b32e8f86340438b0d081b659881b60e282de206438b06d940216e81b649788e236f83622b7802606d876e05b838a3a19f3297ba2c258345bb0d085b9238c1b6034940122cc8b22388c9a0c44dbf06d94890d6c35a1c5458728a858536ecbe611794e1207d41603497251a9c6a656ba1c1141c1da7c941f777285126f1402b2bd881e22d81f692c8b121ca83ea00aa5a90a8ca5a35482a1054c506054404b14180491fdc5061fd482314197b5055c8220554d97141a459174c5d2055419b1418199362e60e05544e713981550c9c5060c944fb13e81550acc2b205542a314182a1009c02605541db14181d910fc50610f484f141884d35dc5065f94853141885135cc5068d54d6f141a63920ec50620e4d4f141a211350c506591447311c815534ec50655c4a4b292815534dc50638d4d33141933134bd20e0554d0b) (ReplayFast.packedGroup 6 0x7a52110fcbde23f8de905fca668cf817e8698d6a99487aa90a442b039a77d0afcb9a0af4117134811507ac3e607a407f18b807d096c25a009440b1dc94150fec85200943c320e80250eac24a891406f109806d0e8cb6211c43071e480b50bccc6202d42b31408025099c42a345842d078cb6e2a441bf55b929e47d81e249241332a88f0d039c0e67bf81324ac813206f80e64a09eca1bf870a49aa2ee497413304c81be2bca18a0ac8266505a1a645496261e9a3ae3a68c4636a912d099caf28628b3652b413303981322bc92b6862973106fc1be0398af2951a2a247040e709980e617d87b5099deca04c8a5213e413b16f813a099936d089d4161dc967d06fe2c64dc40e786180e608788b62bca1a62ca89f24bd40e704c8af27bf8b2a8618a6a03994d65dc97865d288824ed40e77bfa1862bc8b2a29a83aa08781be15783060bc82261e980e60d883a205b8e9a3a2838213243ab593947e58f962a22093250e6c5da00942f308782f264e430b3968bd68e943072bc8b2a29aa3b200983f90bcd15e65a41337b289f680b81327b289f62bca2260b841330ac9eca29a8af286281310acdefe2bca18a5ca423b4f49f7a30341df30483a9035c0d6653854264a40d714c853a68c406300b80d686980628738a667bf83da0b481de2858846456823a11382b202e9d150acd2820a9d70625d96f108ec2d24fe925659d966e59a979e191897674541df00b8062873a1d62a78a9a2998b0e1098cc225283b628889aa2928c52340406300b80d68158061035c0260f980d5018d67e5ca870a4dc402f00b8af20b888b60099eca27c8cc100bc06200ba1a65c8402f08e802d073c936371402f077806200b9f2252b972a50597325c1928258993ca05c81ce1e9a13e5bc87d225d9c929249c2508ec99a0778a6a018802e7c88a3252b94165cc97064a096265f3836205c867a9cb967e3a68e9e3a28c463cea0f209f823a2688d260a996f230c95490a9ca6a1f99f8d08ec8027e393d9077c0620fe802e07782e22ce822b2a7a5cd077c3fa4a0815a61ea00294fa39e17990620a9418717f9c5208a9ae5035cc1e33089f22ce406300b800e0098c1e8698cc207489f221588462ce93e60fc894e3228baa007a47a20ba77e3408b5e2f980622f7a48a3c28da6476887639d402f00380d60098c1e9dfa1a633081d227c88562118b3a4f9a0160fc81de2538baa91e802e061883204f8d2647e91de3b391c1035c00e035818608e815a8f582b233a830508ec23a0bc894908eca1a035818600381de0ac801e425a3be27c80922ce83520fe41df33a8151061c1de08e40d792f80d63078bca33088564f98205035c0d62f684260c2808a9a881860e69ede625439b7b581ca574430b92f820704f9281061c42629981523228a85035c15a08180d6882a3d694f84162f684269a781860c2806e33e430b2f68fd62998a91061ca6225790a60619f1d0c1dd520bcca9e0b8cb2a40da0dd0afc93641142b718982790a9d53225d95350a0c7be14f97c108ec00e98f819a9df809a85242330af8d61077cc7e2f38b5d061c3fa351a721054c95225389f28c8414b03493c504fc13e2d682a5050c38a0038b0904fcb5a04f40fb2ea8cfd02bc00e902406f30189e5019cd86218405b054a77d013d6b60349405001c14268b862e01680662fd826e00182d2296a1c601380862a3806e09f88aa06a878a16d8a460ad82ea32a839901bc06668b805a021862e124811d019c05a0139a2e87182de0cd9a2e18b814a0d582e1001c05a0019a2e019833674a4067016804e001a1c60039a2e18b9d2a11e806601b83fe09482e234d8fd901bc62e68b80868718a8e11e82d21f58bfa06a83de0c18c3e88b811a26f91d9019c70a1c19301016c04e87187828718006013805a02b9a2e18b9df66bc82f238f80669128c2a0b782d226f8a8e22a873e36a843e77888f621c9745019c06601b8b8d019c4d223388fe7788bc201988722028f5239282827188cb274a40af0b88fda3248255016c0060bc9af208f84d20139df668b88aa871862e052811a0b88fda1ce805a6ec9de28e589b2136405b1ce805a08f88ce1cf88ea7788bc221c880a0c28f522478e4a03ea66602b8602718414b353a77e30e847a05389be1e1871291241431b6804d01bc2de1f3404f871806e046856213d9a2e0019df60509dea01384a61349d9e1dd9af1013e1c615884f677d804e77b8bb668b8186767814a16685967189d2a11f9ddd061c592052c14a38e8f0217a414b0139dee052821e17b9e823bb41430139dee31a8bb61358dae0619df20509d9e16484b62ff8ed1050c04e77b8142087a50615c9c61050c04e77b814a3f79f72050a506718414b0139dee31a80260038ca2233a246718857e05241871358c6a2ed859e1288fca3f38f367dc8fa23c0814232885ee71888ce087a245052dd2a1029af101be1c6001804e77b802677d800e68b8daa0bc88da08e86763fa8fee38e8f1e7d78f023868186))) (q (q (ReplayFast.packedGroup 6 0x192889901ed81a01e885e26489fe27a85422ee889a608806e23498362028e2e615410f09a820e06d829e611822e107899627f89ea227889a2f2810d08bc20e06d841e26289fe27a92a62279a26713822e61b429f09a82f2015850e0a742f307a9fd90a7c26a107802615d855a2ad899227f8a9a27a889a316895e3778b2a641410f043819109ac20e09a836a0c182f109ac20e0a781ea00281b626282690c2c1b661d429f08381b6262829e009830a09ac26a5c8830700083050c2c98a50d820e0bc8306000820d0bcc00260f429f0bc836a611829e0c2855260f436b26294350bcc98a09a830a07482f10c2d8460a785520c1d7f226798190bcc98a5c8420f083826109ad8da60f837a690426327a89fe227420f27f89ea9a8889907dc056144850e60441eb2ad89fe2a689ea241890a227889a2f2857503ec53217340c71ff850a224400b002802604181ea00280fa09880c600982de0fd820e05e81f602c8be6119808a009830a00d84522b8933507dc02607a8ba600982621f5800a083817a0b781ea03e80c657a826a2f782f20c184ee31ca04a07d957909ac02603180fa09888220e2800a083817a0fd81ea1fd83425d6420f0b7845607ac26200281ea0fd81b6009853e00d41eb0418025045c1b62d480b1002c026045800a070cc722d7400b0458026002845e2e981b60768d7603e80c6009801a12381ea070820e1439bdd083c026083998a12c8b3d083c5c253f41eb6ff9aa66f684b216a94fd070c50e70740af47292460d080d209a400b031826203e811600980b200381b60e287d606a81da2088b5e57a881231c84f60c18d6a29680ae07081ea3168c42083834200293d6034820d07acdd2361888a00293d607a80d25d941c303180fa09880b21f583de81282de00995ea02c81b6003876e09581f6070800a4f593022c88342446846a51640af031826203e811602c80262d784f60c18c7206d81aa1f5881202b82de8128ae613640af031826203e811602c802607688222d784f60c181b635a8a5a31c81aa1f5881257a838a00380ae316812e072833621ba4220d0820e10c9bd21788ca5083d21e55e959e25e855d02bc02602c87d657a838a06d8dd22838d8602b888a21b800a230a4220f5820e080836902bc33602b889513dc116009826203180fa02c8b5e31c81b606a87d620495ea208838a00382c604687f619b866a0d0861e6db9bd22fe8c4213d41172f78bce2f98b6e03e8262031802602c82c600381b60e2866e04687f619a8caa811861e6db8bfa045455f37e9c35041c1064a49425155ccaa2d740fb03e802609883f231f8b5e2f78be26968be600384be91e84a103ecc7e031802603e85560e285661cb8b5e2f98bce32a95da4768119155cc7e009a7860098c7e318855514cc5325ff45571f7802603180363c2866200e87421ab40fb31f88e603e8c7e32a88e503ecbde2f38be62d980fa1f7a46e1ea848a15540fb00982de06d838a1cb9a2e11e80f9045c1165634557415958d044c4be044827687180390d5d926001426309883560988c7e0098b5e2f980c60a042631fb82620318921098c1b60318026300808a0989299031c026155a77e09480c61fb455744580269df82de33b80c6333816a1e781da208855e1fb87de00d83de1e5833e155849613a84b24c093d60c8911a1de945d155c0260d0959a1238555157cc7e15a842e0248bde12f455712c84e914dc02600d85071dc94390cfc5320cf42eb0039599031c1b68e180b60e2a77e0b78b8e031872e1599a2d031c0b69df8c6e208838a06d82de2e3a38603199e20ba862a33381da141848e355450702d882231b81b69df82de0e2a38603182ea18aa04600384fb2058b05031c0b6208a77e06d82de2e3a3860e282f29438bde31d8c72812871299e8aa6031876a1f581f1031c0b620881b69df82de31b82f29438c72812a6322968c7a8e1862a36180c637444f737e959d13cc50a73b40c713c8cce06d8b8e9df838a00386ea1c084f61fa824a253829676a85d603183424c644f70e287d61c781f113cccce06d8b8e9df816a0e2957a4f58b224c08aea1bb84f21e587ae1ea877a51244f31fa824a0a594fe1699c761429ce5136c1b657a81f655e93d62c8817a6dc850a6db41f70e2800e10c86ea1c081f64b184da0d0935225c934d136d38a4eb817a17144cb2f7a40e8a99ffe20844bf1ae921600e44b71d287467ff41074a48105129cc1e460423708d878d08fcc7e9e1423712d800e0f983f6039802608d802e31fa46e2d785062f38cfd08dc55e86983f603980269df83e60fc800e02ca25e1298bca08f84be1449e5e7989b16134823512fc0b200984a62f293ea6aa8daa134869908fc3f603980269df800e02c84a62f2855e0f983f22cf853e1439bf236a84d208f8699129c4be14f84a512fd65e1448db279944a714384a512dc3f603980269df800e0f98e5a00b8cfa3af8c8a91b8ce5129cdb26fd44a331f82b111ccd6e2db9eb1113cd36) (ReplayFast.packedGroup 6 0x3b413700381b64bc86b203bc14a08b839a53f408701681aa02186a2818408706d80869a683360cb8a76441978a01681e606a81ca19482da35289b61ca80ee12b86b25528026353835a9e340ef0718389029c1b606a838a0038d7e2638ce280ca2264a08406084865a07c8186021832e01681b62c58d7e93d8bd22a084ad016c0a6009805a0b785e2175924d016c1b60298dc684a8d7a84199a60b7807629d805a18a9eb200c802202eddc20d4405b06d80263718c96360884a314838a68b822e00981b606a93d61ca816e0168119029c0ee37180ba029878201d8a7606a838a003a10225a8c5231694161caa28e04d8406001413706a842e0e885d200396f202d860a05a81a65c1911a04d815e5c8818a2a987d209740ef01d804f0e2800e55286ea01340bb3718c5a1cb80761cc80a61e080b629d81b618280ba0269ae220d88ee27188fa2128d1d02ec1b601d80ba7dd878a7ac40bb1e0872e02980b618280ba23381a61c7a5e607a81b61e0872e02980b618297a631687320e2954a50596f25c880ee0a683123e383ce0fb43136b19aca6b79ad210d85963ea40bb06d87821cb80a602d860a5e98c5a01d84860e2954a505972202e829a737849a73140a71e080b629d838a06d86ce7f280a65529416840a05e2438312371a6a203d89ca5c880ba0a69ad612a9cdd0c4c07629d81b6125a65a00ca69e6eb40a729d878202d80a637181b67f286ce00380f6272890e2be40a706d81aa29d9416840878202d838a1a097220a68dc62f6a69e316872a5bca28e10b83a202997060c49715029c8ba029415f0e2876e0a68806057a24d135d54a340911641544d31439b21131c7ae1d5448f1a3a5d511dc02611d811704581d111dcaf6274446f053a1ed019cc820e282761cb80650f2c3ca90481f111ac93a36f42ab1f082fa2c682a9118c1b65e99a027fe445729d82fa1b544330e2854e1cb84c509ac46e5af40db00980da0e2a04609a43f70258bda11943ef0e2800e19943570e281b6133805a4644207095820509dc6ca15182761ee40070d59d3e18d8606001436b25883690f9c3e693e8fda151863a43143e714e8636183435719a863e0d543d70e281d21498d2a063943d09dc66e18e9c09019cc820e2806609d8d66145866e70f427732080660e28d9219b9b71019c38a144854618b9e7e19b9cea35b8b6e2d29e7a8d9863e7949eb209d8b4a0278c5643082da019878647682de1e0435b1c8872e1ce83590e7c1722ba935689388060fb4397441842d0dedece3828c72249436b2ba817256f959609f8f66580435f340989633e434329aa159047c1b21aa8039032c08a04b811e29880c90c9cbda666430b044847600e430703980350bccde264142a729d8a850a7c6ae00e428b007845d09ac91255186f2544414b101814a55042631959b8108bc0ae48a41eb02b928506fc79e03980269df9faa7c88212043823606f80e6002802600391da0099b661509b5d05fe6a237440fb03e853e17341773228c723be410f35f8a660038de29938cda3348176811a03204392829cc846105dc2be2ca8aa6650893624ba3ed043e30e0399f2235fa73a378a03252b82a650597165c196260d889dd041d1e202bd28237b810602b810e120410701a91c102bc0ae05d81060f98919041c17647ea1a603991de4a9828e28d8362009810640293ca964417702b803a41687e221940af02b817602b800e47e83e61fb417747791fa03492a902bc0260b9817602b9f1647787720a2817e49a87a20e792a905fc3424aa40af05d806a0098dee05f91de44687722cb87a602b417f18b800e7c792a60b4a77e4778106918417701a83960ff862e009817e039800a9df800e18b80261f7909a1e58d3a1bb92a645591cd01ec00a33e406b009806a01e832607a834200e817649a41eb01e806a00983262979b4e26291d6496845207a8302361a13e14b8c960d7420f002a77e46441eb01a9b4e009807a0c9925a49981771ba922501ec06a6d38079043c2364ac407b37b848101ac06a36d92a901ac18e47740571d087dd000c002262a25e01581b6315856e01e405726280022fc8992015806a3168d5901ac05626280022fc899228089ea3748d59015c06a01580021849fc901ac05698b868e043806a2628002281a4ae7c08a023ac802604e410f000a46628089ea373802605d972901ecab62a68d89015c98a000a25e01a8ab62a68d8a2ae806a2af805501ae46600040571568765000c1ea08381b6000868e0438056009806a156868501acc9a5c1807a01a981901ec8d22379821015c20e0438026000868e2808a0608b86de01e8056105954a13584d269c87765f6407b2ae8abe08380021a381b601e422f08380021a381b62af8aba1d9820e0438026000868e1059a0608b880e664422f27f89ea6218f1a229410f27a810e27f8899043c0020278bda117407b1388765000caba2af820e043869206d8766098820e000810e2fb89fe27a82f20c297f201e982e)) (q (ReplayFast.packedGroup 6 0xb7838a0508a9605588fe680846207483d60a698dd055c04e0e28bc61bca37d050c04e7ff8355001c0460088de6264804e0e281b61da87d6096a78e00181c6132404701381b606a800e069878205080921529ff67fe82d22e384922a38c3e09b81560fa815e2db8b7e2e281f211a87d61ea98ba3398045057c78205081a606d9ffa0b48b8e7fd8c3e15280922a3826e05581ca2d981de07c86d205741cb1e081a606d81422e39ff67fe82d215280922a3826e05581ca2bd804e06a838a04d8a7e8f38fa5072caf606d81aa0e28aaa181a2ae26e8a79055c04e0e281562ab81c61f58769055c78a29681aa16d8a45050c78206981aa055800a32e88fe32b814243e8ada28a81fa074800e8e281c907ec00a24088f206d873607e873221a41cb0e29a2e34981c9050c00a32e81f20e281b600381422c182121f583c9084c00e50e800a24088fe05a838a06d876e0df8e8e3e4821229589c210fa5121bb9891084c1d20f5912d055c04e0e281b613385ca2e8863a9128d16055820b8f38d5d055c7820e2829206d8782013838a18ea44a1cc87361fa81a606a800e296820a0ff831605582ba5148b21082cb1a0f78d41069c04e464838a06d800e1e0800a32b8cba07c811a0b481a613e411b01391920e2886e04687f907ec43e00241f306a87b220441e73058d9d061c7860f5415709487e9046c1b690481a6994404f0138155033cc529949445013c782013994a04680ce01381860e2800e56385e21c084820b78b05033c04e0028cba1cb8c7e06d81aa0e2800e0088ba60339a2e34981a6074a38a072c1ca07480220e2876e1c085e24b191c206390160d88241072d3d606382e9069c1aa069411b013800a31f81b606a811a32e80220b481a71e28a5a0e5411b013873e0028c7e046898a2bd81a62c68715069c04e06d81a60b7847a34d41a7013800a0468af61c887ea1cb81b62f5873e1ce838a00383fe06989ba0728aaa24241cb013800a1cf8af62628c7e1c541a72bd898a680860623a411b1cb804e06d8bd6061838a00382d235882de3808119061c73e00281aa1c88cba0de404f0138c8205b818600881b606a838a1cb87221ce84320f982d2262878a26d8a5a352910629c418b62394cd061c38a06d872e1cf804e358a50e320898a05b83e615389b61c5416f2dd8cf9057c2de00380a72c18826624404f013872e0e28ff6013872e0e29a2e0538b8206d8d4e0b782d22bd80920b2854a013872e0e28606029404f06d815e009872e0e2804e35c8275057c782055c0da052c026042c02204240ef52b97325c8962650597924dc40af02b92b5021c14a03981aa003815620881da0218be210b8c7e02c8e1e85b8711021c0e60558822052800e03b80b2021a1a698c40870399a5a33c808503bc0ee055c14a0038efa426815e024809a055415f05380e606e4157052800e56a80862c08d023af8c52099811d052cc9630d8dc5041cff239640ef31f80e6155406b01a878d029c03e3078b720dc8acd01ae1a60fc82d202980ee01a8026119801e3088c56074800e041806a00984660078b020ac410700984a211640ef01a80260298c2202ec00e039800a39640a70fc82d200384be0fc82d201a800e994811d01ac0a6003806a0098d3a1e780e600e82361fb83f2074a77e47682d2918943d029c32601ac06a06a8b662db8135021c00e12f406b009879e10a800e426405b411842d013c1b636540330fd8d01008c04e06d802229d805a0c086d684f8d8601a8d1606a815614b872e1e08c120b78136464884e0a5402301681b6013a422008a3e21cb80320b7878202da4220bd8ad629d857a162835100cc05a06d804e90882f600880322b58a7602e805a06d804e90880228f8872e34581aa021802693d8c3e3608136464408701681b6013806a003840615e406b01681b601380866a4871e29da4222b5806a00387f207280a69948bea1df9539029c2fa01a805a2c681b6013808698ba422008800e29d8ad66a4871e1fc84ae860878206a8d4a16183a254e408701381b60aaa70d01ac04e01681b607e83d215e404f021804e0b7806a552408701382de01681fa1e0815501ac58e0e2404f06d804e0418222016802630d808608280a601a80ee0d1410706d805a013802630d808629d910606a8d3e352842e1ca813605283520bf8105052c98a00989b60e2814a13f835a353854d052d1929128cbe18d831d04dca2e002410706d81aa29d91060218352112872a284805a013802630d838a34f892a350813501ac02606d8c3a353806a04185e24f5406b07480260e2800e063806a168816e3a18c427cc945a567a2c2549404f29d91060168782013848a7e9a0f6055404f016800e29d80861fca536193804e0e2800e101954a16c826a589413700283e501ac06a17c408729d91065e2864e06d805a07980a60e2808604d8c5a03b834e81e80820be879a00987ea1c8886d03bc0a603b814a3279625052c0a60e280261f5a00e0ef843903bc00e) (ReplayFast.packedGroup 6 0x1a805601e808e0278ac22b183fa060409f027806a015807a0238026919849e04c8909027c056009a466243807b2bf806a01e810604481ee05a80420b7802600c8b06062943a055891a01982521e587aa02780ba04641130f08055041d11601540bb2b78779027c32204d4057015806b1e78041015c0560278026019806a1af800a652824212d81121ab409f019806a1af80420b7802602c80fa006874212884a6002801e00f8af60b386a901ed22e010406b01082de00980661ea803a08b92c61bb940d015c026036801a0538b9d010c056009806601082361d087461d2824203680b27ff8009010c11e011804200680920664057009806a2f6845e015801e0ac8c8a01e809e009806a1488056919831a243406b015809e01a810602e8dba00784a1041c09e01a800a02ec0260418dc60458bee0a2406b0f0809d015c09e0f080ba02783c201a8142107805609883fe0038caa0028cae0a9406b009806a3658035027c09e00981ee0a1409f00980e69df809e039800a009a46632d8bee93f845e00781170ac800d027c02605080e69df800a9198cb607483f208f800e027a47a1178b6a0ac408f02380661d0800d023c036002802601987421d1874a07d825e23a8475015c0361a380260a8a46600980661d0811500dc02600d803a01580320578542052866218c8b967a14007001808d041c006041426300184c507dc00607d411f001811d03ec00603e40d700180d5097c006397425b001828108ec00608e41330018131090c0062d1423f0018459012c00601240a300180a108dc006147419b001819908cc006139422f0018451088c00634b421b0018d09084c0063c2420f0018519082c0069a14207001921507ec0063ee41f3001994106cc00606c41ef001a46d07ac00661241df0019205076c00692241cb001a48d071c00690140b300180b106fc00683a41b70018529069c0061d84187001875d060c0061d941770018755015c006074a332015415f2e98025015c0060098c5656b8472104844e1164037015803600e4057001815e0158e5900dc006009815e00d854205d8d7214f826105dc00600980362e58149057c0060098c560028bd621f8af667489ce343803a80b8535055c506009414b197863214f9b75050c0061fb413715084d1046d6d64ea86fe5e0411301086a902bc11204681be02b411b07a810e49f411308d9281042d19686e40db0018ef9031cbd2099407f039823d01cc0060c140430018bde2e5804202c984a03e8c7e2d7807e0fe8072460806501cc00603180da01ca0e9036c69622f40730018b96010807e02c8c7e2f78b5e03180e602882b21ec8c3a91e80720b78285031c0062e5804202c8c7e2f78b5e14089ba26d846d01fc0062e5804202c8c7e2f78b5e0398036028840a00e8d3601c99065ca85ba36c8cea92240730a98071010c07e2e58b920108bde2d780e63538006109803610884ea45987ee094833e12c90f101fc0062f78b9601f80c6024994a5fe80da31d8cae33da77e06e84de26da73291e40db0018b965fe8bde01f80c610b8d12343810a0368d4624d8b5e0399ffe09ca5b20b799065ca8e0636c8cea923410b32f89022d740db001803a2f7807e10b8d122e597fa03180922d780e67ff80362a382de10240c700189922d1842631f842d01fc0062e5994a07697fa2d180e600d81de13a807e8ab8b4e0b089ae0318cea3138c0a07b833e12c954a929958d031c1de33f9056336958d01fc0060768c4a33f8cda2e581de0398b862de8bde34980c635482a691e905635384d64c093d622381d201f8ece53340c73128bde2e18b7a28a8b7e98c89ae37440b70018111019c0061f7404f00184bd011c006871829d008c02237140330018035008c006008852212f81aa31480327b4878a28a80063be817605383862e04033001802214884be044803200180221488efa31484be02480461ab861a01b8cf9011c00604484be0c28f420b5403301da5b1008ccfa0018c52396909a3228d31006c006426400f3968007001800e02d81b62e9400f00181b63988022009810a3408022009800e64180062f6802215b802606d81aa37888127f7a69e317801a00784421f2821a081402300180222d28d01008c00606d8032019400700180da0528007001804601387820b7820d001c04600881b600180c69038209031c046013838a1e082de0318fa6788873619a831e0d540c71e080460088006013838a06d800e32b8cba07c943a05580c61fd811a1ea81aa001878201181360c086d236687ea0508339055c7820b78022013838a06d88fe30f890268081d20f5a4320a684f2735414301381b62818a022af8bb2077852d001c7823798b8a2648b6e0118022013800e0b781f20018aa62ac87321c983761fa815604681420ca8df26244157008838a06d8cbe060823268b41433f086c257a40072db804600881f26a48de6264804e00380061c78d161889892050919203182c623a8185050c022003943a))))) (q (q (ReplayFast.packedGroup 6 0x2a81e201540ab2f68b0e319403f00f8006340400b00280ed028c00a5cc40870028c9d020c00a0d9407f00293d901ac00a5af40530029281013c00a5c5404b014842d00fe0ce8759896007ccfa001c00a012800633a803e05483ba7c887d2869801e01aa73229a82e248ca3d601382da856406b002800633a803e0129f2205483ba007a1a603b8039007c00a007804a0018cea00f81520ee9f221f4a2968698bce184806a88289462b08ac606080d68ac8b4101ac00633a801e8a58bce2c389f228689fe319401f002804a0018cea00f81520ee9f221f4a1a68758a9e2a88aa625181f2286806a007869d01acd862998c4a2c3808603390a227b404b06a806a012804e0018cea2a78946215a4b22a980e68a5a1a695d81522f3820a0718b5e65280d605680aa08c401f0018cea2518a1692c8bce31f8936007406b00180e633a815200f83aa028804a2a78946285a4b22a98aa22f3807e9cc806a040407f0128aa62a8807e815802e069407f00180e633a815200f83aa028804a2a78946285a4b22a98aa28698bce0b4806b0698c7e007826606f401f0079046174404f0018cea05480e673f803e0938a9e25188568a5812604b808a815802e02c404b0018cea00fa2960548b2a29a804a093812d012c00633a8b2a27c89462b18ac2882a1d68698bce07e81a6061994a0359f2e02d804a00280062ca89f28758a6a33a89462b089e2018810604e404b00280062ca8a6a87580e633aa296869a57605482e225b80aa040861204e403f2cea0de27c9831001c03e33f80062a7804a013a4e2282404b0018aa62a8803e01f806a33f8cde31ca39e039a1a695d8be6035812210b800a8699f22039805206da05627887c2186848e02b803a012838d001c00a00f807e01a8cfe31ca39e039a1a695d9f222ca89f20018b6e03080d603287d2020862294640cb030a0de01a803e03989e20ee80ae037813d020ccfe2ca89f28379f2237980820148ac69418949020cde67c880e627883ba0ec80ae020813d030c03e039a39e869a57633f8b2a27c807e00189ea837806a2c3804e030994a1d387526a2825600b87c263a40c37c880e602c847e2528ac22b18083014a0f6278810901fc422107804d001ccde31c800501accfe3378c72039803e8e7a1a695d806a01f8b2a27c81fa001c9ee10b8cc62f9800501fcaa62a8806a33f8cde07c81c627b89a6652807e03e406b00fa39e33f8c722db806a02081c606f994a00b80d618882560e4804d020caa62a889927c88b0e0209fc602483c62c98a2235e8d8e0798185024c9fa0ed8b39020caa62a7841901accfe31ca0de2ca89f227e806a020a3fe25240832e68b6e039893e0eb894101ec97601e406b0028b2a27ca0de2648b9a2db80e600f8cfe3378b0e0b8872a01a8ac6252824a0208176188839204440832db8c7203580c2013406b6a281a66528255014c00a06081a618887d1013da12009403f00f806a02080e62d5842a0948b3a06e89f264b403f039809200f8b622d5a1a657d805204b8a6a3d28b2a0cd8a9e013811e92c8265014c03e2d580e686995f61038092107808a1058cfe33789ee0328a6a3d28b2a0cc833601480be04940532a98a9e022841e059894a21582b6014403f00f80e60708cfd00fccfe2f78be603e401f31f8502324801e00f95d103ec0b207682123318da63b680b9035c0e62d78415024c0e200289e29cca1a67c89152046809e5cc800a1e9941619c937101ac06a01cc2460948b3a08aa0dd01ae1a603995f648640470368046053a1a601380e60249eaa9cc9175000c0022a98abe2ac8aca01a88fe32ba4661c580b101ac00265ea46605b80d9000e466000806a07a801a03e88e901ac00291980b2039806a01c400323e88fe00080d656ea4662dc80d9035e46623f809a066400323f8136035898a0009f7904dc00a23f88ee23e8ace1ad8c56077411b0029625045c00a5c141134188025001c0062288041041c36e1f0861206140f7002990502ec00a5ca40a725688b1027c00a52b408f002937101ec28e0e7406b002801a32e8c8e10980e601a881e0a98402096407300282f1001c20e072887a0cf800501ad4e20088071019c00a50540570868222370404b00297064f6972205c829a6df404300296f1009c00a552401306a802635f810e2c5803a210a64e9798cda334a0623d18dca33a80c60048a6e01082d206c9fca0128a8a24388ca088404337280c619f804206ca43200640430028dca11580f62a2a3e205f998e09587f1009ca7600ea04600940370029725009c00a1114023089800b019806a02e87521d3808e027800a1ec805601e80361078026010943a00881062fb8afa2608a863228cf9010c042027800a01a80661ea87ae1e5805601e80360b7802644680a65d694ce4ea811a05e81065dd8779029c026010807a027800a019806a01587aa1ec80360b7818e0298107354802102ec09e002807a003408f01a805601e808e0098ac22b18c1e060409f) (ReplayFast.packedGroup 5 0x29380ea36ca12e3d58f723f48119003c002811806a04380ba1be8025002cb1e000c00e02e80028118009003c00206aa64e3368d7e0048cd20af892e073400300d80f6000804206a8ad9000c1aa03d8032217801a25c897e2598116014804e22da5da92c801e000802200381a20658a4224e8b9e1858132255401f00a8239003c002008890e5158cba003401b28e801a023801e00b809e02081aa04680f600c8066008a77601a80a201da13e1b183a63528c4a10b83a2013401f007809e00bc0d2019401f006808e45480263a58fae7cc80f629d885e046801e019a5ee01a807684f83023498c4a828868a09f81160d4823a038978a3219da9007c086046401b00980f61bd806a03c801a8638fb61c0803a9be91523a0806603484c20b9809d006cade019400f24d8a2a016400b00986fa01a4007001800a003801e02b8072006401f0078042087800e00280060398046464802e815803d011ca62211a426160403f087800e0028006039a6de8ef8019007c85e087800e0028006039801e4869192815802d007c85e087a74e006400f0128042869800a00180e60038a2629a9152006816a00f80ae278809e0198116023807e0d89309003c00e001800a006814e011804a010a1a60398b2a2a88aa62b4801e02b802e7aa834a00f401f0018d02003801e002801a2dd8cd605a88562868cde10989e2064a73201584ba185879609e827e02780661de808d015c03a040827a0318205011c00a001801a0118b2a2ce8a9e89b4047001800a006800e0078cde00b8cd62ca8b3a3408a9e25283ba06f80c6011404b869800a00180e62118a6295890a6026801900fd152005c066045807a023400f0028006036400b00280ae0228056012803e2a7a4b22bb8aa22a6841e0018b0e04f800e3408cfa388815a018802e3358bae005820202481fe08c80961a989f616b400b9cc803e27880560128aee0019f220038d0233e835e2f6806e3358a66078800a00e408b00f8a9e02a894a215808902ac0be022c08a015812a9cc8125015c04a039803e2bba25e2a780062118a6287ca56222680be022a6a22ce800e1c682ae067404b039803e2bba25e2a7804a87c9cfe958404b015804a092a1ce001835d012c0560399fda00f8a9e2538cd6278a4b22a98aa210780067c8804a34040971078bda02a842d015c0e67f680969df81ae0518055012cbda01240ab0788c65015c03e2a7894a2858a1a27c894e335a4b22a6841e0018d022f6842e)) (q (ReplayFast.packedGroup 3 0x36880022c7800e386902e39080e6045800601380a256f87da27685de0f8805e0bb82e603f401301980020398116001804e002a732869808e454828e02993ca010400b004800a00d80ba9cc8019004c0520048066002803600380e60458172001804e02e80a2027836256595be1f6836a3a18f6609f80e245483827b8898628c808e200807e29a8342227806a20f8215004c00a00d805202e80122bb9152005804289083da006c08e1c38025005c06600280360398116001804e25881720588016584839d004c00a00d800e0398116001804e014896202e80a22cca0ce0238042) (ReplayFast.packedGroup 2 0x66002800200380120288006013811a03981164f880522588172075830e3dd8f823da8e6e7b88802005804201f8aee2cca76202340171909665004c0160048051005c066046809e0d8800a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3467:=zb 14 5 (by decide)
  intro h16 h24 h28 h62 h64 h78 h84 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u32 := (R u64 (R u28 (R u24 (zu 31 0 [27,23,63] (by decide)) 24) 28) 64)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30872 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 57 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z826 u78 78),(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1731,(zp false [5,17] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z166,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z166,Z166⟩,⟨(R Z1091 u87 87),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1989,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z1989,Z1989⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(zp false [9,24,53] [] 0 0 (by decide)),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z344,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z344,Z344⟩,⟨(R Z1275 u29 29),(R (zp true [22,25,41] [] 0 0 (by decide)) u87 87),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨bk107.1.2.2.1.2.2,(zp false [24,51] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3255,(zp false [17,29,51] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u28 Z1427 28),(R (zp true [31,37,59] [] 0 0 (by decide)) u32 32),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,18,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z906,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z906,Z906⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,57] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2653 u56 56),(zp false [6,9,29] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u24 Z1110 24),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2041,(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),Z2041,Z2041⟩,⟨Z2976,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2976,Z2976⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1312,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1312,Z1312⟩,⟨bk43.2.1.2.2.1.2,(zp false [29,57] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3353,(zp false [18,29,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z609,(zp true [11,25,59] [] 0 0 (by decide)),Z609,Z609⟩,⟨(R u93 Z1503 93),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z982,(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),Z982,Z982⟩,⟨Z1859,(zp false [6,51] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.2.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z270,(zp true [35,62] [32] 0 1 (by decide)),Z270,Z270⟩,⟨(R Z1143 u88 88),(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2072 u56 56),(zp false [18,33] [40] 1 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z463,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),Z463,Z463⟩,⟨Z1338,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1338,Z1338⟩,⟨bk45.1.2.1.2.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3434,(zp false [24,29,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1546 93),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u24 Z1001 24),(zp true [14,38,59] [] 0 0 (by decide)),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨bk109.1.1.2.2.2.2,(zp false [9,33] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2776 120),(zp false [9,17,30] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z300,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z300,Z300⟩,⟨Z1161,(zp true [21,26,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2203,(zp false [20,33] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R Z3099 u128 128),(zp false [17,20,30] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z501,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z501,Z501⟩,⟨(R u28 Z1361 28),(zp true [26,35,41] [] 0 0 (by decide)),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨Z772,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z772,Z772⟩,⟨(R u93 Z1610 93),(zp false [3,30] [40] 1 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 48 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(m.conC 0 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1756,(zp false [5,29] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z176,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z176,Z176⟩,⟨(R u24 Z1098 24),(R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1993 u104 104),(zp false [17,18] [40] 1 0 (by decide)),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,29,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1281 93),(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨bk107.2.1.1.1.2.1,(zp false [24,54] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3262 u128 128),(zp false [17,30,53] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R u28 Z1435 28) u32 32),(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),(R (R u28 Z1435 28) u32 32),(R (R u28 Z1435 28) u32 32)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [7,37] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z927,Z927⟩,⟨bk107.1.1.2.2.2.2,(zp false [6,17] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2665 120),(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [26,62] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1115,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1115,Z1115⟩,⟨(R Z2047 u104 104),(zp false [17,53] [46] 0 1 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2988,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2988,Z2988⟩⟩,⟨⟨Z390,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z390,Z390⟩,⟨Z1316,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1316,Z1316⟩,⟨bk107.2.1.2.1.2.2,(zp false [33,51] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3373,(zp false [20,24,53] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R Z615 u92 92),(zp true [11,26,37] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1507 93),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z986 u84 84),(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1879,(zp false [6,57] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z276,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z276,Z276⟩,⟨(R u24 Z1149 24),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [18,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z475,(zp true [7,37,59] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1342,(zp true [25,41,59] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨(R u45 Z2312 45),(zp false [53,57] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3458,(zp false [29,33,51] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1571 u78 78) u126 126),(zp false [3,6] [46] 0 1 (by decide)),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u28 (R u24 Z1006 24) 28),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 (R u24 Z1006 24) 28),(R u28 (R u24 Z1006 24) 28)⟩,⟨Z1955,(zp false [9,53] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2815 120),(zp false [9,17,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z309,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z309,Z309⟩,⟨Z1167,(zp true [21,37,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,51] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1407 u92 92),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2329,(zp false [3,9,30] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 18 5 (by decide))⟩,⟨⟨Z808,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),Z808,Z808⟩,⟨(R Z1623 u87 87),(zp false [3,51] [40] 1 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 51 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 6 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1775,(R (zp false [5,39] [40] 1 0 (by decide)) u104 104),Z1775,Z1775⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,29,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z189,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z189,Z189⟩,⟨Z1102,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Z1102,Z1102⟩,⟨Z2006,(zp false [17,24] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2942,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨Z354,(R (zp true [7,19,59] [] 0 0 (by decide)) u84 84),Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2241 107),(zp false [29,33] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3320,(zp false [17,53,57] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R u28 Z579 28),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u93 Z1494 93),(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u16 16),(zp false [3,20,53] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [7,62] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z933 u84 84),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1838,(zp false [6,20] [40] 1 0 (by decide)),Z1838,Z1838⟩,⟨Z2681,(zp false [6,17,24] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [31,47] [32] 0 1 (by decide)) u32 32),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1129,(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1129,Z1129⟩,⟨Z2053,(zp false [17,57] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R Z2995 u126 126),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u28 Z1320 28),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [39,53] [40] 1 0 (by decide)) u104 104),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3380,(R (zp false [20,29,39] [] 0 0 (by decide)) u104 104),Z3380,Z3380⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u93 Z1516 93),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2505 49),(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z992,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),Z992,Z992⟩,⟨(R Z1886 u104 104),(zp false [9,18] [40] 1 0 (by decide)),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R Z2757 u56 56),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z286,(zp true [47,62] [32] 0 1 (by decide)),Z286,Z286⟩,⟨(R u24 Z1153 24),(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2176,(zp false [18,57] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z3052,(zp false [17,18,29] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z483,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z483,Z483⟩,⟨Z1352,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1352,Z1352⟩,⟨bk109.2.1.1.1.1,(zp false [3,5,17] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3464,(zp false [29,51,54] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R Z748 u16 16),(zp true [11,41,59] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1591,(zp false [3,17] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨Z2522,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z2522,Z2522⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [19,25] [32] 0 1 (by decide)) u84 84),Z141,Z141⟩,⟨Z1042,(R (R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1042,Z1042⟩,⟨Z1964,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1964,Z1964⟩,⟨(R u120 Z2821 120),(zp false [9,20,29] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z320,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z320,Z320⟩,⟨(R u24 Z1213 24),(zp true [21,41,47] [] 0 0 (by decide)),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨bk43.2.1.1.2.1.2,(zp false [20,54] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [17,24,33] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z512,(zp true [11,14,62] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R Z1411 u92 92),(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 20 3 (by decide))⟩,⟨⟨Z812,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨(R (R Z1674 u92 92) u128 128),(zp false [3,54] [40] 1 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.1.2.2.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 53 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 63 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z894,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z1780,(zp false [5,53] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨Z2648,(zp false [5,33,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z193 u84 84),(zp true [25,35] [32] 0 1 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1106 24),(R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2021,(zp false [17,30] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2970,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z2970,Z2970⟩⟩,⟨⟨(R u24 Z365 24),(zp true [7,21,26] [] 0 0 (by decide)),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u28 Z1308 28),(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨bk43.2.1.2.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3325,(zp false [18,29,30] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z596,(zp true [11,25,35] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R u93 Z1498 93),(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2484 u128 128),(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 29 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z957,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z957,Z957⟩,⟨Z1850,(zp false [6,29] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.2.1,(zp false [6,18,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z262,(zp true [35,37] [32] 0 1 (by decide)),Z262,Z262⟩,⟨Z1139,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1139,Z1139⟩,⟨Z2060,(zp false [18,29] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1324,(R (zp true [25,31,38] [] 0 0 (by decide)) u32 32),Z1324,Z1324⟩,⟨bk107.2.1.1.2.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3412,(zp false [20,29,57] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1536,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1536,Z1536⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u28 Z997 28),(zp true [14,35,59] [] 0 0 (by decide)),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨bk45.1.1.2.2.1,(zp false [9,24] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2764 120),(zp false [9,17,18] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z296,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),Z296,Z296⟩,⟨(R u24 Z1157 24),(zp true [21,25,37] [] 0 0 (by decide)),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2199,(zp false [20,29] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨(R u64 (R u28 Z3070 28) 64),(zp false [17,18,54] [] 0 0 (by decide)),(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩,⟨⟨Z489,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨(R Z1356 u92 92),(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 17 2 (by decide))⟩,⟨⟨Z753,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z753,Z753⟩,⟨(R u93 Z1602 93),(zp false [3,20] [46] 0 1 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk49.1.2.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u84 84) u126 126),Z161,Z161⟩,⟨(R Z1067 u29 29),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1979,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1979,Z1979⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(zp false [9,24,29] [] 0 0 (by decide)),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z331,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),Z331,Z331⟩,⟨(R (R (R u24 Z1225 24) u32 32) u56 56),(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R u24 Z1225 24) u32 32) u56 56),(R (R (R u24 Z1225 24) u32 32) u56 56)⟩,⟨bk107.1.2.2.2.1.2,(zp false [24,30] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3213 64),(zp false [17,24,54] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u28 Z1417 28),(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,17,24] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 23 1 (by decide))⟩,⟨⟨Z822,(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u87 87) u126 126),Z822,Z822⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,9] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u104 104),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 57 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z827 u78 78),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1742,(zp false [5,18] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,24,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z167,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z167,Z167⟩,⟨Z1095,(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),Z1095,Z1095⟩,⟨(R Z1990 u104 104),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2893,(zp false [9,24,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [7,19,26] [] 0 0 (by decide)) u84 84),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1276 u29 29),(R (zp true [22,25,59] [] 0 0 (by decide)) u87 87),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨bk107.1.2.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3258 u128 128),(zp false [17,29,53] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,21,37] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u28 Z1428 28),(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,18,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z907,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z907,Z907⟩,⟨bk107.1.1.2.1.2.2,(zp false [6,9] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2654 u56 56),(zp false [6,9,57] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u24 Z1111 24),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2043 u104 104),(zp false [17,51] [40] 1 0 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2982,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z2982,Z2982⟩⟩,⟨⟨Z380,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z380,Z380⟩,⟨Z1313,(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1313,Z1313⟩,⟨bk43.2.1.1.2.2.2,(zp false [30,33] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3357,(zp false [18,29,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1504 93),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R (R Z983 u84 84) u87 87),(zp true [14,25,59] [] 0 0 (by decide)),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1862,(zp false [6,53] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z271,(zp true [37,38] [32] 0 1 (by decide)),Z271,Z271⟩,⟨(R Z1144 u88 88),(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [18,39] [40] 1 0 (by decide)) u104 104),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z466,(R (zp true [7,31,62] [] 0 0 (by decide)) u32 32),Z466,Z466⟩,⟨Z1339,(zp true [25,35,62] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨bk45.1.2.1.2.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3451,(zp false [24,53,57] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨(R Z694 u16 16),(zp true [11,35,62] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1547 93),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk113.1.1.2.1.1,(zp false [5,9,57] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 39 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u24 Z1002 24),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [9,39] [40] 1 0 (by decide)) u104 104),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2785 u126 126),(zp false [9,17,33] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z302,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z302,Z302⟩,⟨Z1163,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1163,Z1163⟩,⟨Z2204,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),Z2204,Z2204⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [17,20,33] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z505,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z505,Z505⟩,⟨(R u28 Z1362 28),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨bk109.1.2.1.1.2,(zp false [3,9,17] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 18 1 (by decide))⟩,⟨⟨Z773,(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84),Z773,Z773⟩,⟨(R u93 Z1611 93),(zp false [3,33] [40] 1 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 48 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u62 62) u78 78) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1768,(zp false [5,29] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z178,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u87 87),Z178,Z178⟩,⟨(R u24 Z1099 24),(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1994,(zp false [17,18] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1286 93),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨bk107.1.2.1.2.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3270 64),(R (zp false [17,39,57] [] 0 0 (by decide)) u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u28 Z1437 28),(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,20,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 24 5 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [7,47] [32] 0 1 (by decide)),Z35,Z35⟩,⟨(R Z930 u84 84),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨bk107.1.1.2.2.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2666 120),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1126,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1126,Z1126⟩,⟨Z2048,(zp false [17,54] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2992,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2992,Z2992⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1317,(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),Z1317,Z1317⟩,⟨bk107.2.1.2.1.2.1,(zp false [33,53] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3375,(zp false [20,24,57] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R Z616 u92 92),(zp true [11,26,41] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1513 93),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z988 u87 87),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1883,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1883,Z1883⟩,⟨Z2731,(zp false [6,30,57] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z277,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z277,Z277⟩,⟨(R u24 Z1150 24),(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [18,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z477,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z477,Z477⟩,⟨Z1343,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1343,Z1343⟩,⟨bk109.1.2.2.2.2.2,(zp false [54,57] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3460,(zp false [29,33,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z724,(zp true [11,38,47] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1572,(zp false [3,9] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u28 (R u24 Z1007 24) 28),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u28 (R u24 Z1007 24) 28),(R u28 (R u24 Z1007 24) 28)⟩,⟨Z1956,(zp false [9,54] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 Z2816 120),(zp false [9,17,57] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z310,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z310,Z310⟩,⟨(R u24 Z1202 24),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [17,20,57] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z509,(zp true [11,14,35] [] 0 0 (by decide)),Z509,Z509⟩,⟨(R Z1408 u92 92),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,9,33] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨Z809,(R (R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u84 84) u126 126),Z809,Z809⟩,⟨Z1654,(zp false [3,51] [46] 0 1 (by decide)),Z1654,Z1654⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 51 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 62 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1777,(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),Z1777,Z1777⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1103,Z1103⟩,⟨Z2017,(zp false [17,24] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2946,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1299 93),(R (R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u62 62) u87 87) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R (zp false [29,39] [40] 1 0 (by decide)) u104 104),Z2242,Z2242⟩,⟨Z3321,(zp false [17,54,57] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1495 93),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2474,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),Z2474,Z2474⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z934,(zp true [14,21,26] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1841,(zp false [6,20] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z244,(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u62 62) u126 126),Z244,Z244⟩,⟨Z1130,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1130,Z1130⟩,⟨Z2054,(zp false [18,20] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨Z2996,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z2996,Z2996⟩⟩,⟨⟨Z406,(zp true [7,26,47] [] 0 0 (by decide)),Z406,Z406⟩,⟨(R u28 Z1321 28),(zp true [25,26,62] [] 0 0 (by decide)),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [39,54] [40] 1 0 (by decide)) u104 104),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3388,(zp false [20,29,51] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1517 93),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk113.1.1.1.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u28 (R u24 Z994 24) 28),(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),(R u28 (R u24 Z994 24) 28),(R u28 (R u24 Z994 24) 28)⟩,⟨Z1887,(zp false [9,18] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2758 u56 56) u62 62),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z289,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z289,Z289⟩,⟨(R u24 Z1154 24),(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2177,(zp false [18,57] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R u64 Z3063 64),(zp false [17,18,33] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z484,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z484,Z484⟩,⟨Z1353,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z1353,Z1353⟩,⟨bk109.1.2.2.1.2,(zp false [3,5,20] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3467,(zp false [29,53,57] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1592,(zp false [3,18] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),Z158,Z158⟩,⟨(R Z1063 u29 29),(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1965,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1965,Z1965⟩,⟨(R Z2839 u87 87),(zp false [9,20,30] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z323,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z323,Z323⟩,⟨(R (R u24 Z1222 24) u32 32),(zp true [21,41,59] [] 0 0 (by decide)),(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u43 Z2225 43),(zp false [20,57] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (zp false [17,24,39] [] 0 0 (by decide)) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1412,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z1412,Z1412⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 20 4 (by decide))⟩,⟨⟨Z813,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z813,Z813⟩,⟨(R (R Z1675 u88 88) u128 128),(zp false [3,54] [46] 0 1 (by decide)),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [7,11] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z898,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z898,Z898⟩,⟨Z1781,(zp false [5,54] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨(R Z2650 u56 56),(R (zp false [5,39,54] [] 0 0 (by decide)) u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z194,(zp true [25,37] [32] 0 1 (by decide)),Z194,Z194⟩,⟨(R u24 Z1107 24),(R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2022,(zp false [17,33] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R Z2971 u62 62),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z366,(zp true [7,21,38] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R u28 Z1309 28),(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨bk43.2.1.2.1.1,(zp false [29,53] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3326,(zp false [18,29,33] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z602,(zp true [11,25,37] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R u93 Z1499 93),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2485 u104 104) u128 128),(zp false [3,29,51] [] 0 0 (by decide)),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z958,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z958,Z958⟩,⟨Z1853,(zp false [6,30] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,18,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z263,(zp true [35,38] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1140,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1140,Z1140⟩,⟨Z2062,(zp false [18,29] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1325,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),Z1325,Z1325⟩,⟨bk107.2.2.1.1.1,(zp false [51,53] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3415,(zp false [20,30,53] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [11,35,41] [] 0 0 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1540 u29 29) u32 32),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u28 Z998 28),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨bk109.1.1.2.1.1,(zp false [9,29] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2770,(zp false [9,17,20] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1158 24),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2200,(zp false [20,29] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨(R u64 (R u28 Z3071 28) 64),(zp false [17,18,57] [] 0 0 (by decide)),(R u64 (R u28 Z3071 28) 64),(R u64 (R u28 Z3071 28) 64)⟩⟩,⟨⟨Z495,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z495,Z495⟩,⟨(R Z1357 u92 92),(R (zp true [26,31,47] [] 0 0 (by decide)) u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 17 3 (by decide))⟩,⟨⟨Z755,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z755,Z755⟩,⟨Z1604,(zp false [3,24] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.2.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z162,(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126),Z162,Z162⟩,⟨(R u93 Z1076 93),(R (R (zp true [19,22,41] [] 0 0 (by decide)) u84 84) u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1986,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1986,Z1986⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(zp false [9,24,30] [] 0 0 (by decide)),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z333,(zp true [7,14,59] [] 0 0 (by decide)),Z333,Z333⟩,⟨(R (R (R u24 Z1226 24) u32 32) u56 56),(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R u24 Z1226 24) u32 32) u56 56),(R (R (R u24 Z1226 24) u32 32) u56 56)⟩,⟨bk107.2.1.1.1.1,(zp false [24,33] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3218 64),(zp false [17,24,57] [] 0 0 (by decide)),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u28 Z1421 28),(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨bk109.2.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 23 2 (by decide))⟩,⟨⟨Z823,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z823,Z823⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,9] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2575,(zp false [5,20,51] [] 0 0 (by decide)),Z2575,Z2575⟩,(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z829 u78 78),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1754,(zp false [5,20] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.2.2.1,(zp false [5,24,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z172,(R (zp true [22,25] [32] 0 1 (by decide)) u87 87),Z172,Z172⟩,⟨(R u24 Z1096 24),(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1991 u104 104),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨bk49.2.2.2.1.1,(zp false [9,29,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z348,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u84 84),Z348,Z348⟩,⟨Z1278,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1278,Z1278⟩,⟨bk107.2.1.1.1.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3260 u128 128),(zp false [17,29,54] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,21,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u28 Z1429 28),(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,18,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z908,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z908,Z908⟩,⟨bk107.1.1.2.2.1.2,(zp false [6,9] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2659 120),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1112,(R (R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u62 62) u84 84) u126 126),Z1112,Z1112⟩,⟨(R Z2044 u104 104),(zp false [17,51] [46] 0 1 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2986,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z2986,Z2986⟩⟩,⟨⟨Z381,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z381,Z381⟩,⟨Z1314,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1314,Z1314⟩,⟨bk43.2.1.1.2.2.1,(zp false [30,57] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3359,(zp false [18,29,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z613,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z613,Z613⟩,⟨(R u93 Z1505 93),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨bk49.1.1.1.1.1,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1863,(zp false [6,54] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z272,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z272,Z272⟩,⟨(R Z1145 u88 88),(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [18,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u104 104),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z471,(zp true [7,35,41] [] 0 0 (by decide)),Z471,Z471⟩,⟨Z1340,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1340,Z1340⟩,⟨bk45.1.2.1.2.1,(zp false [53,54] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3452,(zp false [29,30,54] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨(R Z695 u16 16),(zp true [11,37,47] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1550 93),(zp false [3,5] [46] 0 1 (by decide)),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u28 Z1003 28),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1939,(zp false [9,51] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2787,(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z304,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z304,Z304⟩,⟨Z1164,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),Z1164,Z1164⟩,⟨Z2205,(R (zp false [20,39] [46] 0 1 (by decide)) u104 104),Z2205,Z2205⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [11,14,21] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u28 Z1365 28),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨bk109.2.1.2.1.1,(zp false [3,9,20] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨Z775,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z775,Z775⟩,⟨(R u93 Z1614 93),(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 51 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 7 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1769,(zp false [5,33] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z185,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z185,Z185⟩,⟨Z1100,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z1100,Z1100⟩,⟨(R Z1995 u104 104),(zp false [17,20] [40] 1 0 (by decide)),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,33,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1287 93),(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨bk107.1.2.1.2.2.1,(zp false [24,57] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(zp false [17,51,54] [] 0 0 (by decide)),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z559,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z559,Z559⟩,⟨(R (R u28 Z1439 28) u32 32),(R (zp true [31,41,47] [] 0 0 (by decide)) u32 32),(R (R u28 Z1439 28) u32 32),(R (R u28 Z1439 28) u32 32)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,20,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 27 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z931 u84 84),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1833,(zp false [6,18] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R u120 Z2671 120),(zp false [6,17,18] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1127,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1127,Z1127⟩,⟨Z2050,(zp false [17,54] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R Z2993 u126 126),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(zp true [7,25,47] [] 0 0 (by decide)),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u28 Z1318 28),(zp true [25,26,37] [] 0 0 (by decide)),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨bk107.2.1.2.2.1.1,(zp false [33,53] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3376,(zp false [20,29,30] [] 0 0 (by decide)),Z3376,Z3376⟩⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u93 Z1514 93),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u24 Z990 24),(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1884 u104 104),(zp false [9,17] [40] 1 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2734,(R (zp false [6,39,54] [] 0 0 (by decide)) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z283,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z283,Z283⟩,⟨(R u24 Z1151 24),(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2155,(zp false [18,54] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z478,(zp true [7,38,47] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1350,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1350,Z1350⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3462,(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z746 u16 16),(zp true [11,38,59] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1589,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1589,Z1589⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u24 Z1008 24),(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1959,(zp false [9,57] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨(R u120 Z2818 120),(zp false [9,18,29] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z315,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z315,Z315⟩,⟨(R u24 Z1204 24),(zp true [21,37,62] [] 0 0 (by decide)),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨bk43.1.2.2.1.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z510 u78 78),(zp true [11,14,59] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1409 u92 92),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 20 1 (by decide))⟩,⟨⟨Z810,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z810,Z810⟩,⟨(R (R Z1672 u88 88) u92 92),(zp false [3,53] [40] 1 0 (by decide)),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,18,20] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 51 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 63 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1778,(zp false [5,51] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨Z2626,(zp false [5,30,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1104,(R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1104,Z1104⟩,⟨Z2018,(zp false [17,29] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2962,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u24 Z359 24),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1304,(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1304,Z1304⟩,⟨bk43.2.1.2.1.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3322,(zp false [18,20,29] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z592,(zp true [11,25,26] [] 0 0 (by decide)),Z592,Z592⟩,⟨(R u93 Z1496 93),(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(zp false [3,24,57] [] 0 0 (by decide)),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [11,14] [16] 1 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z936,(zp true [14,21,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1844,(zp false [6,24] [40] 1 0 (by decide)),Z1844,Z1844⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,17,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z247,(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u62 62) u126 126),Z247,Z247⟩,⟨Z1131,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),Z1131,Z1131⟩,⟨Z2056,(zp false [18,20] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨(R Z2997 u126 126),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u28 Z1322 28),(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [39,54] [46] 0 1 (by decide)) u104 104),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3392,(zp false [20,29,53] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1518 93),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z87,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z87,Z87⟩,⟨(R u24 Z995 24),(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1888 u104 104),(zp false [9,20] [40] 1 0 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1155 24),(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2178,(zp false [20,24] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R u64 (R u28 Z3065 28) 64),(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩,⟨⟨Z485,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z485,Z485⟩,⟨(R Z1354 u92 92),(R (zp true [26,31,37] [] 0 0 (by decide)) u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk109.2.1.1.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨Z750,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1599 93),(zp false [3,18] [46] 0 1 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z159,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),Z159,Z159⟩,⟨(R Z1064 u29 29),(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u84 84) u87 87),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1975,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1975,Z1975⟩,⟨(R u120 Z2867 120),(zp false [9,20,53] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z328,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z328,Z328⟩,⟨(R (R (R u24 Z1223 24) u32 32) u56 56),(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R u24 Z1223 24) u32 32) u56 56),(R (R (R u24 Z1223 24) u32 32) u56 56)⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [17,24,51] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u28 Z1415 28),(R (zp true [31,35,47] [] 0 0 (by decide)) u32 32),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨bk45.2.1.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 20 5 (by decide))⟩,⟨⟨Z820,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u87 87),Z820,Z820⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp false [3,57] [40] 1 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.1.1.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 53 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [7,19] [16] 0 0 (by decide)) u84 84),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z904,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z904,Z904⟩,⟨Z1782,(zp false [5,54] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨(R Z2651 u56 56),(zp false [5,51,57] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [25,41] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u24 Z1108 24),(R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2035,(zp false [17,33] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨(R Z2972 u62 62),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u28 Z1310 28),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨bk43.2.1.2.2.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3328,(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z604,(zp true [11,25,38] [] 0 0 (by decide)),Z604,Z604⟩,⟨(R u93 Z1500 93),(zp true [35,38,59] [] 0 0 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R (R Z2486 u104 104) u128 128),(zp false [3,29,53] [] 0 0 (by decide)),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [11,25] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z959,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z959,Z959⟩,⟨Z1856,(zp false [6,33] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z267,(zp true [35,47] [32] 0 1 (by decide)),Z267,Z267⟩,⟨Z1141,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1141,Z1141⟩,⟨Z2064,(zp false [18,30] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z455,(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),Z455,Z455⟩,⟨Z1326,(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),Z1326,Z1326⟩,⟨bk45.1.2.2.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3417,(zp false [20,51,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z688,(zp true [11,35,47] [] 0 0 (by decide)),Z688,Z688⟩,⟨(R (R (R Z1541 u29 29) u32 32) u62 62),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1541 u29 29) u32 32) u62 62),(R (R (R Z1541 u29 29) u32 32) u62 62)⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z999,(zp true [14,37,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨bk109.1.1.2.2.1,(zp false [9,29] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2772 120),(zp false [9,17,24] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z298 u78 78),(zp true [7,11,41] [] 0 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1159,(zp true [21,26,35] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2201,(zp false [20,30] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z3080,(zp false [17,20,24] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z499,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z499,Z499⟩,⟨(R Z1359 u92 92),(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk109.1.2.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 17 4 (by decide))⟩,⟨⟨Z758,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),Z758,Z758⟩,⟨Z1605,(zp false [3,29] [40] 1 0 (by decide)),Z1605,Z1605⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),Z164,Z164⟩,⟨(R u93 Z1077 93),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1987,Z1987⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(zp false [9,24,33] [] 0 0 (by decide)),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z335,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z335,Z335⟩,⟨(R (R (R u24 Z1227 24) u32 32) u56 56),(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),(R (R (R u24 Z1227 24) u32 32) u56 56),(R (R (R u24 Z1227 24) u32 32) u56 56)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [24,39] [40] 1 0 (by decide)) u104 104),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3220 64),(zp false [17,29,33] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u28 Z1422 28),(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 23 3 (by decide))⟩,⟨⟨(R Z824 u78 78),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 8 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1755,(zp false [5,20] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z174,(R (zp true [22,26] [32] 0 0 (by decide)) u87 87),Z174,Z174⟩,⟨(R u24 Z1097 24),(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R Z1992 u104 104),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨bk113.2.2.2.1.2.2,(zp false [9,29,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1279 u29 29),(R (zp true [22,25,62] [] 0 0 (by decide)) u87 87),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨bk107.2.1.1.2.1.1,(zp false [24,54] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3261 u128 128),(zp false [17,29,57] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,21,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u28 Z1433 28),(R (zp true [31,38,47] [] 0 0 (by decide)) u32 32),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [7,35] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z926,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84),Z926,Z926⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2660 120),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1114,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1114,Z1114⟩,⟨(R Z2046 u104 104),(zp false [17,53] [40] 1 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2987,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2987,Z2987⟩⟩,⟨⟨Z384,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z384,Z384⟩,⟨Z1315,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1315,Z1315⟩,⟨bk43.2.2.1.1.1,(R (zp false [33,39] [40] 1 0 (by decide)) u104 104),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3372,(R (zp false [18,39,54] [] 0 0 (by decide)) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z614 u92 92),(zp true [11,26,35] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1506 93),(zp true [37,38,59] [] 0 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R (R Z985 u84 84) u87 87),(zp true [14,25,62] [] 0 0 (by decide)),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1873,(zp false [6,54] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z273,(zp true [37,62] [32] 0 1 (by decide)),Z273,Z273⟩,⟨(R Z1147 u88 88),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [18,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z472,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z472,Z472⟩,⟨Z1341,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1341,Z1341⟩,⟨bk45.2.1.1.2.2.2,(zp false [53,57] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3454,(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z696,(zp true [11,37,59] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1556,(zp false [3,6] [40] 1 0 (by decide)),Z1556,Z1556⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u28 Z1004 28),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1943,(zp false [9,53] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2807,(zp false [9,17,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z308,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z308,Z308⟩,⟨Z1166,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1166,Z1166⟩,⟨Z2206,(zp false [20,51] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨(R Z3102 u92 92),(zp false [17,20,51] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,14,25] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1397,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1397,Z1397⟩,⟨(R u109 Z2328 109),(zp false [3,9,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 18 4 (by decide))⟩,⟨⟨Z776,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z776,Z776⟩,⟨Z1617,(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),Z1617,Z1617⟩,⟨bk113.1.2.2.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 51 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 62 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1774,(zp false [5,33] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,29,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z188 u84 84),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1101,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Z1101,Z1101⟩,⟨Z1996,(zp false [17,20] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z353,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z353,Z353⟩,⟨(R u93 Z1292 93),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk107.2.1.1.2.1.2,(zp false [29,30] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3318,(zp false [17,51,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z565,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z565,Z565⟩,⟨(R u93 Z1493 93),(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),Z2435,Z2435⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z932 u84 84),(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,(zp false [6,18] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨(R Z2678 u84 84),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1128,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1128,Z1128⟩,⟨Z2051,(zp false [17,57] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2994 u126 126),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u28 Z1319 28),(zp true [25,26,41] [] 0 0 (by decide)),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨bk107.2.1.2.1.1,(R (zp false [39,51] [40] 1 0 (by decide)) u104 104),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3378,(zp false [20,29,33] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z618,(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),Z618,Z618⟩,⟨(R u93 Z1515 93),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk49.1.2.1.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u28 Z991 28),(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1885 u104 104),(zp false [9,17] [46] 0 1 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z285,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z285,Z285⟩,⟨(R u24 Z1152 24),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2175,(zp false [18,54] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z3047,(zp false [17,18,24] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z480,(zp true [7,38,59] [] 0 0 (by decide)),Z480,Z480⟩,⟨Z1351,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1351,Z1351⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3463,(R (zp false [29,39,53] [] 0 0 (by decide)) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1590,(zp false [3,17] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨(R u113 Z2521 113),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u28 Z1009 28),(R (zp true [19,21,59] [] 0 0 (by decide)) u84 84),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1962,(zp false [9,57] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2819 120),(zp false [9,18,33] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z318,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z318,Z318⟩,⟨(R u24 Z1207 24),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨bk43.1.2.1.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1410 u92 92),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 20 2 (by decide))⟩,⟨⟨Z811,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(zp false [3,53] [46] 0 1 (by decide)),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 53 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 63 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z883,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z883,Z883⟩,⟨Z1779,(zp false [5,53] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨Z2628,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R Z192 u84 84),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1105,Z1105⟩,⟨Z2020,(zp false [17,29] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R Z2968 u62 62),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u24 Z363 24),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1307,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1307,Z1307⟩,⟨bk43.2.1.2.1.2.1,(zp false [29,51] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3324,(zp false [18,24,29] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z593,(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),Z593,Z593⟩,⟨(R u93 Z1497 93),(R (zp true [31,59,62] [] 0 0 (by decide)) u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2483 u104 104),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [11,14] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z941,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z941,Z941⟩,⟨Z1849,(zp false [6,29] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z261,(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),Z261,Z261⟩,⟨Z1138,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1138,Z1138⟩,⟨Z2058,(zp false [18,24] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨(R Z2998 u126 126),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,26,62] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u28 Z1323 28),(R (zp true [25,31,37] [] 0 0 (by decide)) u32 32),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [39,57] [40] 1 0 (by decide)) u104 104),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3399,(zp false [20,29,54] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1519,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1519,Z1519⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z88,Z88⟩,⟨(R u24 Z996 24),(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1889 u104 104),(zp false [9,20] [46] 0 1 (by decide)),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2763 120),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1156 24),(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2197,(zp false [20,24] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨(R u28 Z3067 28),(zp false [17,18,51] [] 0 0 (by decide)),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z488,(zp true [7,47,62] [] 0 0 (by decide)),Z488,Z488⟩,⟨(R Z1355 u92 92),(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,5,33] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 17 1 (by decide))⟩,⟨⟨Z752,(zp true [11,47,62] [] 0 0 (by decide)),Z752,Z752⟩,⟨(R u93 Z1601 93),(zp false [3,20] [40] 1 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z160,Z160⟩,⟨Z1065,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),Z1065,Z1065⟩,⟨Z1976,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1976,Z1976⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(zp false [9,20,57] [] 0 0 (by decide)),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z330,(zp true [7,14,26] [] 0 0 (by decide)),Z330,Z330⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨bk107.1.2.2.2.2.2,(zp false [24,29] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3211,(zp false [17,24,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u84 84),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u28 Z1416 28),(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨bk109.2.2.1.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 23 0 (by decide))⟩,⟨⟨Z821,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z821,Z821⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(zp false [5,6] [46] 0 1 (by decide)),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,20,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 53 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [7,19] [32] 0 0 (by decide)) u84 84),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z905,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z905,Z905⟩,⟨Z1784,(zp false [5,57] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨Z2652,(zp false [5,53,57] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u24 Z1109 24),(R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2038,(R (zp false [17,39] [40] 1 0 (by decide)) u104 104),Z2038,Z2038⟩,⟨Z2975,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u24 Z372 24),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u28 Z1311 28),(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨bk43.2.1.2.2.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3351,(zp false [18,29,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z606,(zp true [11,25,41] [] 0 0 (by decide)),Z606,Z606⟩,⟨(R u93 Z1501 93),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u32 32),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z960,(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z960,Z960⟩,⟨Z1858,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),Z1858,Z1858⟩,⟨bk113.2.2.1.1.1,(zp false [6,24,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z268,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z268,Z268⟩,⟨(R Z1142 u88 88),(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2067,(zp false [18,30] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z459,(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),Z459,Z459⟩,⟨Z1327,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),Z1327,Z1327⟩,⟨bk45.1.2.2.1.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3433,(zp false [20,53,57] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R Z692 u16 16),(zp true [11,35,59] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1545 u32 32) u62 62),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨bk113.1.1.2.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u28 (R u24 Z1000 24) 28),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 (R u24 Z1000 24) 28),(R u28 (R u24 Z1000 24) 28)⟩,⟨bk109.1.1.2.1.2,(zp false [9,30] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2773 120),(zp false [9,17,29] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z299 u78 78),(zp true [7,11,59] [] 0 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1160,(zp true [21,26,38] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2202,(zp false [20,33] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z3092,(zp false [17,20,29] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z500,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z500,Z500⟩,⟨Z1360,(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u62 62) u126 126),Z1360,Z1360⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨Z767,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z767,Z767⟩,⟨Z1608,(zp false [3,29] [46] 0 1 (by decide)),Z1608,Z1608⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [21,47] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R u93 Z1088 93),(R (R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u84 84) u87 87) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1988,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1988,Z1988⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z341,(zp true [7,14,62] [] 0 0 (by decide)),Z341,Z341⟩,⟨Z1254,(R (zp true [22,25,35] [] 0 0 (by decide)) u87 87),Z1254,Z1254⟩,⟨bk107.1.2.2.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3237,(R (zp false [17,29,39] [] 0 0 (by decide)) u104 104),Z3237,Z3237⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u28 Z1423 28),(R (zp true [31,37,47] [] 0 0 (by decide)) u32 32),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,17,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 23 4 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,17] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,20,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 57 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
