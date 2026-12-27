import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s27605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 26941189316623) (lf 13422362670) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 1153024868229808142) (lf 1663051) (lf 1663051)) (lf 62129722662989)) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 34638441930791) (lf 138551351017536) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 1071971071530221604) (lf 1744981) (lf 1744981)) (lf 141303419347153)) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 1126003273486450858) (lf 140751649685542) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6510321741) (lf 936856486981173304) (lf 6510321741) (lf 6510321741)) (lf 141303956283625)) (node (node (lf 10847144912192639614982) (lf 109961363914776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602263833815416992) (lf 936856483759947784) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16443580645) (lf 3293443))) (node (node (node (lf 1597575) (lf 3457359) (lf 1597575) (lf 1597575)) (node (lf 62126769446959) (lf 7822257256844736544822) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871749) (lf 1153051256911921172) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590573)) (node (node (lf 9961593105863866925062) (lf 878307490654584856) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505322663) (lf 136353133035596) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 1153052357631524902) (lf 974871) (lf 974871)) (lf 16443662515)) (node (node (lf 7969822190145161560200) (lf 13691543628) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091067) (lf 140751649767472) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 8781713131959281877052) (lf 778319) (lf 778319)) (lf 16980599019)) (node (node (lf 12416589989) (lf 138548666662936) (lf 12416589989) (lf 12416589989)) (node (lf 125907840344261) (lf 792714901499052044) (lf 125907840344261) (lf 125907840344261)) (lf 6912794663) (lf 3178773))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 9150539923744552026166) (lf 16308953267) (lf 16308953267)) (node (lf 131405666967755) (lf 1071957877122252856) (lf 131405666967755) (lf 131405666967755)) (lf 13503521126143666798638)) (node (node (lf 945853788350218387) (lf 1597612) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12416639129) (lf 136354475212896) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 8560118009296671146032) (lf 8120901717) (lf 8120901717)) (lf 139104933028083)) (node (node (lf 1319065) (lf 1117024662070427760) (lf 1319065) (lf 1319065)) (node (lf 1432179870104207406) (lf 140753059340392) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 876647) (lf 9003056050843736145988) (lf 876647) (lf 876647)) (lf 139105067245805)) (node (node (lf 58827831894059) (lf 12483657786) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503777927) (lf 140749836845068) (lf 15503777927) (lf 15503777927)) (lf 13282160193960349040712) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 12685090965) (lf 123157785346106) (lf 12685090965) (lf 12685090965)) (node (lf 132506252353743) (lf 140753058922600) (lf 132506252353743) (lf 132506252353743)) (lf 1657386792662171752)) (node (node (lf 1220741) (lf 1116999922454822970) (lf 1220741) (lf 1220741)) (node (lf 33539064487979) (lf 127557509644300) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 9003074054247129382960) (lf 14564270233) (lf 14564270233)) (lf 16712130803)) (node (node (lf 160531180961796) (lf 927825091356901400) (lf 160531180961796) (lf 160531180961796)) (node (lf 106115691421873) (lf 7231862342004387381256) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925283) (lf 1153055660998295662) (lf 1925283) (lf 1925283)) (lf 141303956250817)) (node (node (lf 103915460059301) (lf 16644407416) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614601) (lf 114359947870222) (lf 114912455614601) (lf 114912455614601)) (lf 9150666052579048063176) (lf 3178809)))) (node (node (node (node (lf 548871) (lf 3293509) (lf 548871) (lf 548871)) (node (lf 61026184060943) (lf 1117009263874179118) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 1153029266276384782) (lf 13758980235) (lf 13758980235)) (lf 13429734148749317144652)) (node (node (lf 2885804043) (lf 3506553) (lf 2885804043) (lf 2885804043)) (node (lf 93696104730989123407855638) (lf 116561655005256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 1153052357497307172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419314353)) (node (node (lf 48932092846101) (lf 954873085252239432) (lf 48932092846101) (lf 48932092846101)) (node (lf 1423205656265465914) (lf 950362886877184042) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8389369933) (lf 1153051259327840312) (lf 8389369933) (lf 8389369933)) (lf 141303956185273)) (node (node (lf 15503515783) (lf 9298086838244058185752) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 1044949471886901256) (lf 1614019) (lf 1614019)) (lf 15906676933) (lf 3547567))) (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 12953460909) (lf 7822284278442500816950) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629957) (lf 114360350670886) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007368016167084)) (node (node (lf 1006739465) (lf 1008913529116033048) (lf 1006739465) (lf 1006739465)) (node (lf 9076626847213796245654) (lf 9298167932724164952142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 1153022671085568042) (lf 2023641) (lf 2023641)) (lf 9224480056519836713138)) (node (node (lf 14765260948) (lf 1008922877850550356) (lf 14765260948) (lf 14765260948)) (node (lf 12953559213) (lf 140751649833016) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 936856487383826494) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1135045111048913082)) (node (node (lf 15637880997) (lf 131952938975278) (lf 15637880997) (lf 15637880997)) (node (lf 8412634141899923931268) (lf 17181179916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257831) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 8929061901273685835922) (lf 9298167919530025418806) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 113813078204559) (lf 140750106132540) (lf 113813078204559) (lf 113813078204559)) (lf 132507192058063)) (node (node (lf 1243006692703223812) (lf 878304194132918326) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1581241) (lf 138555109113976) (lf 1581241) (lf 1581241)) (node (lf 6510288921) (lf 8707709976285125509168) (lf 6510288921) (lf 6510288921)) (lf 139104933028069)) (node (node (lf 12953329817) (lf 16107724912) (lf 12953329817) (lf 12953329817)) (node (lf 12819325111) (lf 882780298318807048) (lf 12819325111) (lf 12819325111)) (node (lf 106994141370981130044981282) (lf 1062977069367787624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445872513900345131196)) (node (node (lf 10994736881380117200906) (lf 1008918478260535372) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 40136939708425) (lf 114361960480780) (lf 40136939708425) (lf 40136939708425)) (lf 16175145191) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 16443187349) (lf 9150485886046581620800) (lf 16443187349) (lf 16443187349)) (node (lf 132506252353737) (lf 140753864228980) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241)) (node (node (lf 1677910023) (lf 13087752250) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232299) (lf 950352989393338382) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007709) (lf 8707709977384637136946) (lf 1007709) (lf 1007709)) (lf 16577781943)) (node (node (lf 1315106069256880132) (lf 10200924184) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197744817) (lf 936842190108573704) (lf 141300197744817) (lf 141300197744817)) (lf 1876069) (lf 1157563659344281792)) (node (node (lf 130304812916909) (lf 1008906378532012078) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906181) (lf 936839991487938574) (lf 128107668906181) (lf 128107668906181)) (lf 7449960491) (lf 3195197)))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 61027123585067) (lf 1135030259721961518) (lf 61027123585067) (lf 61027123585067)) (node (lf 1679437) (lf 1153051256509267982) (lf 1679437) (lf 1679437)) (lf 139104127639725)) (node (node (lf 111062084075659) (lf 3391869) (lf 111062084075659) (lf 111062084075659)) (node (lf 101717107957927) (lf 136352864600136) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 1153019372282200102) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8892402629997261095088)) (node (node (lf 10330573028832560988168) (lf 1135017070347386952) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115557187757) (lf 1044951123436044330) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843421) (lf 1153025970828460092) (lf 1843421) (lf 1843421)) (lf 9445854497302812229816)) (node (node (lf 11208532105) (lf 9298113859841822457880) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 140751448113160) (lf 46734412161093) (lf 46734412161093)) (lf 15369543845) (lf 3178765))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 131954281685164) (lf 105565330604086) (lf 131954281685164) (lf 131954281685164)) (node (lf 1062970472298815690) (lf 140748898172970) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 9298240007367613317292)) (node (node (lf 149536802717708) (lf 10939990040) (lf 149536802717708) (lf 149536802717708)) (node (lf 66524816023607) (lf 9298167936022699835476) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728663) (lf 1153029268155433002) (lf 1728663) (lf 1728663)) (lf 68727597867109)) (node (node (lf 10805764239) (lf 1135023667417153620) (lf 10805764239) (lf 10805764239)) (node (lf 16980091053) (lf 140750105501756) (lf 16980091053) (lf 16980091053)) (node (lf 141302345441441) (lf 140751448555582) (lf 141302345441441) (lf 141302345441441)) (lf 14020088513050675347548)) (node (node (lf 15637815433) (lf 1008906383632629814) (lf 15637815433) (lf 15637815433)) (node (lf 5302198343) (lf 140748628738060) (lf 5302198343) (lf 5302198343)) (lf 15503777959) (lf 3178789))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 16443187379) (lf 138550679928886) (lf 16443187379) (lf 16443187379)) (node (lf 1071971074416656526) (lf 140750643003460) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 131957436268750)) (node (node (lf 117108257235091) (lf 1008906383028650038) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622809) (lf 114358336774152) (lf 16711622809) (lf 16711622809)) (node (lf 15101272277) (lf 936856486444302384) (lf 15101272277) (lf 15101272277)) (lf 16712114389)) (node (node (lf 319523) (lf 819749700382408728) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 1152999579059339272) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 140753327751276) (lf 1876163) (lf 1876163)) (lf 9445872510601273245884)) (node (node (lf 837764100167843978) (lf 1080980470345105492) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12101532535098123534404) (lf 130855843250188) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16175145189) (lf 3211569))) (node (node (node (lf 1677795333) (lf 3457393) (lf 1677795333) (lf 1677795333)) (node (lf 846777896962130068) (lf 113262583201856) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1080987069898670280) (lf 936845490522554404) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419363561)) (node (node (lf 1253527) (lf 1008911880586788928) (lf 1253527) (lf 1253527)) (node (lf 103916399648939) (lf 140751649488910) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810635) (lf 140751448457266) (lf 1810635) (lf 1810635)) (lf 13872496543863466164312)) (node (node (lf 1876133) (lf 7822257240352062128152) (lf 1876133) (lf 1876133)) (node (lf 106115557105825) (lf 936846588155150344) (lf 106115557105825) (lf 106115557105825)) (lf 7047258149) (lf 9482761497348356702400)) (node (node (lf 1062952877965025450) (lf 1116994970222805038) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 119311039013001) (lf 936845489046159374) (lf 119311039013001) (lf 119311039013001)) (lf 15906726059) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 16643981358) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 7231862348601457147924) (lf 59928551661581) (lf 59928551661581)) (lf 132507057823917)) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 105015642841239) (lf 9150593979034708475980) (lf 105015642841239) (lf 105015642841239)) (node (lf 974937) (lf 936856485773213734) (lf 974937) (lf 974937)) (lf 1990771)) (node (node (lf 7969714099905612644488) (lf 1080976073842098252) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1548475) (lf 140748897542186) (lf 1548475) (lf 1548475)) (node (lf 16980353229) (lf 1062963873886076988) (lf 16980353229) (lf 16980353229)) (lf 2056315)) (node (node (lf 15637815463) (lf 123155503644696) (lf 15637815463) (lf 15637815463)) (node (lf 97926681079912863791333380) (lf 1153055654153191432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274567) (lf 3162383))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 11289920813158002606098) (lf 9298077847537477845046) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12322920488879339946054) (lf 1071953479075741744) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 62129856700463)) (node (node (lf 3422724115) (lf 123158389948512) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058732695606) (lf 136353669906516) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1108004269683425430) (lf 1153052357899960362) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 13724936103172250681444)) (node (node (lf 10738647182) (lf 1117015865977405536) (lf 10738647182) (lf 10738647182)) (node (lf 35738356244535) (lf 140751649882174) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214430691488) (lf 1153055657777070142) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 14020088509751603462204)) (node (node (lf 1044931881714614408) (lf 900822191598796858) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503794375) (lf 114361020841996) (lf 15503794375) (lf 15503794375)) (lf 66528037642341) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 12013838485) (lf 9298086856935755857978) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573325) (lf 134154378543220) (lf 123709085573325) (lf 123709085573325)) (lf 62129856946281)) (node (node (lf 1253525) (lf 918836589504331834) (lf 1253525) (lf 1253525)) (node (lf 34638710399027) (lf 1062965519663857672) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272265) (lf 1071971072335527984) (lf 15101272265) (lf 15101272265)) (lf 9298276040563618513108)) (node (node (lf 1368227) (lf 11543969816) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 828750301493657608) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 1153052362060709992) (lf 1892547) (lf 1892547)) (lf 141304224686305)) (node (node (lf 1053944578863022218) (lf 1080987067414872160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455614661) (lf 140753461166092) (lf 114912455614661) (lf 114912455614661)) (lf 136905372803273) (lf 3227955))) (node (node (node (lf 13490004103) (lf 3178869) (lf 13490004103) (lf 13490004103)) (node (lf 1098981675520786580) (lf 9150593972437638709312) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1745107) (lf 8707709969688055742500) (lf 1745107) (lf 1745107)) (lf 132507191877809)) (node (node (lf 12282159251) (lf 1116998268757762112) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 950352990869733412) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 8707709980683172020280) (lf 2056395) (lf 2056395)) (lf 13872496542763149099064)) (node (node (lf 56628540203047) (lf 7822284261949826400280) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197630113) (lf 8707709954294892953608) (lf 141300197630113) (lf 141300197630113)) (lf 7852564549) (lf 3219847)) (node (node (lf 34637904994347) (lf 1008911876090232878) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560226109437932765320) (lf 936849887092736014) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846250155) (lf 3473729))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 61026184060967) (lf 1117004865827602478) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 936853185627668494) (lf 5302231115) (lf 5302231115)) (lf 68727060930637)) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 112163608428616) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 140751448342564) (lf 64327135043605) (lf 64327135043605)) (lf 141303419347121)) (node (node (lf 31337759301653) (lf 12885450816) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 950356289807319082) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1153029269094957112) (lf 8389402717) (lf 8389402717)) (lf 141303956283609)) (node (node (lf 88859811120685952352403462) (lf 8265060162915189489688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 8707745983091911983112) (lf 1597507) (lf 1597507)) (lf 15638241477) (lf 3350935))) (node (node (node (lf 1204363) (lf 3490127) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 9297996782744185028662) (lf 7583703087) (lf 7583703087)) (node (lf 121510062301381) (lf 114360216453156) (lf 121510062301381) (lf 121510062301381)) (lf 130307497500845)) (node (node (lf 13892706443) (lf 954852741401444376) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 138552156323916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038938879508502) (lf 1153055656166457382) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846348531)) (node (node (lf 12684894357) (lf 13690830915) (lf 12684894357) (lf 12684894357)) (node (lf 12953559213) (lf 140749300293680) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1153051259596275772) (lf 1843297) (lf 1843297)) (lf 16980598971)) (node (node (lf 11879620745) (lf 100067101294638) (lf 11879620745) (lf 11879620745)) (node (lf 125907571875973) (lf 882786895388639244) (lf 125907571875973) (lf 125907571875973)) (lf 16040927463) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 9298113876334496874550) (lf 12550824083) (lf 12550824083)) (node (lf 114912858300559) (lf 140749837697080) (lf 114912858300559) (lf 114912858300559)) (lf 13503521126143398363182)) (node (node (lf 1220629) (lf 107215269134382) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 138553498501216) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1153022671488221232) (lf 5973385241) (lf 5973385241)) (lf 16712114419)) (node (node (lf 1581217) (lf 1135039058432458864) (lf 1581217) (lf 1581217)) (node (lf 106115691405495) (lf 140753327775852) (lf 106115691405495) (lf 106115691405495)) (node (lf 942183) (lf 1153049061109858372) (lf 942183) (lf 942183)) (lf 141304224719085)) (node (node (lf 10994520702000933650442) (lf 1080969475228827712) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8486430125394151096454) (lf 114361826246668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282196222757368004680) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 16443220153) (lf 131953878499386) (lf 16443220153) (lf 16443220153)) (node (lf 123709085556937) (lf 1071986464424575084) (lf 123709085556937) (lf 123709085556937)) (lf 1657386792662171696)) (node (node (lf 1745045) (lf 1135009371618508858) (lf 1745045) (lf 1745045)) (node (lf 33539064487963) (lf 129756532932620) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 1153051258790969392) (lf 16711884953) (lf 16711884953)) (lf 16712130791)) (node (node (lf 160535408844834) (lf 954846689523777560) (lf 160535408844834) (lf 160535408844834)) (node (lf 141300197744829) (lf 936838891573641224) (lf 141300197744829) (lf 141300197744829)) (lf 1990851) (lf 141303956119745)) (node (node (lf 130303739125925) (lf 16912842876) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013061) (lf 1071944681774759950) (lf 119311039013061) (lf 119311039013061)) (lf 1925227) (lf 3211577)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 34637770743847) (lf 1135023662652096558) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772278987) (lf 1071971070053826574) (lf 15772278987) (lf 15772278987)) (lf 13429788191944845590604)) (node (node (lf 11476787339) (lf 3539321) (lf 11476787339) (lf 11476787339)) (node (lf 93696104703966975552176150) (lf 9150593976835685220424) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 1153055656032239652) (lf 134704738771141) (lf 134704738771141)) (lf 132506789224625)) (node (node (lf 10330428896601853558792) (lf 1008916280780783688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 173731159187514) (lf 950363986388828202) (lf 173731159187514) (lf 173731159187514)) (node (lf 15101305045) (lf 1153052358839484472) (lf 15101305045) (lf 15101305045)) (lf 141303956054201)) (node (node (lf 1035927981061849222) (lf 113259898847256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 1062963870396416008) (lf 1630403) (lf 1630403)) (lf 15906676901) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174686381) (lf 8265006136212335362102) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 1071947981517602854) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8855504637150434525356)) (node (node (lf 3288457229) (lf 1116999920173121560) (lf 3288457229) (lf 3288457229)) (node (lf 9076653869361651826838) (lf 123159127523406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 1153024870108856362) (lf 1777815) (lf 1777815)) (lf 2007157)) (node (node (lf 120958896832660) (lf 1080980469741125716) (lf 120958896832660) (lf 120958896832660)) (node (lf 139101174472877) (lf 140749837164600) (lf 139101174472877) (lf 139101174472877)) (node (lf 193520556818524) (lf 1153029269497610302) (lf 193520556818524) (lf 193520556818524)) (lf 2072701)) (node (node (lf 15637717129) (lf 136350985551918) (lf 15637717129) (lf 15637717129)) (node (lf 8412670170696942895236) (lf 882795691481792524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577847527) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 12685090995) (lf 123157516910646) (lf 12685090995) (lf 12685090995)) (node (lf 131405532684431) (lf 114361961283646) (lf 131405532684431) (lf 131405532684431)) (lf 1080995317913796814)) (node (node (lf 1243039678052057092) (lf 878307492667850806) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711688377) (lf 116009886015530) (lf 16711688377) (lf 16711688377)) (node (lf 8120901705) (lf 1153024870511509552) (lf 8120901705) (lf 8120901705)) (lf 139104933028053)) (node (node (lf 15100813465) (lf 1135043458626453624) (lf 15100813465) (lf 15100813465)) (node (lf 105565935583414) (lf 114358336192520) (lf 105565935583414) (lf 105565935583414)) (node (lf 1892581) (lf 1071984268622545000) (lf 1892581) (lf 1892581)) (lf 9445872513900345000124)) (node (node (lf 102815948431499) (lf 13691617356) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 140750239547404) (lf 57729259986953) (lf 57729259986953)) (lf 136904835915977) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684927125) (lf 109964048269376) (lf 12684927125) (lf 12684927125)) (node (lf 1008921229322191048) (lf 1153012775078117412) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303419363565)) (node (node (lf 3691192343) (lf 900827140743299136) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 1044951121556996110) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 1153024870645727282) (lf 1007691) (lf 1007691)) (lf 1117028513516142774)) (node (node (lf 1417381) (lf 7822239225953552613400) (lf 1417381) (lf 1417381)) (node (lf 141300197744801) (lf 1153014972222357512) (lf 141300197744801) (lf 141300197744801)) (lf 7315726437) (lf 1157563659344150720)) (node (node (lf 846773498580123812) (lf 12214255662) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119310502109321) (lf 1153012773601722382) (lf 119310502109321) (lf 119310502109321)) (lf 16040960235) (lf 3244349)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 61026049810447) (lf 15033172014) (lf 61026049810447) (lf 61026049810447)) (node (lf 42336231399437) (lf 1153052356020912142) (lf 42336231399437) (lf 42336231399437)) (lf 130307900154029)) (node (node (lf 5167489035) (lf 3416479) (lf 5167489035) (lf 5167489035)) (node (lf 135802102669491) (lf 138551887888456) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 8707709970787567370278) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445818464107209818288)) (node (node (lf 10330573028832560971784) (lf 13423108168) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559227) (lf 1062965521945559082) (lf 12953559227) (lf 12953559227)) (node (lf 14832804045) (lf 936856487249608764) (lf 14832804045) (lf 14832804045)) (lf 9187586568371679461560)) (node (node (lf 15637733541) (lf 116558433779736) (lf 15637733541) (lf 15637733541)) (node (lf 55530505183301) (lf 1153049057083326472) (lf 55530505183301) (lf 55530505183301)) (lf 9003074085041038983332) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 8265042165009354391606) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464516) (lf 114361021759536) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1957999)) (node (node (lf 149536802717704) (lf 10201096216) (lf 149536802717704) (lf 149536802717704)) (node (lf 66524279136281) (lf 123159530176596) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023623) (lf 1044949474168602666) (lf 2023623) (lf 2023623)) (lf 68727597867093)) (node (node (lf 12819112087) (lf 14228414548) (lf 12819112087) (lf 12819112087)) (node (lf 2072765) (lf 140751649865788) (lf 2072765) (lf 2072765)) (node (lf 141302345375905) (lf 1153049060707205182) (lf 141302345375905) (lf 141302345375905)) (lf 14020088513050675347516)) (node (node (lf 15637880969) (lf 1116992774689718326) (lf 15637880969) (lf 15637880969)) (node (lf 4899528711) (lf 114360618139660) (lf 4899528711) (lf 4899528711)) (lf 9076870068535266164902) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 12685041829) (lf 105565599039546) (lf 12685041829) (lf 12685041829)) (node (lf 1071971074416623758) (lf 127557308776552) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 131957436235982)) (node (node (lf 1220755) (lf 13087719478) (lf 1220755) (lf 1220755)) (node (lf 16711688377) (lf 116012436488200) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 1153029268558086192) (lf 14564368585) (lf 14564368585)) (lf 139104664461525)) (node (node (lf 352291) (lf 1008900884732313624) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 936830095480487944) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876131) (lf 140753461969006) (lf 1876131) (lf 1876131)) (lf 141304224751857)) (node (node (lf 1053944578930204834) (lf 1117009267364134996) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12101460469257547055112) (lf 17181573132) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 136904835899593) (lf 3244337))) (node (node (node (lf 4899151881) (lf 3482023) (lf 4899151881) (lf 4899151881)) (node (lf 1098981675520901284) (lf 8265096213702441074752) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1080987069898653896) (lf 1153018272636338212) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507192074417)) (node (node (lf 10268893319) (lf 1008913531800387648) (lf 10268893319) (lf 10268893319)) (node (lf 105015911276715) (lf 950352989795991572) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 1153051258925187122) (lf 2056413) (lf 2056413)) (lf 13872496543863466164280)) (node (node (lf 11611185285) (lf 8264979098121896673304) (lf 11611185285) (lf 11611185285)) (node (lf 141300197728433) (lf 1153019370268934152) (lf 141300197728433) (lf 141300197728433)) (lf 7852630117) (lf 3162371)) (node (node (lf 1062952877763674276) (lf 12482723886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035209) (lf 8707655914397899292686) (lf 128107132035209) (lf 128107132035209)) (lf 16846282987) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122137102) (lf 16912449582) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285601153092) (lf 1153011674492731412) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104396091597)) (node (node (lf 3154239499) (lf 3383707) (lf 3154239499) (lf 3154239499)) (node (lf 135802505322675) (lf 9298167931624653324364) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 1071971071664439334) (lf 729111) (lf 729111)) (lf 7852679219)) (node (node (lf 7969822190145161576596) (lf 1117004870861127756) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 140751649718314) (lf 16980091067) (lf 16980091067)) (node (lf 1810637) (lf 140751448539196) (lf 1810637) (lf 1810637)) (lf 8389615731)) (node (node (lf 12416508041) (lf 131951596797976) (lf 12416508041) (lf 12416508041)) (node (lf 97926681115941660810297348) (lf 114358738862092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047274535) (lf 3375377))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 11289920815357025861650) (lf 112162400469046) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12322848423038629232654) (lf 1098975076840013872) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 13503521126143666995278)) (node (node (lf 3422740499) (lf 131952938975299) (lf 3422740499) (lf 3422740499)) (node (lf 1405189058262908952) (lf 138552693194836) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1777753) (lf 1153055656434892842) (lf 1777753) (lf 1777753)) (lf 13724918087124272316500)) (node (node (lf 12751995030) (lf 1135030264486920288) (lf 12751995030) (lf 12751995030)) (node (lf 35738356244527) (lf 140751649931332) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214430625952) (lf 1044949475913433156) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224768245)) (node (node (lf 1044936279761125512) (lf 954865387127341114) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490512007) (lf 140749299908620) (lf 13490512007) (lf 13490512007)) (lf 62129454227529) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 16443138213) (lf 113262180548666) (lf 16443138213) (lf 16443138213)) (node (lf 132505178595533) (lf 17181573280) (lf 132505178595533) (lf 132505178595533)) (lf 62129856946225)) (node (node (lf 14295441557) (lf 954870335869190202) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399019) (lf 1071972718918615048) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711950553) (lf 1098992670099800112) (lf 16711950553) (lf 16711950553)) (lf 2023543)) (node (node (lf 1400995) (lf 819738698689396760) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 882793497022201864) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 1153055660595642472) (lf 1892515) (lf 1892515)) (lf 141304224686273)) (node (node (lf 97318390292645) (lf 1117015864433901664) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 140753863868428) (lf 128106595147973) (lf 128106595147973)) (lf 16712081641) (lf 3277107))) (node (node (node (lf 13490004101) (lf 3195253) (lf 13490004101) (lf 13490004101)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 1153024869706203172) (lf 1728707) (lf 1728707)) (lf 141303419347177)) (node (node (lf 1237127) (lf 1116999922857476160) (lf 1237127) (lf 1237127)) (node (lf 855787295844221098) (lf 140748494888996) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 137453719142602) (lf 1153024871048380472) (lf 137453719142602) (lf 137453719142602)) (lf 141303956300021)) (node (node (lf 10846928735012479320070) (lf 8265006119719660945432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7121298999747529801888) (lf 1153024867827154952) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7852564517) (lf 3227907)) (node (node (lf 26941189349391) (lf 1116998268757737518) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262138234951729288) (lf 1153022669206519822) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15772246187) (lf 3506497))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 34637904994319) (lf 13690830894) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893214411) (lf 1153025967741452302) (lf 13893214411) (lf 13893214411)) (lf 110016824881924623630630988)) (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 65424767508519) (lf 113263120072776) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 1153049058962374692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507057660081)) (node (node (lf 31337759301641) (lf 13087801408) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311931) (lf 950357389318963242) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820749) (lf 140751448506424) (lf 6241820749) (lf 6241820749)) (lf 136905641107641)) (node (node (lf 12282290311) (lf 9298077831044803428376) (lf 12282290311) (lf 12282290311)) (node (lf 565315) (lf 9002893888271801679880) (lf 565315) (lf 565315)) (lf 15638241445) (lf 3449251))) (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 7583834161) (lf 102266795671606) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323589) (lf 140748495519780) (lf 130306155323589) (lf 130306155323589)) (lf 139104127393965)) (node (node (lf 13892706439) (lf 954870333587488792) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 9298113889528636407886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 1153018273038991402) (lf 1777875) (lf 1777875)) (lf 16577880243)) (node (node (lf 14832378005) (lf 13691805772) (lf 14832378005) (lf 14832378005)) (node (lf 1581245) (lf 140751649783858) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348696) (lf 1153052359107919932) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16846315707)) (node (node (lf 15637815461) (lf 105564659515438) (lf 15637815461) (lf 15637815461)) (node (lf 8412670172896167502018) (lf 96767761055756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577798375) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 16308986035) (lf 116560447045686) (lf 16308986035) (lf 16308986035)) (node (lf 114912858267791) (lf 114361827065916) (lf 114912858267791) (lf 114912858267791)) (lf 13503516619794991923246)) (node (node (lf 46730922074131) (lf 123158389325870) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711622839) (lf 136355548954736) (lf 16711622839) (lf 16711622839)) (node (lf 6510288969) (lf 7010609521500759752752) (lf 6510288969) (lf 6510288969)) (lf 139104664576213)) (node (node (lf 1843361) (lf 1135039060579942512) (lf 1843361) (lf 1843361)) (node (lf 12953575611) (lf 140753461993582) (lf 12953575611) (lf 12953575611)) (node (lf 942187) (lf 1153052359644790852) (lf 942187) (lf 942187)) (lf 141304224653533)) (node (node (lf 10994736881380318601250) (lf 12886310976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1646665) (lf 1062952873400696844) (lf 1646665) (lf 1646665)) (lf 13282196226605860044872) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 12416491669) (lf 136351925076026) (lf 12416491669) (lf 12416491669)) (node (lf 132505178579145) (lf 140753327358060) (lf 132505178579145) (lf 132505178579145)) (lf 1657386792662138928)) (node (node (lf 14295408773) (lf 1135014320964337722) (lf 14295408773) (lf 14295408773)) (node (lf 67624059232307) (lf 130856044576780) (lf 67624059232307) (lf 67624059232307)) (node (lf 9150593986187708924056) (lf 1153052358302613552) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 16712130743)) (node (node (lf 1315106069256880132) (lf 1008889885857529880) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197744825) (lf 1153011673687425032) (lf 141300197744825) (lf 141300197744825)) (lf 1990819) (lf 141303419248833)) (node (node (lf 103915728511141) (lf 918834384642424878) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 140748226936846) (lf 128107132035269) (lf 128107132035269)) (lf 7449976939) (lf 3277113)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 25841409253391) (lf 14227767342) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197963) (lf 140751448162318) (lf 13893197963) (lf 13893197963)) (lf 139104396091627)) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 123158724870216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 1153014974235623462) (lf 134704470204565) (lf 134704470204565)) (lf 141303419117745)) (node (node (lf 10330573011789929414664) (lf 1080973874818842696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 173731159212093) (lf 950367284923760682) (lf 173731159212093) (lf 173731159212093)) (node (lf 15101305037) (lf 1153055657374416952) (lf 15101305037) (lf 15101305037)) (lf 9445854497302812360920)) (node (node (lf 11879637157) (lf 8265096191712208519192) (lf 11879637157) (lf 11879637157)) (node (lf 1663171) (lf 1071971069651173384) (lf 1663171) (lf 1663171)) (lf 16443547845) (lf 3178761))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 132504104607917) (lf 9150449851752004452406) (lf 132504104607917) (lf 132504104607917)) (node (lf 990906280989769924) (lf 792727003643379754) (lf 990906280989769924) (lf 990906280989769924)) (lf 9298240007368015970476)) (node (node (lf 3288457225) (lf 1135014318682636312) (lf 3288457225) (lf 3288457225)) (node (lf 1515577) (lf 138552290541646) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 1153025969620500522) (lf 1728711) (lf 1728711)) (lf 66528306159701)) (node (node (lf 14765490336) (lf 1080980471888609364) (lf 14765490336) (lf 14765490336)) (node (lf 16980123837) (lf 116012436914236) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818520) (lf 1044949475510779966) (lf 193520556818520) (lf 193520556818520)) (lf 68727329366077)) (node (node (lf 12416589961) (lf 1409070) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 140748494503948) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911015) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 12416606373) (lf 131953610063926) (lf 12416606373) (lf 12416606373)) (node (lf 1071971074416656582) (lf 1071961175657136190) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 131957436268774)) (node (node (lf 1243039678253408260) (lf 900827140072210486) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1515673) (lf 116009215262728) (lf 1515673) (lf 1515673)) (node (lf 5973286937) (lf 936853187909369904) (lf 5973286937) (lf 5973286937)) (lf 16980582645)) (node (node (lf 15101075617) (lf 16644595832) (lf 15101075617) (lf 15101075617)) (node (lf 1581121) (lf 140746615259144) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 140753059315816) (lf 1925349) (lf 1925349)) (lf 9445872513899808129212)) (node (node (lf 129205167038635) (lf 13825835086) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745221) (lf 1071964470836232204) (lf 57730333745221) (lf 57730333745221)) (lf 16712016103) (lf 3359023))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 16443220133) (lf 9298077853035035983936) (lf 16443220133) (lf 16443220133)) (node (lf 1080978823360118984) (lf 1153014974101405732) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192107217)) (node (node (lf 3691175955) (lf 918841539252813888) (lf 3691175955) (lf 3691175955)) (node (lf 105016045559987) (lf 1062965520066510862) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608356753915930) (lf 1153025970157371442) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2039929)) (node (node (lf 15369347237) (lf 8264961083723387158552) (lf 15369347237) (lf 15369347237)) (node (lf 106115557171377) (lf 936845488643506184) (lf 106115557171377) (lf 106115557171377)) (lf 7852597349) (lf 1157563658807279808)) (node (node (lf 8707709976289488486564) (lf 864793387331960878) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 936842190511226894) (lf 128106595131529) (lf 128106595131529)) (lf 16846266603) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 34637770711055) (lf 16107044910) (lf 34637770711055) (lf 34637770711055)) (node (lf 59929625468997) (lf 1153055654555844622) (lf 59929625468997) (lf 59929625468997)) (lf 139104396091621)) (node (node (lf 5167489029) (lf 3441021) (lf 5167489029) (lf 5167489029)) (node (lf 135802505339063) (lf 113263388508236) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 1153024869840420902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445818464106941382832)) (node (node (lf 88520954912905) (lf 13423370312) (lf 88520954912905) (lf 88520954912905)) (node (lf 139101174472891) (lf 1071972721200316458) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353237) (lf 8707746011679214305340) (lf 16980353237) (lf 16980353237)) (lf 9445854497302006923448)) (node (node (lf 12416589991) (lf 9150593950447406153752) (lf 12416589991) (lf 12416589991)) (node (lf 46734143692805) (lf 1153051256106614792) (lf 46734143692805) (lf 46734143692805)) (lf 1892455) (lf 3293453))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 11289668611578869858322) (lf 109963377180726) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1062970472298815684) (lf 1044931881311469616) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 62129856929839)) (node (node (lf 149536802701320) (lf 13087473688) (lf 149536802701320) (lf 149536802701320)) (node (lf 66524816023577) (lf 131955623329876) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 140751448391722) (lf 1630359) (lf 1630359)) (lf 66528306045013)) (node (node (lf 12819112079) (lf 14228676692) (lf 12819112079) (lf 12819112079)) (node (lf 16980091053) (lf 140750105600060) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214430691536) (lf 1153051259730493502) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 14020088513050675216444)) (node (node (lf 828759099600830600) (lf 12215222326) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217785703672605851654) (lf 140748897206284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1908841) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 12685041813) (lf 109963645616186) (lf 12685041813) (lf 12685041813)) (node (lf 1071970524325265550) (lf 129756332032108) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 131407344877774)) (node (node (lf 14295408787) (lf 900827140340645946) (lf 14295408787) (lf 14295408787)) (node (lf 16711622809) (lf 114358336872456) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 1044949474571255856) (lf 16711885013) (lf 16711885013)) (lf 16980549861)) (node (node (lf 417827) (lf 1080958478770372632) (lf 417827) (lf 417827)) (node (lf 35738222010417) (lf 738678308946083848) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 140753864622196) (lf 1925351) (lf 1925351)) (lf 141304224751841)) (node (node (lf 1053936882281627786) (lf 1135023665873649748) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12101532535098123534344) (lf 140753058463756) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16712016101) (lf 3162419))) (node (node (node (lf 9740205143286557491204) (lf 3506545) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1098981675520901268) (lf 9150539929242110165056) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1728595) (lf 1153019372147982372) (lf 1728595) (lf 1728595)) (lf 141303419363537)) (node (node (lf 12282175639) (lf 1080971125838446656) (lf 12282175639) (lf 12282175639)) (node (lf 138001528610995) (lf 116009886548010) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728715) (lf 1153052358436831282) (lf 1728715) (lf 1728715)) (lf 13872496543863466033208)) (node (node (lf 15369347237) (lf 9150422813661565763608) (lf 15369347237) (lf 15369347237)) (node (lf 106115288670369) (lf 936849886690082824) (lf 106115288670369) (lf 106115288670369)) (lf 7315693637) (lf 3187075)) (node (node (lf 1062952877965025444) (lf 927847081589604398) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8560262142083443769540) (lf 1153018271159943182) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943819) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 7527109351664846848054) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 1153024868632461332) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091565)) (node (node (lf 3154239495) (lf 107215269134371) (lf 3154239495) (lf 3154239495)) (node (lf 100617327796375) (lf 123158993305676) (lf 100617327796375) (lf 100617327796375)) (node (lf 974919) (lf 140751448358950) (lf 974919) (lf 974919)) (lf 16577896691)) (node (node (lf 7969822186296669536392) (lf 1135019269370642508) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685107373) (lf 140748897640490) (lf 12685107373) (lf 12685107373)) (node (lf 2072797) (lf 8707908141265799938108) (lf 2072797) (lf 2072797)) (lf 8389615675)) (node (node (lf 15637880999) (lf 9298275989428408090648) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115943859833552900) (lf 140747017928716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449927719) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 12550856883) (lf 9298086854736732602422) (lf 12550856883) (lf 12550856883)) (node (lf 12322920488879339945998) (lf 140749300826160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13503521126143666995246)) (node (node (lf 10134659219) (lf 1409059) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732695576) (lf 131956428636256) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 6510288981) (lf 1153019372953288752) (lf 6510288981) (lf 6510288981)) (lf 13724936101522781798484)) (node (node (lf 12751995022) (lf 15033983072) (lf 12751995022) (lf 12751995022)) (node (lf 35738356211759) (lf 17181573203) (lf 35738356211759) (lf 35738356211759)) (node (lf 843877) (lf 1071971073677705284) (lf 843877) (lf 843877)) (lf 141304224768237)) (node (node (lf 1044936280432230536) (lf 1080966176693944378) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15503843527) (lf 140749434142732) (lf 15503843527) (lf 15503843527)) (lf 66528037642313) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 16443138197) (lf 9298113878533520130106) (lf 16443138197) (lf 16443138197)) (node (lf 123709085573321) (lf 1062977066146562152) (lf 123709085573321) (lf 123709085573321)) (lf 62129856913457)) (node (node (lf 117108257235077) (lf 1008913531397734458) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638710399003) (lf 140751649439752) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272217) (lf 140751448440880) (lf 15101272217) (lf 15101272217)) (lf 8121147495)) (node (node (lf 1466531) (lf 837753097467314200) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 114359947821064) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 1153052362329145452) (lf 1990891) (lf 1990891)) (lf 141304224555201)) (node (node (lf 103915728511147) (lf 15033794656) (lf 103915728511147) (lf 103915728511147)) (node (lf 110514274869385) (lf 747685508603494414) (lf 110514274869385) (lf 110514274869385)) (lf 16175145161) (lf 3326259))) (node (node (node (lf 13490135177) (lf 3277173) (lf 13490135177) (lf 13490135177)) (node (lf 34638441930803) (lf 131954281152576) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 1153025969217847332) (lf 1990867) (lf 1990867)) (lf 132507057856721)) (node (node (lf 1499287) (lf 1135014321366990912) (lf 1499287) (lf 1499287)) (node (lf 1126004373065261234) (lf 140751649669156) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1810525) (lf 8560145035292481929272) (lf 1810525) (lf 1810525)) (lf 141303956300009)) (node (node (lf 10847144912193109418018) (lf 9150449835259330035736) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9445602264933595545776) (lf 936853185225015304) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 6778560549) (lf 3252619)) (node (node (lf 61026184060971) (lf 1135012667535654958) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769480) (lf 936852086116024334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1941613) (lf 3522881))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 61027123601455) (lf 1008922871206674478) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772262603) (lf 936856484162600974) (lf 15772262603) (lf 15772262603)) (lf 13429788193594314408036)) (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 34638307680295) (lf 8265096218100487585864) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 1153051257985663012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419314385)) (node (node (lf 31337759285257) (lf 918844288233209928) (lf 31337759285257) (lf 31337759285257)) (node (lf 173727132655674) (lf 950360687853895722) (lf 173727132655674) (lf 173727132655674)) (node (lf 8389369941) (lf 1153049060304551992) (lf 8389369941) (lf 8389369941)) (lf 141303956185305)) (node (node (lf 15503646887) (lf 112160387203096) (lf 15503646887) (lf 15503646887)) (node (lf 581699) (lf 1153029265873731592) (lf 581699) (lf 581699)) (lf 16443613413) (lf 3514795))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 1369155863667154990) (lf 7527136373262611120182) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 130306960662733) (lf 792724804620124198) (lf 130306960662733) (lf 130306960662733)) (lf 9298240007368016167116)) (node (node (lf 113259295359110) (lf 1008895936929988632) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651925142) (lf 116562057658446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 1153019372550635562) (lf 1777863) (lf 1777863)) (lf 16846315699)) (node (node (lf 12617777300) (lf 13826023502) (lf 12617777300) (lf 12617777300)) (node (lf 16980123837) (lf 140749837066296) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 1153055657642852412) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16846250171)) (node (node (lf 12416491657) (lf 112161729380398) (lf 12416491657) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 13959954444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257863) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 133603213631667) (lf 9150593966940080570422) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967695) (lf 1062952876890751036) (lf 131405666967695) (lf 131405666967695)) (lf 132507192090831)) (node (node (lf 46730922074117) (lf 1597486) (lf 46730922074117) (lf 46730922074117)) (node (lf 136901614297241) (lf 138554572243056) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120967257) (lf 936852088397725744) (lf 8120967257) (lf 8120967257)) (lf 16980549875)) (node (node (lf 15100813465) (lf 16107462768) (lf 15100813465) (lf 15100813465)) (node (lf 12953575607) (lf 792708304429219848) (lf 12953575607) (lf 12953575607)) (node (lf 942147) (lf 1153055658179723332) (lf 942147) (lf 942147)) (lf 141304224653501)) (node (node (lf 10994736874783047434250) (lf 13423181896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729259987013) (lf 140750105313292) (lf 57729259987013) (lf 57729259987013)) (lf 13282196226605860028488) (lf 3195179))) (node (node (node (lf 11208417415) (lf 3162479) (lf 11208417415) (lf 11208417415)) (node (lf 16443187365) (lf 138550948364346) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353741) (lf 140753461575790) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792527921200)) (node (node (lf 1677910035) (lf 12483584058) (lf 1677910035) (lf 1677910035)) (node (lf 33539064422427) (lf 17181597708) (lf 33539064422427) (lf 33539064422427)) (node (lf 761931) (lf 1153055656837546032) (lf 761931) (lf 761931)) (lf 16577880247)) (node (node (lf 1315106069256880132) (lf 1116976278525034520) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115691323553) (lf 936839991085285384) (lf 106115691323553) (lf 106115691323553)) (lf 8929278100447367282850) (lf 1157563659344281824)) (node (node (lf 130304007577765) (lf 954863182198259758) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 1153011674090078222) (lf 114912455598217) (lf 114912455598217)) (lf 7315742763) (lf 3178813)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 1117015860944044078) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634004080183119200394) (lf 1153049057485979662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057873069)) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091763) (lf 131954818023496) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406084) (lf 1153018272770555942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445818464107210014896)) (node (node (lf 10330573028832560988180) (lf 1117002671837872200) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559227) (lf 116012436766762) (lf 12953559227) (lf 12953559227)) (node (lf 16980386013) (lf 8707718990081450033212) (lf 16980386013) (lf 16980386013)) (lf 9445854497302812360888)) (node (node (lf 12416508069) (lf 9150539907251877609496) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 1098992667415445512) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 3293449))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 16174817457) (lf 9298023804341949300790) (lf 16174817457) (lf 16174817457)) (node (lf 1062963875027697860) (lf 114360619106346) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9298226494919463764140)) (node (node (lf 3288440841) (lf 10200834072) (lf 3288440841) (lf 3288440841)) (node (lf 35737953558553) (lf 9150593983432754987092) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 936856486041649194) (lf 2023635) (lf 2023635)) (lf 68727329415253)) (node (node (lf 14765490324) (lf 1117009268907638868) (lf 14765490324) (lf 14765490324)) (node (lf 1548461) (lf 1062965523153518652) (lf 1548461) (lf 1548461)) (node (lf 123709890896033) (lf 1071971073275052094) (lf 123709890896033) (lf 123709890896033)) (lf 68727329235005)) (node (node (lf 15637881009) (lf 864791195556511798) (lf 15637881009) (lf 15637881009)) (node (lf 1630279) (lf 114360349671436) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 3522841))) (node (node (node (lf 882795696851320965) (lf 3260771) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 12416606357) (lf 136351656640566) (lf 12416606357) (lf 12416606357)) (node (lf 936862535504150670) (lf 114362363936836) (lf 936862535504150670) (lf 936862535504150670)) (lf 1080995317913796814)) (node (node (lf 10268876947) (lf 954863187500105782) (lf 10268876947) (lf 10268876947)) (node (lf 2039993) (lf 950352988990685192) (lf 2039993) (lf 2039993)) (node (lf 8120901657) (lf 1153025970023153712) (lf 8120901657) (lf 8120901657)) (lf 16712114405)) (node (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 936826796945555464) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 1071986467645800556) (lf 1990885) (lf 1990885)) (lf 9335178535360133824700)) (node (node (lf 129204227498123) (lf 1008922876307046484) (lf 129204227498123) (lf 129204227498123)) (node (lf 57729259970569) (lf 140750642249740) (lf 57729259970569) (lf 57729259970569)) (lf 15638257865) (lf 3178801))) (node (node (node (lf 1677795335) (lf 3408241) (lf 1677795335) (lf 1677795335)) (node (lf 16443023509) (lf 112163071557696) (lf 16443023509) (lf 16443023509)) (node (lf 1080987069898670284) (lf 6789194542823244169252) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507192107185)) (node (node (lf 10268893331) (lf 954870336271843392) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 1071972719321268238) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810643) (lf 1153029268692303922) (lf 1810643) (lf 1810643)) (lf 66528306077753)) (node (node (lf 1351813) (lf 100065759117336) (lf 1351813) (lf 1351813)) (node (lf 141300197728441) (lf 1153018270757289992) (lf 141300197728441) (lf 141300197728441)) (lf 7047258181) (lf 1157561459784024256)) (node (node (lf 1062946280693907620) (lf 954865381221548078) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668971721) (lf 7231916388498450808846) (lf 128107668971721) (lf 128107668971721)) (lf 15906726091) (lf 3162431)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (node (lf 61027123585063) (lf 1135043453861691438) (lf 61027123585063) (lf 61027123585063)) (node (lf 51132458639373) (lf 114359947919380) (lf 51132458639373) (lf 51132458639373)) (lf 132507057823949)) (node (node (lf 1207006482449645572) (lf 3506557) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015642841255) (lf 116561923440716) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1153025969352065062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445818463007429755056)) (node (node (lf 6789122479188201341064) (lf 1008918479804039244) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107373) (lf 1098994318964588586) (lf 12685107373) (lf 12685107373)) (node (lf 1810645) (lf 1153029269363392572) (lf 1810645) (lf 1810645)) (lf 9445854496202495295672)) (node (node (lf 11879637129) (lf 9298167903037351002136) (lf 11879637129) (lf 11879637129)) (node (lf 55531042086981) (lf 1153052355618258952) (lf 55531042086981) (lf 55531042086981)) (lf 7449944167) (lf 3326221))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357227327522) (lf 8265060179407863906358) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1695823) (lf 1062946279820984368) (lf 1695823) (lf 1695823)) (lf 62129856897071)) (node (node (lf 1204243) (lf 107215270019136) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331224) (lf 9298276022413756923988) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2023575) (lf 1153049059365027882) (lf 2023575) (lf 2023575)) (lf 68727329300565)) (node (node (lf 12819030159) (lf 1080987068958376032) (lf 12819030159) (lf 12819030159)) (node (lf 1564735) (lf 116012436930622) (lf 1564735) (lf 1564735)) (node (lf 1013430876934635680) (lf 1153052359242137662) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 14020088513050138345532)) (node (node (lf 1044936280432230564) (lf 864793394579767354) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13893181639) (lf 828759092217905164) (lf 13893181639) (lf 13893181639)) (lf 66528037642343) (lf 3260709))) (node (node (node (lf 2617368583) (lf 3260777) (lf 2617368583) (lf 2617368583)) (node (lf 16443220147) (lf 112162668904506) (lf 16443220147) (lf 16443220147)) (node (lf 114912858317001) (lf 130855843659886) (lf 114912858317001) (lf 114912858317001)) (lf 1974385)) (node (node (lf 10268876933) (lf 918836583665713187) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 1044951121154342920) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 1062963873080770608) (lf 14564368537) (lf 14564368537)) (lf 16980549845)) (node (node (lf 1351843) (lf 1116987275789402136) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 792721504474628104) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1153051262549065832) (lf 1990887) (lf 1990887)) (lf 141304224751809)) (node (node (lf 8633913990596238000266) (lf 14228488276) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101532535098123517960) (lf 140753326931980) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 15638241481) (lf 3195187))) (node (node (node (lf 10268778631) (lf 3539313) (lf 10268778631) (lf 10268778631)) (node (lf 1098981675118133396) (lf 116561118134336) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 696403) (lf 1153022670682914852) (lf 696403) (lf 696403)) (lf 141303419363505)) (node (node (lf 1237139) (lf 1116998268757737507) (lf 1237139) (lf 1237139)) (node (lf 138001528610987) (lf 14161674400) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 8560136028093227171896) (lf 2056403) (lf 2056403)) (lf 13872496543862660726840)) (node (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 936852085713371144) (lf 141300197695665) (lf 141300197695665)) (lf 7315693605) (lf 3195139)) (node (node (lf 26941189349415) (lf 954868679756480558) (lf 26941189349415) (lf 26941189349415)) (node (lf 7969930299079227113608) (lf 1153019370671587342) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943787) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 1335431) (lf 1335431)) (node (lf 4362477615) (lf 7600896327959819272246) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323595) (lf 140751448211476) (lf 130306155323595) (lf 130306155323595)) (lf 132507057627309)) (node (node (lf 5301985295) (lf 878304192119652376) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 131955086458956) (lf 135801968418983) (lf 135801968418983)) (node (lf 581655) (lf 1153051258119880742) (lf 581655) (lf 581655)) (lf 16846332147)) (node (node (lf 7969822190145161576584) (lf 13690830883) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 139100906021037) (lf 140749300195376) (lf 139100906021037) (lf 139100906021037)) (node (lf 794719) (lf 1153049060572987452) (lf 794719) (lf 794719)) (lf 16980599027)) (node (node (lf 15637733513) (lf 136349643374616) (lf 15637733513) (lf 15637733513)) (node (lf 117111747322053) (lf 738671705165299724) (lf 117111747322053) (lf 117111747322053)) (lf 7986798631) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 8265096208204882935862) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879339913230) (lf 140749435043890) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 110620845065368920025317422)) (node (node (lf 12013707411) (lf 1409091) (lf 12013707411) (lf 12013707411)) (node (lf 1515703) (lf 9298276029010826690656) (lf 1515703) (lf 1515703)) (node (lf 5973385289) (lf 936849889374437424) (lf 5973385289) (lf 5973385289)) (lf 13724936103172250566740)) (node (node (lf 12751913102) (lf 1117024659922944112) (lf 12751913102) (lf 12751913102)) (node (lf 34638576148527) (lf 17181573215) (lf 34638576148527) (lf 34638576148527)) (node (lf 876645) (lf 140751448604740) (lf 876645) (lf 876645)) (lf 141304224768189)) (node (node (lf 1044936280432214152) (lf 1116994973712973882) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13893165191) (lf 114361557778444) (lf 13893165191) (lf 13893165191)) (lf 13282196226605860044900) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 12685090981) (lf 116560715481146) (lf 12685090981) (lf 12685090981)) (node (lf 132505178595529) (lf 1071984265401319528) (lf 132505178595529) (lf 132505178595529)) (lf 62129722695729)) (node (node (lf 14295441557) (lf 1080971125435793466) (lf 14295441557) (lf 14295441557)) (node (lf 67624193466427) (lf 116009885581324) (lf 67624193466427) (lf 67624193466427)) (node (lf 16711885001) (lf 1153049059767681072) (lf 16711885001) (lf 16711885001)) (lf 8121147447)) (node (node (lf 1351717) (lf 918817891967942680) (lf 1351717) (lf 1351717)) (node (lf 1441187618913452080) (lf 140748226887688) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925315) (lf 1153055660864077932) (lf 1925315) (lf 1925315)) (lf 141303956250849)) (node (node (lf 130304007577771) (lf 16107536496) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 792721504877281294) (lf 128107132035271) (lf 128107132035271)) (lf 16712016073) (lf 3359031))) (node (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339772796967) (lf 136352327729216) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 1153029267752779812) (lf 1728659) (lf 1728659)) (lf 132507057856689)) (node (node (lf 12282159239) (lf 12885426211) (lf 12282159239) (lf 12282159239)) (node (lf 1126004373065261226) (lf 950352991003951142) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6510321749) (lf 1153025970560024632) (lf 6510321749) (lf 6510321749)) (lf 141303956299961)) (node (node (lf 10847144907794593103878) (lf 105563317338136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933595480224) (lf 1153025967338799112) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15906709733) (lf 3285391)) (node (node (lf 34637904994343) (lf 12885426222) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443753096) (lf 8707709957593427836942) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727060930661) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p27605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x151e10b82151b6115160ea85f7171914960d08b75026e2df45b3828105062e3c0a8843516a6082c16d81a504b62e245b8859b017205f4142cdc5046904de1418b8f050a09b45bb8b8b026e2da42f38b6702a210d45a981a116ea096c5b880b904fe0b8411a87d90efa1f246df81c8826f0a0c5c7828516ce054421a8b5303ca06845ba81570a4a069412d8b8916e202e413f81370102022c5a78b4b00ae00dc1ff87bf0ef21ddc3eb800f0a8e08e209bcb5316e202e42cd815115a607540e8855f0bee0b5c5c682350fae1de43df817d07fe08640288b4f005604dc0604525971601345a58b81085e10644e5449584da2dda20ac68317210a165c881e505090fa612d8b7085072d9c3028283034a2e221e3cdc90f210a0e0f2857316e206845ba828116fa094c5bb82830e5a2e2c5c8828586d21e8a141c1a116ea166c377856d086a2d4c2a285c3078a215c35f88790eea1ef40d08b750dde15b421a8b530b3615142e183c510ae1afc43e877f100e16fc14282830d5621ec1e683c717010f361c4804d0b220ea21e3c43516a60f1442b81e503422dd4377856d0d562b545688ad3070a0e3c01f83cd078e0e74251882d10621e2c3c2883b103e12546e883e91716105429289d517221d544e743e990ce195c2cd8ad50b1618ac2f185eb0be22e345b483e91b5a1914201843a9ba307944e94495892e125427e85150a1613542938abe90f710d45a9841110f62e041c2803f073921ee0d08b7505022df421a8ad3071201342c883ab0a26124c26a84d10cae2e441b4876e90af12042418b810fd30e240268591075515160f281a116ea1bbc2b6857316e210d45a988530ef21fa442f887b0d7e1ae424084830a8a2e041c4804d0b220eb4208825310ae182c5c54dcb85e6194242bcb77061a0d345c887a38d0608c2302cb670ae62dc421a8b5303ca06845ba81a5171215b4377859b0f4612042418b81071201342c883ad075610441e282530b862ddc42988570ef21dfc42f87e51722375432b86830cee2e2c5c6872d0bca18123d1cb67034a2e242cd81a116ea1bbc2b686ab086a2d4c5698dcb17020e2402685910f4616fc2e18657078a0eac1d48513092613542688dd105721f8c3bc887b0d7e1cac5c88b5d06f21dc26e8c657069a1dbc5c847a382a2214442987750ef21ef43d183ff000237426e5c1a51712166c0d08b750dde15b40a8843516a600fc6e586570b7e214442987750ef21ef43d183ff1ba3001c0654dcb886a2d4c01f81a51712166c0f281a116ea1bbc2b681511b961dd43de817d1baa1f8c3bc887b1ba21afa6eacb7505720d341184dd183ca15cc5b8872b1ba22e2c3968dd384a62dda6e8c58b0c5217ac2f883e89b970e142b6880110a221e41ce85bf0d7e1044301872b0c5a2e2a6e4c88d0f8915ce0f281a116ea09fc0a8869b086a2d4c05c82390faa1dd442887e1034a2e242b686ef0b360ae42df834d0cae08c221ac1e503422dd42b98b8b0b1606340d2826b04b209bc5b38b8916ee2dc45c781510b3609fc2b6869b086a1cac5c886830c5217ac2f88b8d16d2083c170817d046e37163df888f0fad10d634d8155034210d45ba457383422dd4135825904de2ddc5b88b8f0e5a055434d8573086b06340d28b67171209fc37786b910f21dd43de87d507fe001c11c442f886a13c421741e59b8a2e042c881e7171607945bb8b4b03b62da40b980850bce37245a98dcb16e2096c5c78573171e1cb45a98037010a179c5698dd10c16025c431879590721e526e8c38908220ea41d68dcf89a6373628b84929b9700dc1c4808502a60b8405c81c90f8a1dd43c887a1012e032c2088481075937262f3815304ca09641378b7516e22e3c17085730e5a1a6c0e487c50f921dd43be87e710f21f6418486b9056208da6e2cb4b03b62da404281e71716179c0a981e516ee15d420c803b1b922dc417081c91b8a1f126e4c03b070a096412d8b53171e120c04b839d1b8f1e4c402c87f100937163ba8db29b8704d40934dc1810a025a6dfc085169536f6118836716b936ee4308db990fe1ed26dbc5771b6b00f40b44db38f22025a426c77d109a15226d8cb4f171a022c6d7c5f703a918c628584d10a6d18b6316854d0c6136b60a98057041a05fa6d5c391170136a66828d1b069e34c26d1cda31ab5369e6ac86ef1a15369602a859b02fd368e6af86591ac136862f081a50afe07ca6cfc32f02e6038413c4d9d811e13ea6cdc6a10b021b626ccc4a5011a13ea6cbc08b0be207626cac35d1b27221444387f6902b21cc40a4d9196ce2db40fb8b6887d32da41078b8c87b70fa41ed84b89b1f17dc3274d8d85e609242ae81d89b1715740e94d898bf207526c3c3011b0b1c9c392856687ff166c0c043f987fe129c1fc45f5871212342c683ac8be717d42f984fa9b07102c27d85f308a93606270811e9aff20f42e3c893104917162e3853d0b8935f6449883c9af7103422a482382ae05640dd47878f0e208a6bcc7230e9d194e202842a8ca317dc0ec41218ca615543284117824212ac08b4d7781ee04fa6bac6110c42159a6b9c07d07f535c626782b30de935be28f84bd09fe14a26b6c5010a5535ae5c68b8b0cb62db26b4c51f099214b26b3c5010a3e359626485249ac7054c10882db03892d860a7816496932d8401c803316912d865d5802f16c1) (q (ReplayFast.packedGroup 6 0x5843da887f10c215ec3eb85f70be207843ea47d796da2d2c0558b4f011607623eacb8b171a35ac3e9c5e50c0d10d60048b63029e2db45a9803d02c21ed443f87eb16ce0b5c3e7877516d10a3e3e287bd02ba00245b1814f04f610d4147817b0b2a14f42a0859d16fa00040028057171a2d3c0b281c70f662da444785f701161f440ec82f116ee0d4432282268f9f1f143de81c503861504002817e8eeb0b5c1798b7d06a20c1a38bc7b510fe1fac18346bb829e070a2fac1d916d1171632b8626886b00245b1814f04f60a440be8b6687d300241298b6286871ec40048b63062b00e4129c14f02c1070601c818f829e15c40b44137809617d2004c16b04a6150418a818f16ea00245b4813716da0fa40e081f90fb62df413d854716e221545bb835506850fa618a800916d2094c2f48b8d0b5a179c5c585e30c8a1df44d44253862a064c5c4818f16ea04dc5b687d30b2e2e341298b7706aa1f5c1f4825b16fa1f9c14b82d70fb61f3a129c7d30a8614f418a81931712063c5ba800916d2054c129826b04da2dc45a98b8f01721bbc4d687db04f610d411c87d50eea214443c86bb0b891c3e38784a90e2d1f4e3e98b7704a62dc445b87db04f621560048b6902a609ac1368b53171e02e434d8ad510a922de3e98b7704a62dc418a8193171200245b4815304d609b45a98b8f0d3615b442a87750f8a212442bc1c7001a152242ac315031e2dd40c98b890dde15b442888790b861aee35d83c510ad1f4e18a81931712063c5ba813716da0d543eb825b171e15b437783e916fa0a5c3ed87cf05ae1f9c5c6865d044e16fc3e9887f10a91f9e18a82970fb6063c5ba819317122e3c37781570b5a26944d5818b003a09242ae86a50c8a1c3c3b089a88fb70c540048b69026e2db40ab87da87d300245b4813716da07e41f487ce8faf04dc5b68315031e2dd41aa830300122da45b882e10f9e07e41a18b7c8f9f05c409b8b6d062a063c5ba835503262e240048b6902a607143e287750f9e1f9c11383090cae197432f872b171a2e2c2f58628868705c418a819300122da409b8b6d02ae07f40fd8b8d169e16b4031818b068626dc21a89bd0efa1f5a21ac31500122da409b8b6d03fa2e342d681931712197c21a864486870d0c45b8d868fb707f40fd8b8d0ee72d3c2d6854580c6062a18ac16b026e00246c889ac85df157432641e18e5a2e2a0ebc773001d00260048b75026e2db40eb835316fa0d545bb82ef02d6055c4e781d083af04dc5b689cf03ae2df40f08b67032605ac09b8b6d02ae1f6c0e881d50be217dc5c68691138626a41a182090a8a2d3a0f0c1d716fa05ac0048b7502ae078413f8b7105e607440eb8b7d00122dd40f0827f16e20bcc13d816b02ae008c6c5824883c304dc5b689cf03ae2df40b5813716da055c0e881d50bee2e3410189a50686268a0ebc16b00122dd409b8b6d02ae075c3ba87bd03c22d9c0a881ff050205f40bd859d00ae36c20f0c31515a205ac09b8b6d02ae1f6c0f089a88fb7064c5c4816b026e2db40ab865f05062e2a2a2c06303aa15540c54315826e2db44e781d70eea1ef445d800916ea04dc5b685f10bee2e34348820703262d9c0a882810b3a05f20ebc16b026e2db40ab87cf15a2075c32b822703c3081c2a241d795a21f9c0b8816b001204dc5b68157062a270c45b87db171635ac32f85f71712075c2d18567048a064c19b8b7516ce0a040f089ae8fb705c40b581570be2075c31482d70e560c6c3ed4ad1826e2db44e7c08b109d0c563f387cf026e2db418a88bb0bee2e346b58207044d22ee0b58dd2909f2d3c0558b4a862b05c40b581570be2075c314872b05ae0c543edc30916ed1f5e34b836b16b909365c885a30ce219320f0c6e7054906a60a8827f046d00260d485f7001106a60c78b6702a206a45c4813716da2e3432e816b04be099c1268b77171e2dc42b6869b001217c45c586910e5a22ec4e74009801205ac16b815703a50026568800903c11dfe43f87ea8ef304d45ae41e1831e2d9c0a8826704ca2e3c5a9869b017208ea004c18f16ce04dc5b68157001208041018b4f171a022c2fb816b03a900260048267171d00260c78b670fae1de43df815103522e242cd817f00ae2d3c04580090fb61dfc42787d50eea1f9c0ab856d0d3615242f181d503c2078c5bb8b8b0e5a0c2a6e9c15703a937462fc84fa9b8b0e142bc848307393626214842109f52b563ba87d504711ebe44687d48f1304443c487ae95a309345b8436586ca0d2a4eac4f9086121ee208887a939f17942cb86070a92217444688488ea30d2c5be47498e9213cc3a8487b8902120c432c3ad170120c61c483ac80d301a425c480790d221f23e0c88f0fa11e8e5c68b4f011619423c1c78310c91e2e44687bc8f0b37240e4477d8cd62e423bbc77d0f81191632b864c8c0b189c2f6c5ed0bde13ea2b9c5eb0c99151e5b48b6d1b2207e414b8b7c8a4b1ef444687ce892b03fc15544358bd62e2a1ffc7bf111e1f1a09bc18d026d0fa616d82eb1ba62dc2141c5f103a904de1418b8f026e1252142c0b904690796105854716d104de09b8b7d05062e3c0f282d907d107960f281370a4a2da41418b8f0ae62d9c0d08b75026e2df41408283171e054421a8b5301162d3c0d2825b00ae2e245b883ff01720a122b9c157060607446c4825b05f9) (ReplayFast.packedGroup 6 0x20439686bd10f6025a0e7c27b169607740048b63029e077c5c58577007200340b487b510fe1e4c3d8888d0f7a057456983db0026009c04081cf012e09e42088419170216341d683a90ace122c2ca86e907720ff425c85a90b460a645b38b8d0c2a2df21edc27b169607745bb800d16ea00245b1814f03be2e2c2bb803902d21ec444687bd0f66223c3f1815d03b219442a685550abe178c5c683db0e562e442fa8b7d069e00345ba82b90dda2d741bc822b0ed117d613d800916c6053c14b8b670b3a05f410c8779169d0f6e0048b63029e15dc01c800d16ea2ddc0b487b710d221f43da887f0fd62184569830d0c16181c3e9834f1722104420c865717122df45c0829905360f6c1d285e109021bb438086bf171d10560048b63029e077c5c58577169600e40ee8b7702d21ec444687bd05ea1edc434887d0f6a21fc430815d017e09745c7872d082a1d145be878516ce1f5c13d82410bea0764328855f171a00ac2ce8051030117d60048b63029e077c5c58577169600e40b487b510fe21843d8888d0f7a057401381cf0bea16542a0859b0ace182c5c484190b062e023ebc0bf02ba2b4c1248d8d0d321a9c04786b909f61bb45c8851d0a221f541b487708f0b057414b82491b1a155c00d818a8e8b1cb40048b63029e15dc01c800d16ea05a43da887f0fd60d3c1864615829e085c0be441580122d8c2bb801300962e0420c860b0bc6076217ac00916c6053c2bb8039001a2dd40b487b510fe1fac16b82f316fa0d3c18341e1811607520c1c7bd0f8a060a006c7d700122d8c5a5803903c22e2c1288b8f0af6003416b814f0e5a18520fdcdc90f6107860fd800d05ae07840ae800916c6053c17c82f516d22df4127825116a62e3c01e857b02d21ec444687c5169615a43ed81c283f707840ae800916c62b4c20a84111b122e045a5857d008215a40fd460d907220220fdc00916c6053c04b81fb0f2515a6040808516d2077c1414415801a0b5c0f0800916c6053c20a81e903be2ddc5b48b4b007202142b487450392178c2f48b8d0f0a2e2430687b510fe1fac185872b0c4e152c3264785835e07823a2c00916c600e40a787c910fe1ed412888548ad3077c5b48b4b010a00245b18039029e19fc3378b89171a18342f487850f6110560f0815d15a615a42f881d5011e13ec20a862d0e8a2e4242bc78b0f6121565c7857b02d11836004818f16c515a65b48b4b00122d8c00682d703c2053c01c80850ad218b433f866f17122e342b888568ad300245b1803904962ddc00682d703c22b4c395860d0ad218ac2f7851d09f515a600682d700122d8c0a785690c2b05a43da887f0fd60c2a306c08500122d8c01c814f0cde18543068b8d10aa215e2f48291039121560048b6315a615f42b88b811712362433f862a8fb7082c0ca8b668ea3179c04283431b92071a0c1c20b05b607140e18541000a060a006c00d169517d60ae800916c6053c0ec8023011609245a7827b00ae0602006c24f16a6092c5bb875100122d8c0a78251171e15ec01e81690f6e21a43d287b510fe1e4c3d9888f10a61ec4446884903c205740d78195057e2e245b382490b36005401480b7019612042418b810bea15342f183ad075610441e280970b86003435685488beb120c5c084810b3600245b1814f0af600f40b487b510fe1e4c3d9888f10a617d404b8411075a0e9c2a58589078a2e2c2e0872d0cae21523a8c00916c6053c1288b8f0af6093c5a9803d02d21ed443f879310c2092c5bb81e10a9e155c2ae81af17122e443ea885717161d4439586270c5210440ef87da8ea305740f0824f16a6092c5bb8251171e153c2ab855d035e2e245c88857171600245b1814f0af600f40b487b510fe21843ea82c904821fac3c98b4b061617d404b84110c56077c5b482db0ea117d604080850be9215e0048b63029e15ec01e81690f6a21fc43087d50e5a21560048b63029e00f40b487b510fe21843e9864d17191f4e32c87d28fab00245b1857b0cae19dc34187d48fb72d2c6e08b688fab2e345c5872d0fa51dd61c2848307350a463e481fb90fe1ed40b441e196da07843ed82d7052205740048b6303f6062c0ce85ad17122e342b8865d0eea2da417882f316ee2df410388788eeb00245b1814f03fa17a435dc1c50f9221fc3da816283f70b5c0048b6300c62d3c1258b770faa1ec43da888d10fe1f143f5877516d207ec04486ba8fb707841488b6d02ba00245b1814f0fb6215445d81d916d2268c2ab86990d42062c5c7805100c606742bd8b4f171202240b187b1111a1f143cc8849038e215c2f38b8d17161df432784370141268e0ae82910fb60924125801d16ee062c0ce82c90b5a2e245c6865d10f21d4245dc15d0aaa15740c5801d0491215e2f4859710ad22de2f48d6290f31f541a887c18f661f04113485585221f9e0ae87e68fb705743ed87e78036008c0c5855704911f6e0ae87db031600740318249169e15740fd85f48fb715542d681d9171a07f45b441e196da05745b381e10402364410181ff169e2e345be808b1b9507860f0888d0f621f523ebc24b16ed1f560048b63051e09445c7443580122d8c1b2c03916950a3e0a7857b02c507865b38b6d02ba00245b1814f051e093c125825116a62ddc5c7843503c22da43e782db16fa0d945c841e180122d8c0a78b77007a))) (q (q (ReplayFast.packedGroup 6 0x4aa2d7c0db025514fe1a4814d81fa04ea06bc14d0a7d033e06b80cf005515a61db83fc8a8f0dcc39a45459126224229fc5110ec614e2245c887104d112e23b84bd091210d66bf8d6e882b1224087882511261ea21a1c4db06850fa6078811a86e735f444843618d821b242b343438a1e1d5429c434180da02ca184c843108a22220b2c04102c90bc6269851709210a46289839f0921093615a84cf022108162d885af0971059e2fb864c82c32224050c8450f59003600480a1001a06d40b084150f6222343e280a1001a05740048b63029e059c5be829711761f9c10281d9169e2da40b48b8d049a06fa0b3c00d001202845b6815d02ce09ec5a580ab169e08160e281be82cf00345ba80a116da059c5b481f906a610543d8888d0fde0d020b3c00d16ea02845b6835302ce213c0b080a116da05740458d970ca235ac3e0841482cf05840508b6d02ba081c10287a282c300345ba80a116da0b5c0b08b7d06a6059c5b482f116ee1c5c20a41e58502167430a41c58b5215120b3c00d16ea02845b6816116fa0d4c16b800916c6053c0fc8167082a1ec43d9888d111e1f143e787d1038a2d9c11385e30b5a19120b3c16116fa02845b681f900122d8c16b814f171a17a424581c482c30b5c0048b6301422db40a782f305da2da420a87b1111a1f140b08b8d03fa17a40e24161801a2dd40048b7701422db45b48355082a1ed443f87eb06121cac3d9888f10a61ec444687c502ce179c5c5877d03d605820b3c0a100122d8c5b4815d029e07240e280891b22151c3b94161801a2dd42f1853f0a82179c5c586290a96161c2bf8b8f17121bbc32285be814300245b18b4b0072059c050814f05220b5c1798b6902c202143d8888d0f8a07242f385e9171607945c64291882a1ec444687bd06862da41488b908687059c050815d00122d8c0a781d103a6008c045855d0bee09243c28b4f171a09ec5b3821900ae05ea148c16705222ddc20a87b510fe21843d8888d0f8a00245b1814f06861f5433b8b8f171a09740b48dc3169d0d0e0b3836906e50a4612a816706c200245b1814f16a62e441a18b8b1b6e1ecc447885306e61a245c482910be90d0e0048b63169600e4050815d0ad21a0c3a384350c5a1ed4208887f0f26025a0f2c66f1b79060e3bf87b482cf0fa40b382d716fa02840ae800916c6053c0c18b6908962d9c0f283430f9d112e0cc800916c62e242b8818316d2059c11e82d716fa05740048b63029e0a740c585ad171a17a410886ba853b018c033813e8307059c5be80a1001a2dd41788b77069e27120b3cb7d014200345ba815d0012060c0dd816716ee0d3c1f489b705b62da40e981d11176022c14e813e82cf2df40c1844b001a2dd45c48257171e1bbc0048b630ae2059c3d9888f10a60dcc5c885f580122d8c2b886570cee16fc2cb8b8c86e7028411843658be2074a0b3c00916c6053c1b28166830706645b3818316ee2e44050868906e608c20c1c15d014207940068b75050200245b1814f082a1ec444687bd030605f45b4859d171a17dc0e9444b86e62e4221ac00916c6053c12b8255171e2d4c2bd8db487d32d741bc8b90852300345ba86ef04ae2e3a0eec5eb03e505a62f482130112071a050c15d02d22da421a8b670142018c0ee8b7704520fa4305818a83bb07740b48b691b7e0a421f4c1dd086a2d9c0b48b69001a2dd414b8b7d07d22ddc1a782db047a27b20eec15d086a2d9c050806303ba05a45b4800d16ea2b4c2fa8b77082a1ecc3da888f10fe1f8c3f582290456182c0c5827b052e0a7414f8b7d069e0b6c10882b906122e343768b910e56193c3b8844b097214c45ae460b882a1ec444687c50b5a2e3445b877916f917d60b48b69169602140048b63007207a45c585e70aee10d45b3814f02ca1ec43d9888d111e1f143f181c90bea2df419f833b03322e240068b7504ae0ae43778b8e8beb05a45b481e91716179c0048b63029e2d2c04287c503920b5c21a8b67052e0d841a540a1886a2d9c0ee816916d22d3c0508213171a16b4115864c814305a45b48089086a2d9c0ee815d00122d8c0a7829116ee17d414b84150f6222343e28799038e179c2f48b8b171a19bc2d6864f031610dc02880a0882b00245b1814f082917d60048b63029e2df416d81c309171f141a1c88d06862d2a148c16916d200245b1814f03d22e2c5a585770bce00e414881c6886b05a45b4800d16ea00245b184350ef22d3c106c057041a053c245817f0a7a15040b181fb0759122e0a787bd0f7e223444787b10f8e058c29f83ac886b00245b1814f16fa082c14083e916ee060c44687b1082b10d40b043e980122d8c0a781e917161d445a543db90d21fb20eec1dd16950eb6044820d038d07762f1816916d200245b1814f007202140ee8b8b03d217ac5bb8b8d07d21ec444687c50392071c45b82d7041e2df45b3829711750bd63d288690f6d077600481690bfa0cbc0f941cf8dca137c2ef871282d300340ae800916c6053c0ee81df16ee2e2c5a58577007205a43da87b710fe21a443087a505ea10545a983ad039e09240118015005202dc13c81d90ca2032c2a685e3171a12041ed860b0c121cac32c86d917221c045c443db8822106443243ad80122d8c0a78577007205a43db886910fa1ed443f879302ba153c2ae85630d321a840ec8b8f0026) (ReplayFast.packedGroup 6 0x26ba704c5670816191c2264e07847a370c702c2fd05f61c9c0f048399072214a701c2f909f505866f5816117113806021807e847f155c36c40f981f208fa6ffcdeb02c235c22ffc5ff0e6137f624f86ef022137ee26a87810d96030c3bf810d071e37e624f83d29bef17f43314d6b8d5635aa5c4c2b3171137d61db844e9be7134c4d74df1813e302a6f7c3330e9d37b6204842c9bd703ac15981109bd30ec421d4de7905e214a6f2c047074d1f5e2de87d69bc7136c3af85349bc3136c3aa85349bbf0c843a74ddd89fe1acc6bfcd6f1afe121240dc391090e106c40d88289bb7121c2e3883d0a511e1e3c388749bb3038c36c40f781ee00aa6ebc6030cc521a626f85df10d20fea11fc23f018137562c683a891231014226441589861acc2838489082a171c25088909ba7136c440c5110a6d0f2636f84c308ee1acc2838d711102220c41685c7079212126e7c403087535b627f86b3113714a46bf8488912703dc060488f892e0f3413c42e585ca203a004c00d001209ca24ac18509290f461e886f0910b16f41eb4873906e21cc442838f0d56125a446c6b31ae1221e088887f8f7a21fa1e8c49d07a122162de86f890ff20fc11d4873902620dc2de83d1093a1bda21cc403087121ae2da81be90d312cc389486780960ea242fc41f09f505be0b8816f1061216e372871290970edc1fa48498d561cc2422c06109711f4e35585fd0e6114b628f8d6c889713fc225436382920d8a0b2c57d02c90eb62b587d286cb056c1b2428582a20eb20aac155050905ee0a8817a8477147c296423982aa08e211bc155046d08d60aa823a838f055411a417f82a205fa0bec15102f9054e0a981c68387054c0e141c982a607221ccc38507310e6e1c2839a873b0e141ce4163829e058a21dc5210875122623b8488890b11dc242452b8a3e14aa21fc521087d10e62908438887b148421e44ed908a13b240bc845102d003e43f800e905f223c4174803911e200a3d9c88f0f6520e6447885e903721cc40d479d90e61e7241bc887110920664498818901f226c40747cd91361f323f8c7f110d520d63f8885a90171fc4405477b90721dea3c7c8390f1d1f9643487e48f4b21a43d24549911a15221dac88d0769075e44681d690672234433454990921522417c84b0a9113b641b84ec901f20d427644a39066128a406c82f09450ed640683b48ef7203c1da400f8ef6003a6e6c59b030305440c045278a3e149a247c4d30a26123a6e5c14101e204ea6b8c6df1ae11f560a587d485e311e41784dc5807e37120e2c159038905a60a9816883c3056c0f041cf858a073a6cbc15b1b2d19460ad8650874b0e241d243ab87120eaa354c47d0d51030623f80c0831705640c541d182b6074224bc479092d124623c8490881f0e3420743a787120e9a1d4c38907510f0e1c583c283b3056c0ec41d382b6074a0eac15b03a92dc60068b70849305741244d8b89b2362a6e1c349139d05360a1814c892713542494dbf8c063422249c51708f2038c2494dbd877212e26dbc6031aa11b46201841a89271b442494d658992147c08887c11ac936d626487891add36c620284308f131e244234daf81d60a324d7c51708f2038c4d74d91876e12e26c6c34901fa0a9a6c5c50d08c614da6c4c7ff112d14a628f85289b0f1b7c37a4d7d8a1a11642154d6b81861e126b1c7210e3e159a409c88710252e3e3e0810a8f571eac44387f706b1210e28788429717143c3ac85388fb321fc3ec47118dca1b343884b898dbe1bda36bc4d70dad2dd640e8810890f11dc2434b678a1e2d8e26e81470a711f1e1d883d48f3720743cd478189aa1f1a3b9c00f10721e0236bc6d70ee52d4e0ad8dae905711dc06184888fff2114415479f8ffe1e7a40ec89b10392d2e391831b0d9a1d2a35fc5a30c950a0e391831b0d7d044e0ad82828217044c24d810a90871d644214ad58fbe1fca568c7bd0fed1f1e23c87c6891f11e4247429188f20a424f6c8470ffa0d7a438c87310e11f1e36587c68ee711e428a8772935315143fa42a5899e0a92072c9a90de9035607280d4939f03f409f485588f2145c42a42a5821e058437a42a3854612dc15247d78fae1bc24e1c4d7023526f627982fc936f11dc3598488935f1b5c24949ab860a0d623eac4dd01ea0b043ea49a98b8e220a4d2c4791b9d268e23b839109091f7e44d87de9123220c37a43638a2203c426e813b0a720d8c09645af8a2e16ba416c89b105a128a43ec233051121ee34c835c90f311e46e6486588f2215606d84d70925210e23484d90a691ff63ff87fc8c2b210c1828614904f03644104825843e0d72410c51d066604aa404c87310411fbe03981108ebb1d7428785388fdb132c2de86f68fb711f427d47d7893a0f523eac0d902351f3e039810c8a4f131429347c78a2a124a3e2c10f0f8320fc3dec8870f551ed63018d5e8f5b1b8c370856681ab035401547a38a3a1c8c190874a8c2b18541ac4799863204ba3c2c4790925123e1cf848e8eff11e4247477d8a3a1d8a3bcc84510851dce06d84928e230b0c388476386661d2a3a8c2af06b91d1e36186cf0acd1d16110835c8e2f1c7418287348d7f08f417e46bd89c6046a0a6c34702991056261847708291aee6b783590d33210c30ac8450ff5035e26d80d68c171b9407e85f5847a0b0c15345b181b2)) (q (ReplayFast.packedGroup 6 0x36c43c4f8581b20b3408d4f83866604b27c0c5170632038c0954f7f89b2117429b4f7d8d56144426880e30f093a462828e909ef703ec05e802a9bff133c6ff4f458be23d126f5c57102c5263e74c898e9bbb12f46ee4b89899e2e221dac4cf1bd50e1e1c383b49edb0c9c7b6448d8b1a1232782c40d1e09074604581d09bdb146c6f64f7986920a0a0b2c14f02c9376e25e84ff1bb53c560a58f149bc3143c6f04ec588a611441df8ec49eef05040954f758a4e3dce42088710ccd0fa60a083e88d4309e413886a10db13dc6391851909f53dbe0398e7689230e2428b80e3092137a62018de89d4f0c147534f6d8eae3dae36687489ed31d841c04f678a3a04b277cc5171df135f61c4838d1af93d9619183809ec70e2477c4f618e5213ea7afc6b310953d7606c81269a93352466a865b1a953d6e32684549eb325247abc639118d3bae77589369eab08bc1c041d383a607b26b9c4e107120e2c2ee8d729ea714747a8c38d08f63d3e39184fa9df3135c77c4f4d8c3a0cc43a44f4b89aa3d2628b84909e8f138c23d838b0dca03d425c4f4583be18aa7a1c8ed072223ba7a0c925122a0e4449a4f3f856a3b3271cc3171b1305ac139484b8a0e3624244473988be212a246c48d07551cce2e68e3889d31ccc27487389e2b144478a4d6d898e35b279ec67702413cee12c82fc9b4b05740ad830082a305446d24f399d7616fa11ac69b04690bd606482f506293cde3c787b88c0f1eec3c186069d0317a41078e809e6b17943044f3390ae3c9a172c24f025d0b8e17182e49e6301547924f2f80aa0602796c5e902a53cae0fd82529d7b15c432e85971d7a058a794c65d0b2e1702793c05704323c962ce817e9e47195c7844f218c26159a0b4cdad07fe05a278fc0570b3605fa32ac5f70ca93c7633a81209e37022c32846558b5a195278cc8350f853c5e32b81209e2b137429c4f1380662d820f0c5f103be0782788c5771e1a36ec3044f0f8b2e15c475e8f0d80722d82785c08503ee054a0a4c149024d10f631c843c9e1317ac313477f89aa1454365877e9e0f19241de844c9e0b028c0484e178a32385a781c3ed0b06011c1d54f01898a3b3a77fc4c50475074e0fa81d29dfb17543894efb808e160c1f683a898c717c42c581e30c55317e6318c390cbe317a77cc0db09213bde0ec81ea9da3131c768823a9deb21c44204ed19da22102779c3c50bc13bc62c4858d0e913bbe13c8eed817e0922775c9390b7a242a5d1c03d008200e45d14ee98fd636e45b04ee785c232b2772c79f108d3b8e0ab815b18d9142e28584d10a713b861fa81b307ed3b7e0a1812c9dbb131c2944edb8a0214a276cc0a5014600aa76bc4c900e608ec3e08dea90b320fc6b3477b870e16643bd88590b813b5634b84470d1d3b4e2a6864e9ad7145c3bf42a5906e1ef46b5429189a6123c14886ab01860a92768c8710cc53b3e28185289d9b133c0874161899e05826b5c4cf1ae235ac08742a58dbe0a92765cd750e993b2627982fe9d8f08140c54d779aee04fc25a80fb089e3b16206802a9d8717bc2074c2b840230aa760c71d0e690dfe66e80af17a50c4e189837e9d7f2d8475ec5c11d7720d43dd4eb9895612d41fd4eb78ae22d8442b817e913713fc44d4eb382863aca75ac17705193ace28e832d02553ac628c86250e993abe3c788589d5b111c2374eab880610f207bc0fb01ed2a9e553863914193aa630187369d4f180c38e87369d4b0c4c0954ea38dbe3a1a750cdb90f253a7e36f8a509d3b18740fa4e99898e3a6274dc04b10613a6626084cf1319169e2d385a509713a5e27f8488931f263c2648aae9d2b115c216430d82c6060e0c1830c8f8b1f146b34e9381d6043a748c391090d3a3e36f8a449d1b1bd418485289d17133c41b87bd0dee12840874e8988c214ea743c4c101cb1acc28380e4854b03ac1524e8589b214e2738ce7107e93a0e3c186089d0337240a946538c36194a73fc6b30de939f6009807e903712fc40d4e7b811600aa73cc5b5043a199a73bc2230165381611e8e049bcf379c2e14e7584ba04ba3d3c7df0f4d39ce28e8b4a9ce3011c4184e6f871a13ea736c58f0db139ae44683091add39a6423879f016536ce1ca8db29ccf17346b14e658baa1c3a0b0c0730b7a05820eac5fb011e0752731c0c3025d398605081109b67075c6d94e5f8bbe1c5272ec1431389396e28d812e9cb32d8472bc80b0f7539562ed870e9ca716241d44e518b1a0e92727c409086539363bc85289c970b3408b4e49876e1132275c60309d6106a723c8970ef214aa722c403101d390e2c683aa88730ec421c4e4189fe12f41c88dda9c7f0eac2c484309c7b388c3a74ddf8e46377a329c45b0ca538ee12386a89c7317542b34e37880a11526cdc2711b3609e2404c809108138d6078811e9c6303647184e33876e11ba718c2d1022d039607284889b1336243984e2f814a04e2716c81307ad37d622f8df49c5711a428884d90a6d38a640983d289d713ac3984e2784d2098c0954dfd899a1aac24b838f07ae37f41e94e25893e0442711c4f9086538860c386e90b65387e37287149c3b011c03f4e1586421c8c70a4e1b80b601fa70cc2cf0e29385e6b184fa9c2b1d343a584fb0b0e17bc315482b8d5620aa709c2cf0e25384625086f49c1f12cc38a4e0d8dce09043544e0b89a2) (ReplayFast.packedGroup 6 0x4ba064c0b9019142fe85e8e3308e542f626f84db08e542ee20584548047007401180a6a173197432f8d5ca16f10647884ee59dca02c285ac78b0f5e3cbc2a182388387070c1ff817ca167337c3778ce69f4b337432e8d4c900715bc0a8839910061efa79dc08b03b1306602d807f0026029a24dc49b093e0f525d5c26b1e752e8e0a18ba2820b133424f810507a92e8e28b80e31f491bd626782b50de92e7e02b820102fd00de5d18037173e00fc5d54037806e00ec60c4e458a42140472250b1867a1d12857c1451c5542b60a2813aa15700bc2b584191eab0f3c1cc42d385a63d52842c339135539b611289ed0a5509d673682749fbf140c2954e97897a3a5a7e9c4bd210938ee3738e3a950f131c5434ea788423f4a748c4bf1d2117ee2fd8fde91770a5c17987e7117607626fdc5151bf50a9615982a49c2b147470a43c981d60f22148c2b305211b2e2848ea6891f1b2c2474e0f894e383a854c5ad02cd410e8218846a14f187c219431d863a396a852c5db0e29428e3718714a1430e341c4843297e32e6c0578bf0a13f1de4767508f877a113a7d8c4051f6140c625e908e8c8f1c9c3239030a13b13247675031880a116c81888909d7301f475c48858722221275cc4e11d72047284dc0a916fd426615f81bea12f05ac4e5509582d626b2439c2b510e5424e2048090a12318940f94e6f88f639ba736ce6d04e1423e3558e96a0cb0cd4832501f8186407a846c5bd0cc1422e219842f080a11c2215c61b08ca10aa755c15d1d5542262028450a10f18943a7473786e61cda842c4ff0909420e23f847d04914206202903108a941fe2418a42a0fb0c6472d50478bba0fd2443c073110d21ce26385bd047620fc8238872a0f7346c3968d50a0f318cc33150778186376a429c80310a5403e28b900e81f3034c07c47d780e61f5a83ac51b0c4607d42c884329f3f038c7cf5065880a1474312874d0e9210c422b9064a0e701cc0594f079e0e1f6a838c4f908621194832c4f920ca04ba3edc5671b0a1f6a837c33301c63f8a714ce290a4d41b62de8f74a0d70ef425c50698b1220c2831d0631885419e2bb816292db0ac415a896ca0cb10cc246c04b0919418e61e83551891393672687fa85130b8c14450619dea199282fc15d02b60bea778cef1106141761d883d2a0b71dac621505991121de481a50578d121dc273fc4c11cfd0f4635983d089d714242754e3f9c7e10b26f5cdeb10ae373282ac3030259414e3fe8824a0a3141c827c6b30e2d413610f80b2a097154401550498a3640f2823c0c31d1541160618126a0871ff41ad5041844a0d6a81fc50d08ce14da81ec319025940ee2be8b60a073144418c812aa06f180c3598c651f8231a281ac4c71d9d26de28389b6a0670c740965031895a13ea817c5070e2d26a6182871d13521cd2816c4590a6d38a6714883ea057146c0964e8d898e3a32708c49b1c210f4628283910b7a0f427f3c2cd1fcd16c6288814b0b6140a61c88a3ea04f0ccc7f3502597762dbc0548bf49b7b1ba46de5023844a2af2810c21f1425407e18e812ea03b16241d2501b8a3a406a1e8c4cb07a1406e190812ea0331b543638566a0170edc22e84d919b60fd42c6900b0e9d20a6199874c8a6b136422e853487a3121441485c7102a220c1e84d959b2a1bd280bc2ff081f17ec2075015843e2572809c23d1c71404626c83b708ba0fda807c31920191e1e1118786a01b038c0974e7182d6271266dc45d076e13647388cdaa01716242bf83f4a0131fdc1ae50078b6a06ea802c32f1fcd400e29983fca00318746ef4fff8dbe0ac437a4ffd89e604ba7fdc2790b0e1a827fcc6d30c421d3a7fbcfdf09f53fd627a84549f9b152c7e64f618ac6157c1c68f609fe715442ac85e0838b06d40e281be9eb715641c5855f071a3d6a7f8c4550cea113a7f7c6b315653fb60ef862c9fd70b2411483809fd301cc5af4fe782d609e2777ceef04e53f962a6854f0e513f8e28b812e9fc3038c0934fdf811e07627eec15702b607aa7edc5bd1a993f6625484ab05513f5e046840e936f13044db4fd58cae1d9a7e9c5890bde189a7e8c0410afa39641cd4fcf8be2189a7e6c5550c4d3f2e2f881d89f931cb46ab4fad895612a41548f891f593f1e1dd807907f53f160f3862c9f8706dc7ce81be9f833eec7d9429985360a6425c4f9b8a2e099c7cd4fbf93320acc5254fbd9986342c32e8d069f77153c2ae8626950f13042658a869f731aac2254fb783960bfa7dac5171f3726947cd4fb38b0e1b627d8c3bf08a93ebe28b84fa9f5b061401544978a2e125a7d5c297036d3ea630785669f4f08f44dec9bd025d3e96192812a9f4703ac3e24e3387f638cc1fc4fa18b123a6a0a4c325029135fe1c88d7e9f3f01cc6fe488f871e125a3c2c78509a6223a7cec05f03153e6e1e684969d57055c138414981b205223c3c6391d561e1c3314eab8c723aaa4d4c9a906b5336e26c845d0ad12b561ae8ad5051130ee6738c3b0a66336a7cccc471a4614cc68c4f97899e0ad437b4f95836a39e40dd4f938dbe28c27c8c32f01c2049a7c7c38b08f612e27c3cef909ae37547c34f8d9a06342420c8bc09f1710340484f8982ba0564154473f8a3a1cfc09546f98a2e3e22379ccb519e20b8468d44998de6126437c4f5f89823d7a7c4c0db025116c618c85b09f0f)))) (q (q (ReplayFast.packedGroup 6 0x1cc1d8809f01661e6c21f4c4d897e1222620c04b074d2e2e07587ee8627050c1894b8981863a4a4d2c7c11d25248e2bf86690c51247e34687708eeb20d42e0403f807e1dd2403c0b9216908d605c82348d7315ec1e790f30f6e1eec40388350d72150c2e14843808e394a3f6c4b30e191be62e18eaf00e912560718fb485e331a463086ef18850b461e2807e81cb0b444c382b501ca2a8c502821f05e22a740a284950a7e28ec19e8e0b0fda0d7224ac2f1153a0514502821f05a2261c0728aa30a3a0ad41a68a570676125454180730b622a7c5c58e89095642b409c834b18320afc5ac45b180e60ad42de835d0fee204c3de84e789361fba24aca050a3a210c7bf8a9f02422a5431c8c41189a0afc1a542f185a2261c0728aa3069a0bc477f8d6f150637cc54b42d181ca437455140e581ca0b4454b40e5892a039437c8986892b0504072898685a303944c384c10d660b4454e8d6f107a20fc2a28837205e3ffc52b90db14750b4607289870e56137406c85b105a20fa2072c72b0dda0d3415a84cf09ce2a5c359850701ca295c168902f092a225c44a8a9d01421ffc41b8821090a384424c8a830e6b0f3c12644e7869a1cd40a281010e561bb41a684e7104218c42858a830ed2118434680731efa37fc51d80fd0272281460c821f16ad139e1a6873481cb29bc273898701ca051439aca9d05e240d2072c4e7130e133c15a8f810a7e2a5c51d86b30dbe35c4072888901861de481c90351539139e18c814121b616c42d78a3b153a2a5c24ec6df0562416473f42f1907e1ef417880c301c6139c54b42f18e6a28ec41f87bd102620dc53782b5093a2a5c1788517150601cc3f78dfd1c211cd641f87bd106e29bc2678fff1d263b5c35580c31506269454b8e6b1b262a8a24ec6ed0939139e53784cf0dda3a4c51d849d857e1252178c0e3107e20dc53782b5134a0bc4355858d1ae21bd451d86db093a145c2698479108e1ff441e854510762074492892101fa2e246de8d91027e2a5404c843b09ce100427d8d851ac6295c38b8aa2892b29bc5508495147639ac551851d06661cd224acaa114de35bc42387fd107e1ef441e85c709fe0ad42638925123e248449180f92006030c0708f3f171e3a2c24380e701d216d41c78035079e3d54541880103ae2e24040802b092a12a47e35003907a15145508a6f1b262a8c359902f14ae398e18c83491f4d364e28e8333025d2e2619b912506b91cd66b7883f0f7a131c7318e9285a3295c551873505a22a7239ac2ad060a141c38e8d6f0d7620f419c854514761cd416186b315410b4615682d1130e364c51d82c315421acc5c4902e9b27130c84287f70f7a3a4c0618511028a04ac19789ca85a30ab416882c1154228ec26086b3210a364c7ff4b8991321ff48728a049043136485787690a711fb63fb87bd056a03ac3f684d90fde2a0a3f6c0eb0dbe1fdc3de88370fe60ad41908a97098211dc391850f17123ffc2da86ab0f461d6454f87ed1506402c54a85211e7e0ed441680c300da0ebc8018820854b03ac1525125843e2812891cf87074d22060a588809cbf137c37282c51cbd395e72b8164a2433804094511f81ee12e216ac4e305a944761d8843e9b031e7c3fe835d01660ab40368d8085ab0b5408f435b843e0d6a88dc2b12109446609c91178042009c05351158e3e38323a6c5190c4a1d32889cad1021514362868459085944262ef9108a22337f4061810b021a1bbc082510f9dca14aa886c073016943760a088269e67050486e4e678d9a0ccc3a4877d1e66399c387510b8296209a43cc0e310f140263de9008a187137c6c846bd8a36430a077c0ef0d7938f628c86251c79442626f83fca20f111c09050338a3640ca882c51d025d440e764812c854705740ac82a29eab15bc7aa400b8016001413f8239218f150c0c04dad8b3a17a410790c6850b1e2c6e48dad0a820a12880c141027143fe5cb8d59079e35125a7cb4f079e301a87eccaf079e2da287dcc9d043230325a4c035169143e62bf8626a1ef3494655820f1929420628d90809edb0b3473cc07d1b0138be0798e2e971f2e3c29447578d9a0e061678e54864f0c9c3ab8f6d0e1e0e042fe8e78a1eb02340534e4b81b2392a6e3cdc7012d43ce2bd8f12a1e31a3411850ef899a3a4a305c3490c1543b60618eb29f933f246ad50eb9cb20e62874c0310ada0f3c241839b10a7214c2e14f2f80663cbc42bc85716c1439e2bb8f0c8c7f080c31f502d8a1a40b27bdc13b027a03847bd812d01163b2284fd09f112d3936726835aa1cb0c1419d8358a1c707c413581eea1c3051429f45f58dca17d23aac4db0eaa14e286fc4db0a7314440a28538a18b140c2648e4d21890886110833b06b5220626e8880a1bb03c406c82d10d79436e1a48dca96971d4c5a550d98696372a86bc0fd21591c4626d87550e21435626290d38cce21d43bc823aa1a303ac159810ea19f0cd4118474d8e460c7c3a64e29898a0ec47144f338d9e15fc3874dbb8b060eaa615cdbb16c12f7e7998b6097bb2f7461c8c2b17c52f765ee8209841208646134bdd97be080c5ee50cd987a2f940558ba8a197196c79a469b8d3608e2864c57b007a2d8285ac27f21691f0e3e187cb218f05fc0028152a18b0abc8424e93855e3a4a3f7c4cd0fdd430e1948ede9d131d6474450c181c2) (q (ReplayFast.packedGroup 6 0x1acc4a743b1925a1acc4a243638d662442196c3630762009c010814d0286212c215832d014e04e42558491129e234c49e88b51cd624d2196c3b1065a1d6c0138143029a157c16b81d90052158c1248c3e88570ec416b847b0a223cfc7b043638762009c01080a70abe15643258143124e04f41b18949013e18e45f143b187623b940a2846712790ec6469842b129237c448283b10eb2119c19c82b1103e1fdc3de893d09b214440a28539109639bc41088b50e7e133c5c4481f844a0d723a2c2b106b9119e2158759076224143a284c70476211c4a4822508cd1d1645a8759120a0ad42158949120a1d64263823b108e1ff4463833b0e8910ae1d88d73116a24141d88759103e10ac263823b107a151416b847b129e3d84281904f0a2e24d2215c2b5098e0e241c6851d0856039476d88470ffa231c19d8824903f0ec4234893c9013134c6b5446781e2372c0a08139066e02646c044399db6202421c43b1922a119c1d887591be23fcc238876f1fb62522408c4711c7d119e1d8890508ce1d666f8894c8a170abc3f74467929205147728eb3122a234c45a8225067216c21d8c9051022231428882d70abe158c1d887590e5239ba21dc51107120e3421d43b18a220e241c683b10877119c21643b187623c5445a43b1899a37c449381451dca14e428584ab027202641d8891b138624ba1d8c3b1103e10ec2018924903f0ad440f87bd1716234a462c811120a37c448781451dca23341588511028a0b5c23d8f610eb2310c7058e271e99204648a8811118a249c2628edb107620746f4809f118d23164828df11172039448d48b99dee230224bc0e3092d204640889171dee22e2454c5131ec520466f88939124e1044235881111520f3c7258389004e00840538c069153249c6f88939082211ac40883890032009c01088a900fe2314053809f169d22a61d888a909960e2440f881307a60e4477c89289153100c1d88f569023100c26583b111520f54408881d1eaf10ec725c09f118922a60368073115205047254f5589a612427a3c6b311dd134626884909def146c1c4838d214d11a61c4838b09b211a48234d7f897a35fa6f8cdf11ded3c7624989289def241419282d70abe009c460822902d63bda61fcc4918620b8461f484b81e2009c010884a81af035c4824f0b8ebe25226f8cdf1116a0d3416b8f4721b13b9607e91189d9b124c4964e29844a25226f8c56305ae157c6f8872b0e520c144938e6f09fa144428b851b127a24d449290c511a6209c26f8ee5122a3d0435d8e41020e38a26f8c3890716253c76684c30eaa24f46b7883f108e1ef43fe8df112921d4c78585d909be0fec413806d11a603ac15781109e1714741c6847b09f6245428e810100320084039807f11822e4419a861d08d641c43a44df19be23b9619d88c69be3249c3aa855f0ab2195c3258027004208941ae82af11a61b340e78f57118e029c2388df09d9b0e2449a877f129d2dd649e88d301fa2dd275cc0a916f5270e03989c296eb1b945ba4eb3828e37f60789118910739fc35988830a8a40ba5bac4db1f1d212e0539100904f1b9407e8f8e8fff13dc25c47c7898a1f1a3e0cee50a51190e509833b14c11906538863913fd150632085410c851d7610889f28de318647d443478dca1dba193c5e71e1505860a1816085a702ac6004161868a27cc1a38345064e05841928ba30a060d8c39582d30e3a285450c8a0d059635bc41e8545135a425435e8229140a180c39886ab1dde15747dd81d282c305845094363864e0b4c39581610dda1d9c4d683231fd50c9e5d182d3142a05845098a0d143612f41938d6f107e1ef450c834713d63acc41380c321a225a2193c161142635bc16586cd108221c4193416182c213643ae8a1b17460b4c50a87c10e3a05845ba8363068e27ac5068a050dbe130428386b30c06212c39880c3112e22543ff8837090a39fc3788d71071e0ab42da8eb912d105860b08a0096eb1af44d6416182c20d8e06b8a1882c305841b1896882c30d1c4f582d302c22852169cdfd05a5270e1d88391080641745ba843a85a7050c16947c1868a27ca3b0c0eb05663b343e08edc85a7052416940df81be270a169c32505a61d845098969068e27ac50d8a19174639ac506476185a6284c75980c30eb60d1c4f58a1912d2131c15980eb021e1ea43de85c7107e359c5028ba30c362834818874885a70c943b082d29833055c0ae8c7502ae31ec1708ee296cf0abc85847d593c61f545b381452216382c3ac875518312d9e4f18f1d16ce27142878f3f865a3b7a5b3c1451c1626b419e821f16ce3a260758e8896cf2d9c4ac4957855e0ac44ab4f1d8faa26d2757cad10fdd3a2603984cd055e3a168048110983327844da895902c2277a3eac9e30faa05344e247d59d0a03f40a290d702720cdc3ea89ad043e382c1e2850f12b201cc2d889df0eb23a2460c8b5e9d0b1c444f046c78d8e445242ac6e5058a3a121f4c06d1c65036e28b80db10aa135c0a08e2707d13a1626d875f21490b5603e82d49ca703c48804e0b9872271a620c21f135930e670584d91bfa14447428f7f0a6e27344e282250cae26b478e8231188230e2705ce2b13bd37f628883251dbd310631c89de8f9f13343e741179882379408b4dbd82b2055c0db46538a32194a626c50718991e6e01a8f54887f) (ReplayFast.packedGroup 6 0x400187b10f161ebc3dc81c7161a010412a814f0f6e1e94003803f160a0c0c084c4ef1ce9040e1a68355160604d4574805717be37ec0c08b1503e616543378572807f09fc18184ef025a00fc0f58b0306aa397201fc13515d2015c0d88dcd1621001e5848af500da0e143068acb08fa11d423f812315e60adc176825704922c5c13d8483019a032c0818109000e06046e685a10b3e128c40a83d5007d0ade582800b01721dcc02b813515d109560d4800084731d3c39689e2838f2b7c0e387bb106a11e45878239159e3c0c1f38de51622390c1d584250b362c5c2a5854d16261bbc2df86570cb2193458a423982f6000211bc12315e9071e000804703532b3c0bdc0a915d202ee09a8af4800300043df87b300070c5456f400196160a0423c80030f5e1ec40008dcd03022c4429e8b61008200cc5868f03159d000623c800100aa2d840c78acf0afa2c447818b0c80072c2c140800302fa07fc58181c715e9000e11b8b091616079458a8281095e0ab4258817705562b2c27b84f508ea13bc29e85430b3616842cf8b1104aa2c1411c81a90006001c05d80b916c205ec3db81ff06761f9458182b9056e19cc267880d0b8e0c3c1b887f4861f11e451489b7219e28ba12ac59b16222c2c0f28b15050212bc15684b102ee0aac23e847f0492095412b830f06360c5c5798b171246432458987b90c1a37140bd81ff160619cc1184dc588f201545678f03161a2b7c20c8dc4838f08dc58483711616079458a8281095e0ab42588177055611f423f817d0302001c0e38b0504920c5c6f88230838f2c2c14084af055a12c40bb82ab038e0cec518423796160a0425782ad096205dc15584f708fa11fc18182ff04922c1416c81c7046e001c8634e2786f22c6a6fec6770ed137ee11881b1162215c45ef8b151be319dc58d4de3894a13ea6cdc8070f192a865508a6e9b031a342394d7f8a96153432649a388f23eba25fc4bf134535f66be8d3e889312b422484fa9afb354420c8bd2954303945504d73880a35ae28d843098bf19340b381dc98bb00cc1298f3700e930fe2ce8f2e83f707ec0e44c358bca3c42603c41910410ffe2f4820f07fd2f8e2f4820f010a0ffe79883ff02a52f7617b84fa8e6f08ec2818736971701cc5c34b8981ae11842888de2970b05ac7e14b75828238d2461ce2911ea088c461418383062d8241cc56b0b2e0eb441c85c0900719e47564035806a200a443c4cd110d20860208820969f133c8684313868a0c4a5a4c5011afd01a62be8068924717ac49149c380da2d22493c1411c5d00fe2bc803e91d33d6c06b440f811e103a472cd7d01ad1f5e26587d691bb13346fd48db8bee3fda464c3191f4d231628e8f82910b130444247c589921f1245bc4c91f451e1e04f8786914b11ec7b0481b8a0a206a1cec0e31f3501a6020839c80cf062c0338068913f1c9471d489b8ae200f475f484b820e01d2412c51b0a2e20c2410c57d21d520262bb8b608feb13ec258813a8eb7315420c8c4e8eb315dc789473f896213ea292cc5f0a4a196c32e8c5c8a4b30dc32c8c348a43089c292817c88d315c445b81fb1e250d8e19d89e686871cfc49d432d82d6366a18ecd4d1aa219646a940d7865a23a406b831d1279035e01380210eb20d0c42580d70dda0d8c255814508d2144429c84910ed23a94061894f11a622d436f82b31d0e24d2234c75b124e035c4258363028a12ac1a18521207e1bb41c485630aa20084288853908d212443b288eb0db223bc45088fd11963d0c89086b307922e123adc363028a12ac2ac80210eb614e428885370d1a19d488b818b17ba231a3adc0d706860d3449381450dda157c2ac864b0ed23d646334363828a446218ec31d1096035c1968363114a227c46a814d1dae2322287c6df01d620b21b1c8a501ae0cb444f83630a1e23947aa88db029a39ac464450f8a1e37cc46d450f898e43b444d4363865a035c1b188db0d662394876832d11b635bc41f87bd01ae227c26390d1029a23221b1c6ab0712202218ec821063a035c24884d307123be40138021014e370c45a89151dae234a18ec36301ae3d44482893508563d444a780d70a1e03946b680c30639143e06b84c71db620fc41b8fff0eb6234a1b1c51b120a249406b84c71db620fc41b802700423d4c2158fff0eb2234a1afc36312110d0e1c6847b0a1e3d3a06bc825127a051406b8825129a0d0c4628b75129e37f445a82af01d61444737871920aa08941af87f50fee15143de87ef122a362c49285091d51231626d8f0b0a71035e4a680d7104a23cc0a18825065a231446e44c589922d9c34c8eda8873131421c48c18cda19ac5e980ab19b920964108f53129a20944a7832d11d21cac460852308de270c462876d18b5231601380211189270e0a189050e5615442af88c10c4e148c237834d124a1db46db894891832304482832d11d2140c295875b107e1ef41c4838b109622d426488d301d60abc3f78111122a01b42ed891b89be0fea466c21f0ea30cf43a848c1904222960138021068a050c4524825909622d44108021004e1d6441088250992050c11d883f0f7a233418ec31d1181233606188d31d262412462c345114b029c09e4825904240cc4604821865a23a23adc02700421d660538dc2865b37c4196894c8e7f1acc4944467914a1acc456442b926a))) (q (q (ReplayFast.packedGroup 6 0x3c2201ec57b16c100c62f480030cba165c3e587f10c79000e0fe8f2c8003000457c8003035600c457a812315e600f45868b1100022be423c84af094a09b412f8b17160e1c4c24186ef02d6274a01ec47900022be43f4803f000500c6001803100022be4277816b059206440d5812f16222bfc583800115f212bc25884a504de096458b8713160a0aa4377827f1365000e00181a88063000c5818b0900022be405d8265160e0d54738400380022be40b58003159e000457c803d04de2bcc018818d0342069457f8b07162201542cd80c9161a0f3c425878d0f16060413f825b1609032602a800115f209bc579803108f21fa41e2825b1096366c582403d8006000457c84f708f212b427784a5162e00f40c681a1034a2bfc5838b110ada1bbc064816f0fd20ff41358425161208e458940c99622166c567805500022be458683cf0b8621443c5818104fe0964582403d80022be401e81a1160d00f60018acf15e600c40008af908f2041c0c681a515fe2c4402a859b0ada1bbc8748b0d0fd20f1437c40038002068c57c400180022c1c06481ad007a2bcc0008b0704c2000c0af81ea8207166c5cf403d807a2c5c0018001160e057c0818001160e06b4064410384c607aa065c04720d100f60648001160e00f458681ad0192011c001815f08f2032c01f83aa819716240f740b98ae2166c2e0403d800600f40818b110ae22d843db87a501920004583815f090606b406580b9160a092c0f54103819200040d98b06819303240818b03000206bc58340c982062c0c08e8acf0066000c0008b0702be2c442b882530f7620d40aa83c5161e2b7c05480c915d22c4c0f9836d02f6071c2df8b1b04ab1bb4346876e82f7195c32c8471088e2c520aacb11159e00cc12987bb106a15c40818b03023a00045838b0f02aa2c542cb85c10b86195c3768b1b06ee1dba0aacacf02aa2ba40548ade82ab040c581867916222b3c01982530f621e2c08e800300022c1c0af84ad094a111c756847107f62b7c212817b03e62c2c0ca8aff00aa37341438154819311e41e283cf161a109480e40039636000c12b8003019208c20eec8530731071e2cd819515fd06763849056806b0f3c01a40c980060004583837515e902ee277812e800700045838b03000602ec1318b1681772c0c05d80030666278a05dc003017615ec0008b0702c61ec43db87af0f4a0984579803d019205561258b0481932c1c1308af316360dbc4e280b9046a1a6c06480cb218a1acc4ed811d828a2bd205dc001059e2c1a001c001160e0b3c5848001160e0b2458d84f709de02ec58a8003162e0474395874f0faa19ac3b7411d9636278c3b4872d0cd62c4a001cb09163611e40008b0700062c4416489c5017615c40b187b70f4a1ec43d78af5159613dc23e84ad094a1aac08e89e30db21dac182858d04d209442998b0d1dc22bcc5828301008226e40aa89be823b2c5458382c916361cac3ea876f0cea2c3a05dc003162215c45848001160e0b244e281630f7620d43c187b70f4a1ec43d78b1b159619742cb8ebd0b7e0afc166811d0d5609a41288af3160a00f405d81558172278c18280c9019605541e48dfe823b2c2458384f708f213bc58b811d13c60c1435989bb05ca0c0208ec4cb16362b2c27b847508f213bc395874f0faa04744aa89d1149a27640758d6f1b6a20ec1e5850e823b1a0458740bb8e561d0c1d68b1280072c6c0008b070e12000c57f81b305922b3c01980bb162a080c79887bf0f66094a05dc6710ed21dbc39587d4800700040ce8b0680032bd40008b0300062c241aa815f03d63972000c1c7023a000457f80bb162a16b40018b0902be13d42568255069e2bd45858b1b026a19dc227864d03ba43c212ac00115fe02ec58a8197159e16b40ac82ad08fa11ec25684af094a09542f585670afe161c2c48b11162e1c4c58683fb0dde0f3c53442558006057c0f989c4823b047458d42378bd6193a08ec0bb1e7a2c5205dcb1b0c66047425684f508aa08dc05d8003161213dc58582ff069e294c12a833f13fd047658d800115fe066458881970b2e047432b8659161e2c4c57a84ad094a14cc2378471084a0fea08ecacf0066063c3dd88350ae2000c156815f08f212c425285bf0b821bbc1e283cf162e2c3c586868d1ca212342128af3023a07cc083895484af1a34587425580022bfc27a84ad089a06643468b110ae2058c3db87e505721bb457a85330edd08de1bc8af4838f389c57a4003855a12bc25884a515be00e40e38acf00062c440c787b70fca08dc579811d020e02a45748af5026a2c2c12a8257162e1c4c37782bd05760cf44b3425596160ab425784b1160a0a9c13e896e8007000c000819915fd071e0018001032e2bfa001c00315e906a6581810395be02bc567400380062c0a01fc3e7161d000e56f80ab15d20cbc72e8353026a2c2a000c00108f2000c2be8571161a2c4478181a915bd000e0018ade800f16046ec40038006071c58680410f721edc3f287a50f621ebc3c5800102be053c12a800706060adc58b803f04f62bd4081830305721bbc5888e5d036207aa01fc255029e000400187b90f621e2c3d787b70f4a071c5868041000e0ab40af82b708fe11f401f8b0504920b5c58b83db095e1294183830b069a0d54395872d16062c6c589868303621c4c3b442b782be) (ReplayFast.packedGroup 6 0x349431d843708d518ee2f28d1f0b2e2dec4008d17079a31ec3ac863b0f6120062f285972156200431dc8330c751dd60428083146e32aa2dfc1170a462ba22d0c4191a360f9c68b43cb9a4a2f8c64a43c79a4a0bac60043bf842e3cc21abc10701990c4e1408dcc848f348c0c2c6851a35045e581811681ff09ec02880ff030a0efc64a806b0362068c68f8deb18f5045e1238af3022e0d246e18b0b1c0a08ac66582bf06a50b561e2846a822f091c5798117045e0c4a08bca7b048e045c79982cf19f60b5452389b085ab176c68f86ed0cae047c0b5859518f60a0e2b88774822f091c1418cfb12da03c40a085af1cf2045c68b8a3305622a2a141c2cd0cae0a0c16a8c4119950b561568b31166a08740d681a1035e06545bd8c7b1a3e325402a80330ae2166c0c787b10f761e2c41a8dcd02a216fc2e0833d07960d5c3f9850f12a50a0e11590211995091e57982d515fe370c05280a30692417c1e382471cbe2ba2123c349050603e415f88c912ae0384071824720961b6216acaf3132a1684078814105aa2ba22d0c9950b420b3c67d8a4b148f0abc4cc49958b42408c4ca8a4712da33ea523c3c702d631ec66581ad035e06545bd8d1f192a276c2cd85710f623cbc3c58151067a34446248135180202a45e3499581e205047b68ae88b4329ec1e38229062501662d0805902fd25b64b68995055e291a51bc1e1180128ce51b902914652bd62238d8e878f2ccc70a83c695e72c0c5798ccb15ea2abe5578c0095e72bcc57acaf50c862c2257acaf51617053453d4b099a2204d46244af395e6284c6008d1b0cf2349410c8c95032e2c1e75c8bc6960b065c64a4acb9a2e2b2c5e34af395e62c0e0a28c4895f317e479d4af395fe2bcc68d4af595f22bd2579c47315f22ccc57a80fd0f962bcc37290bd1b212bce57a8a7b13322bcc5604af586962bd46884aab955618e45094aff88de346a57cc14318912bd65308a4b067e284a557c0ab178d2a6607582af1d5e0d62545ca99155e0e445454af3856a0afc67d4aed8bf613ea1e3c62d078e348a574c4731a35215e2b8885693b302bc5bd49c98bf637421e3c9c913c5000e1e380029393276430189c895bf17e439446e780e6133440987bd1bf21f3a123c6e7048e363256cc09f1bd12b561168f688ba305ac11581b882db05b42e846f78dbe0ac437b4923847a248a567c2b10fd92b2e20c8d22955b18cc7104a698676280252dc225145f087c50a421b8c72086a18bc3170de208ac0b581cb03d920e632c88388c7f167431f4a0f8d823b120bdc6cf02f50dde19790c085cb15ac172419d86ee06724edc033031d0aee20c82ba87931c941e444cb89964442460d05f1ef5219633788c08b630b3c733450f899e143a131c2250b61037e432826301bd1ba637489da93db286c19d8a6693b712cc3738e0893a702ac5a849d1999e02ac60249bf847a36324ddc6e920d5111622284b88fe30e2c1c687f090471c0441149b9849e098417d47578ea61d5a4d4c33b135126ce53189f30c72296a4c7c6e505861c4a4aec44f01ad255e15f9012905720ac1394955843e283a4a8c6e30dc21bc2491c317124524d64258a25067627aa425c33d1095047e115811e8e73176426f873892670b1472a426b8e461b84122826a86630cc46c4492382d638e4415c82b04e1224622c889090a71eb4389484b867227ca3eec187036d1eae3118f208ba3152c2e88fc286a734441a98cfa851b08ac14647759e72058a2a3c5471d9d193e2ab864e8437027c10d80b30cca05dc0369006820b04143e7443d813e10f2327c55d0c9d0db615787ab1d250a3630c85d10d2d05e610f84cf056a0cf407586df1d120d741b68d950fe61fdc3ef88370f7a0a347cb8e9302f215b411a87750fb9207e31c809f223913b627687fa854f1b9c153411f8bb62e12079c0f3023d1d2e5538ab486f313e417e436b89e213e43a5436786d6332c1b38d1086d70dac1bc47ed898e1fb21adc33b06b51fa63f4852a902b13cc27c842c901b24d4499802a8feb08b47b2437986f23312184c3091ffd163e2c2858f0e251fc622a80d68fdb08ec34c881e8a7714440a2853a8fd3089482147e5844a27b23e5c14118910c8e19181d2828f2ab431c8a1a823313740a380f10231112603284ad09f6112487a40699cae01a23c6c4c9171d1df625384a90b651d6e5d08b47020e2eda37cd0b319851b16391830083f31b1464b81f919191b160fb81ff19591b061c5838d089a035a34dc4a70fd912fe28284be8ce7145438f86c50e950dfe1bf8b908c1308740568bf0847f152c11f459f84520dea2c0ce691ad1150e281906c8a7b028c6bd42ef8aae0bba23ac519210d0f2612286a8875b189428c908a86eb14dc29d84db0ed10dce2818e470d950dc611a815105150dbe6e5895c86db087c19e8ad483ab075427d431b99ee33041a88cfc819303244ab89b2861f40646b1877c85db133440987bd1c4a0f4a175c05b088e0ada172c6591e690aee2ba803b07310ade04580a684fb30cc5ae80af174d09b63c98db9031d09ae36086a884bf1894065425789aa0eaa125c75b174d08e64c78e99097a130c4ca41ef9a2233ac1758caa838f0dcc39841a980c63b1a0c0c577185618220bdc2cf1df9057e19e8a1482ab0b5c6cb411d95da02a456c40c9856a255c4a8403f8cda)) (q (ReplayFast.packedGroup 6 0xea201acebb1e5100be0bf802f03ee00bc20880c901fe05fc0ea81e703462dec337858b0bd618a40d28d1f031a32545998519033e32ac10e8d17006a082c11883671891075663d8d1b02fe03fc064802f08222ccc21284271a2e2f1c0cf8cab03a306147508164833f17ac33781df06ca07543918d7f0c5105fe0bf80c9033e346c5e3825b0192054c07f417f98f600bc06480ff1a462f1c01c841121ce1ee43ca80970106300468d81538cf2441a089c04102fd03fe064802f082203fc08981a316f6054c68f81d1192a2f1c0548c0103c243dc01a8d1703ef109468d41d181920634089cc7b005e10440a98d1f0ae2044c6558bc7022f06147508f0c822731ec0a9811701fe31ec68f802f0822044c5e38081007209b404b41538192054c6558d25036206645bd8c9517c62f1a0a9c0c90362054a0bfcdb92075054e07f80c903c22c1c600411781fe3494064802f0822077c5e38cab0eea17a40c287930f2236e46e4815321ee06640e08d1e81ff348c06481171a3e05fc07f819f83462dea07fc17f1a4a00bc20882e510c2201442e878b01922ccc3cd8d17033e32540a88f271a3643dc10b8c01083a108c0ed80ff1a21067e0c680c882ff05fc6924185807237020bfc02f08220b944308db918f6439c5e34117819206940648d23022e06c45bd411798f615dc692817f022e32520bfcf130f621e2c7988f27042e2c2460041178332032668d811702fe0614022802f178e109468b803b084e332c20880c91a4a19b40d58d1f0ade067c6558085012e08bc3c983c50eee064464a81031802111c70d8b6308e1067e0c280c91a4a2f1c1428cca8193045c0bf8185005e2f1c2128d170076109c20f8ccb08222ccc0018cab03c6069c0648bdd03a20b4a001c0850006025a0bfc117005e2f1c2128d1702fe1e4c6dc875882ff05fc6928117005e2f1c2128d170076061466584110156025c600808505d632aa0bfc117005e31ec5e384251a2e00ec0c28ccb0822067c68f865d0382165c3d887b90f661e2c3ca87d10156025c6008005189204d4688820702fe089c64a819b06a5067e08b802f178e109468b803b030a332c20887590f621ee43c587950156025c6008005189204d46888207033e3c9464a41179a36348c1238d1f0ad6332c32f8117030a00bc2088bc7040634940c88c950b3607dc655828585d60b4a101cd23005e061408b82471996347c32f84110bca165c172885d0f1637244198191192a080c0818dad0c7e05fc6008cab086e014415b4247822e06ac0c24117822e346a0fbc5e703ee3a0c3e141179a46332c63d802f08222f1c0fa8039022e32541238d1f0cbe070478887b90bca179c3ca8d251956025c0408b52822f00e46658577030a00bc20888090f621eec6e48783064e045a123c19f0309045e05590cb078e32aa07fcbdd03a10326665835306fa2712018cef51db500be07f80311a2e091c5bd8bc70b7e00c468b80c902de2f1c5bd802f092a06340d0811681932f1c5bd80c90b7e31ec5e383cb16f5096e0548c00819300c468b80ff0192091e1f38d1a81930324691411781c6045c64a8cfb04b630743d0880719d503260188d17178e03fc064804d8b220134412900d02dd045e240839d01c633ec1ab8c1c81932dec2df8c7b16f60f1408b85231a360f9468f80a91802200c69286591e1d00c607f8247050a18ac5e38ccb0576348c68d83f31a3e045c29180c9195602140558c0108d634940fe803081930fcc1f0858b02ae17c463181e30c5e117c336851d0eae035c03e81a7061e33ec710812d0192397215dc3c50b4215d415d860d045e02ac4318d1b010a30042f68caa8c570a140d18246850b091c5e380ff078a045c2918c7b0afa18ac69182851996346c1f98d1f03821eec41a80ab1e523004692846b8cda3ab2142cbc701fe091c3158d2318f6045c2918b331a361a142358cab050a34940b287b10f1637246d68b04850b200c0cb8c01192a0a1431dc7b102c911ae0ef846b1fd908be01d822e8c5731ec2be803b078a396415d45ed87e60bac68f82e51a49091e5e38b7b048e16fe0578cca848f2ccc12385bf03ce162c68d86851f8a18ac28e85ec8b7f091c5bd8bc7007603fc1e28d2308320aec4058797022e148c05480971802021468d8c491956200c09a818d03b634946888c95042e269a123cb7b178e03fc1e28c7b048e348c1e5c3cb1a3511ae70a836487971dd408b85230796347c4ed87b11b9202a4600880303c231246928cab026a17a4688821102a50f2e34281170a4615fc7a28cab015211bc600844703320f2a123cc0718f503fe5e380ff1996091c2358d171bca011c7c380ab1c363002235c24701fe332c5e3846b008a02ac60087cb1c3511ae2df86570c762f1c07f8ccb022e148c3ac87b11066346c336846b1a4a10dc0558c01189204d468882070a811d6663d857d00762d8231dcbc7048e03fc68d85bf0c76332c08b852308d60b4c0d58ed48c7716fc5e380ff022e31ec69184191996195c68d852308d602ac6008447186a3492123c0ff030b332c4ec8bc681ff16fc0c280fe845f371c1cc40ff8b7e195c12381170a46348c68d867908d634942f281a318f618ec68b80472246375470d8e1d045608bc0d680ff138a33ec72a80c88c7742dc5e34247978e16fc1238657022e148c68d868b0cf2) (ReplayFast.packedGroup 6 0x20fc2e387bd05964114243844b021a0e3c355806d10d201cc4e3455d91823bfa292c3251fc103ce25e84ff01e5049e08c81268a2b2774247c5110232051409643cb864a049a0a8c1510b810d1660a872d18210cce3a9861b1ed50cae24789e28653300409a8d10860701cc1818efe825305140944285843a0a146a443238a2a3fe2188c6591a990b267d28d52857b33544298cd6850b19746a7422997f202ac5df4209830e3f620e3c407086105860e586c4829313c409640c789ee169c6b140c59ac63b2a022c143008a0cac7b34045829a011419485111dbd003e06380c5001d01160a183290592071c56a86bd029204040b0893d062208a47f5816b008a3f0c2aa8fcd064505260a4816186520b240e3814315aa1af4104810102c22b1c1a28feb045205ac022825b1f863f34292420982c2071c79989a082c30af41a284c902863e4419482c9038e2b5479986bd0926140c767883d108e21042e3879f10e20f2c7f5822902c20a141048ab502d6011413a81b71f8622ec7e681ec8413088c3018dd718660d0461b85b51f9a41a485f806d1f3a082473b42859e66124c4928921153e2a5c84b8223008a09d40db83330fce0a121a2c14306520d141e542bd86520b240e3814315aa3ccc35e84930a060d344c988b3115e22d44c38969133612f41888edb0c06088c4bb883d10821c742a288710bfe1cc41a08dd70d5e165c31a882f0a921f8c3d882291e6625a411186ed057a0a3c0b58c6e897f12fc3eb8e4087970b242cf437ba04a08b62f680ad015e2e720e3cba3038d05260a48998838f0b240a18329038e08b43fa837b068a20040b5855d0bce37643ea41c785921d9c1148f6481e7180c0e38eda80ef27240ec40678b9a428a030c07701e501162ef85cd0e0e1c0437e885d04f209cc3ea90830ac6019c0da83cb1c02011403049b1877a35ea4d3c279017e09ca4cec99d096a04fa4cecd7b04d91e9e6bf845484631e9c1184995997a0b84652496d8a0213fc54b495d9dce33b24a9c44f08a20ef40b348c9999e2dfc0578bca891310940fa43678986122218ccbd70e5a2f6a188c14306220d1418c836691831b9c41f488fa0c214a23e9c32504f21f4c0f64045808a220e0218278872f0e5c35a8fd28bff1adc2ff48638c9a1b02430c76f1aa521760ae815704e5214e32c8cd8908b05742a981570aca1b64139482b96be30f40578ba8904b01b42c0480b82d609da403c2cf04f12016167900490070d2440141718d9a0b3c38f87210faa1ccc0b8885290070c9470342a784820a9a400c3250fb315340ba861903a51dde061888e86e31f643bb83708abb155c2ae8fc30cf6074a3f7c6ab04f11f5e35580c304f11f561928eee8f0b0c943c247cb82323e62159c46b1aed0026192800884630acc11847c3864a3f9a13bc32504ed09e6192827884e70c941394271864a09c23cbc3251d550cb6192832c823f0b3c08f4275864a20aa06fc0df04e90c6618c88c08d430c947fd45e781be1a821a0c2230ccd0cce04c834103890cbe0a38ac6864b0ccc06f430385da20fa06fc5e702321f0c18c80df065e270206fc32501e20c0c0a080de86071f2c181832f13c2275c26386b30f2d1f2e7998325865e0c944e2895909923b3c42387fd06060d6c4d647c3865e27723d0c2cf0d9e39923cdc339067627a23cbc78313c51e460ad8e7b027d151e28185468f07140c84f8ec08eeb0ce4158835881bf145c06f44cb80e620dc40987bd09961f5a2dfcbbb0b7e338a3afc07313391d66568911a8c7f2cec5a1841915cd17b64e98b4c84c32e1c5a684191729046608c90df04c116fe20c8cd284c30c9408c8f1504c216fc2f6462d8156303221fc2230c7210fa2d5c2bf137d137628385aa8233137419283330ed23ccc08c832f028a144461c801089bb1d7c26e45a189f612bc38940118022008489044dd828a1444192811906660c643b488a51c56004426e80f11f09004689083cb0022007c02d82848893133c15a90511106225c2508e6082330c9408c826087871b7c73f42318dbe36ba08cc5a10e560d3408c87690b4208c40a284db06320cbc6c5902d078638c4197895887871cac1e18e0b136a0abc3ac43c389b6144407e86e502720f0c25c8acd00e6382a118c5a1023211240a2832f1c6218fc395862d130e180c1a68225046118fe1978e0b069a0894039863e8eb301cc1678b588893046419789de846308c461b43c380ca11241e1866f8aaa155c394463f84622d5a317c2b50b7a01cc273462b8cd61b0208cc32f02321d944e2411982321d7c2f6c32f13c1179e19789e28233051408c85bf828a168419783190252256415a89d71382220c82884a1112e02843f78e0a8253144407181288b57142454b45a1865e1f52130c32f1389046626e811904c238d22c5cc0b092b02a45e8446d976602a45f6437d97860df4663446b87160e344ae43cb803639f21e3c443081d0e7628e8f4e86fb02ac5fe43678286049a1b2c3c508e50d5e02e884480c3018488f432789e62752187c4f31c450be62b88f3913b50b96041822e85a7168c0b342bb8b4616ac70c428581ee04e2136c0f7027d096e0db85ad1f85091e17c86a70491081e1f283aa84070b1470f41519e3205420fbc44317ba3cea0eac0af1789067e6e48dac82ff0f1423640ff9a1e04d462340c9878a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a41af8d1f1a862f5401d85291eea2104438908d0c66000c3f88cb703ee34cc1a88f4711f9083e02284ff0a0624c20f4c1d7001201140f985630aa21b6449788fb121e167c45580d90f85075e0eb8569001201140f988f3041e24dc11289390686158c2a886d90ee2339c0eb855f0ab218a40ef81e9013636847758d5a841f22e40ebc009008a07cc49489390686158c2a886d9122e075c3b580d70712351c1c88d5508be242a0ebc917001224e40228343127607cc2b185510db2157c49b86270ee21ed2074c0450b7a0d7a073c04500120ec44a04045813a0cd4022851d1cde3d4c39583890abe15642478f671ffa039c074861d0e82075c463864d11d2230c09a82b903ce08446568d371a5634e463e820f192e06540cb819919fe2dfc69986ef0d7108461c48211176a32c46558cbb18da0c542bc87b7061a0f6c19d830a84230024108820b1ac2349465082db032a06646d388e0857332946728211199d075e7a9855f004e0762074c55f004e1d2413781d90285039e02280090abe009c3b7873d03b2438c34686770d810026073893d17120022073c1d703e6002407480e701ae0e341c58915120a01cc78088470f3e0ae47f88099209a231a15cc00901d2245407380730a1a0064010807f01ae0e245c38b9108b6124c7a041d78012075c2868019004203a403f80e70712253c3bf87531e822e2c48a41d781ae0e24329894e81d3035c1c4873880130024073c50d1169002624781f31186039c76680e7126e35bc42387fd01ce07cc47a8009118e1d444138a4c81cf002404e850d0032156401080e7098624f411d84ff107a21042e3887103ae17f416580e90cce146c04d85b500fe0c94167816b025e06ec13a825d131e062a0ebc1f30ad2230c074c93d01ce130c11d88470f3e20f42e384ff013a03a40eb8633111e15ac15c80b501660264041846b08e60f141ca822f07050e5620c83839fa6376c35580c310090ae649e80e7098613fc0eb8633111e16d4074823b108e1e7c004809d071201b40398e33217e241c235860301322444058851d066a106483b812e83af24f400483890d821fc423980990b0201b42ef8e3281d324f407384c30476210443883890cce198c2da86330d821fc485f80991049039e78e81f301ce026c24988ef044a163a073c0e901ce124c54b40e987120064014802700421dfc40640e781ce124c49840e7899208ec4208871108e1e7c00481f30712180c24988ef044a199c33185b50c661fc404c80b307d2163a04dc0d707120e3428d8e948013137c26a84bb03e61bb41c18009113a23d447988ef11d613fc2938073107e211c3de879f0b5e146c192812f01861b9c3c6810d072a039c07580e905721f8446381d701363dba2d7c4df03e623ac2868019004201fc26a8389217a3d0c5c040098a1a006401084df00fe13541c48009125a243403985af217a36ac48c45af89be002448684d5125a24dc27f8527108e1ff441f87bd095202741c4851b075a2514192812f018643bc52685ab118e237c034c30506b5002626f84d5097612ac04e8389044a01a42c78009121635bc42388410ffa21c42d7851b0ad20eb473785fd12221c6433187370c660c143f888d5026a231c2fa875111a516be2af8559217a218a004c4d509be08942c7850d0032008403f80730b5e42f45c887030e1600222d7c5690bfa24f42cfc073044a035c1c6838b1ade1604420809910e241e422a458f81ae0e341c58909125201cc6b4858110820264438845508d618cc23986630bfa15a2034c2250a1a006401084df00fe135404e83890b1e24240398b5716b62d7423984110ad201a40f38b548b1f143400c802109be01fc2c786ab0e061c147f48b5f1886242c083844a8b1f143400c802109be01fc04e83250b1e3fa46248f6712220c1462d88d5206611ca2c7c50d013a137c25587070e160064010807f0ab205ac0dd827303160a5c09d45698a36428228ac32503e114360a083251eb9121619a809c83e307c404e432b81ae0e241c6850c861325b429542cb918607ce022809c828707cc04ec325013a14540a189e312b205042d789d70596411422542cb8d663ccc4f0414d898e0c2481a4143813a25640a08f6681cb1b3c2c78278813b0394401809d138a0534072409d8286270416589e318820cac423879f0ffa20fc3de883d0b8e22fc45e80e50a2a13241ae82b513c2124c36689d7039e26b427f89c7221a41cc041809d220a030c3e784871d22039c6d9432b8a2a35bc77f89d71be6271a165c5150992140c1828c411c990a4630a8ece8287270419d89ac821f26946b740e5828626d44e282af0a2a03ac44389c701ca278408789cb0bbe359c41e85c7107620742808d6500da1f1406184df099204bc28b89d7059e0a4416583fb071e05bc3f78484859714544e58d67107620740368523075e0edc70789cd08de373c34680a9015a1d6a148c5df00da137c5df91090ad202a41d78dcf1399043e4e282af0a2a03ac44389c701ca2784264851b025e030c08787bd107e35bc767832b13ad03964e28515099203944eb8d6f1cd620fc4f187bd1d26030c88240e58a2e145476b89c709a60a44152885901c9050e0a182cb136a167c29289d68b3f14546b78e6b107e278c3de90ed169d0b2e4da80eb0286145426489e11746275c27f8d6f107a) (q (ReplayFast.packedGroup 6 0x194e2078e028c57029430b46298d06050a312cb7b17321cb45ca4229845232fa004c05b0011188e05286208c2f0384069802a866b101430b83348c43034c07080088b930ef42e48e20818f168c063461f898e1bbc7b98eda8c3b1b34403461b858a1f7215cc6a70e5107e60fc82b8884f109c42f461998662e9c0558be081a3034401540c1818200aa190c72306420bfa304c60917e202a45dc443b859e0b2c38742bd894a11f421d4285857a0a1432f8d488b6716cc0914435886a3f4a096c325025918561928b2c8c270c9428e86cd1af1058637086e3041e04ac3a7402f864a00ba04ec16101390c8e191809c8c231f6404e416d82da0272244c4890139183e7db809c8bff202c04e45f5900202722e8c5d1013917b6800809c8bc3248c04e4317862e027208fc11f01390e2e1c5809c87130e2404e45b192ae0272198c33101390a36146809c8b5f3ac404e437786ee02721d6c3ad0139167e813809c84bf097c04e458f98be0272196c32d01390d861b0809c83a7074c04e45699c7a02722b3c74d0139158e83a809c8abf419404e45599f2202722a8ce390139150e74e809c8a77367c04e412b8256027229ac6130139149e308809c83cf079c04e417382e6027218fc31f0139078e0f1809c83b7076c04e41df83be02720e6c1cd013905ae0b5809c8a27183c04e422b845602720fac1f501391346311809c8953188404e44918c3202720bac175013907ae0f5809c8397072c04e447588ea027223dc62501390316062809c88d70a5c0dd41518b360542233d0910139118619e874488b3123c3b6443b859610ae1c18712833f1e2c0cf40c78bee048a001c003018d031600180c487d3000c4ce43d180063b621d8c0030f2105c60018170872b000c88f426d800609b21c6c0030dd10c5e00183168717000c4a8438980061eaa1c1c0030f590d8600186f086bf000c2d8434d8006406207bc00301ed0d0e00187da866b000c783432b80063eb2165c0030e6508460018e16841f000c6b141ed80061d1a067c003019d07a6001836081ab000c06a41d780063612095c0031ae9048e00185668057000c0154091800612e488f813101210466372834a81d3187404e40e78fca08ea014c3210051035e34281428137048c03fcfdd013901160f6809c80531c8c6d240278a2204640a2812a8043152c76940098006056c73d4003808a026c001838903e600a4004891d11fa3be4248851709a222b4269893b056a359c4888887107e128441b88130f7a3e7c37a40098006134449e800307123be400488b480330c143c140098012026c0019035108e1e7c3fe849109a612ac04d82b5118e087c1ae8337027e026483989148013140c00185171cde1c64004849109a612a41c48ef903e6026c2af802711d6228476b8eff119620f42a2809d0456038c15f85ab02d607643e9400980060e2477c800309a2154401481f30136000c00485590ee2035c24884d30032178423989111fb6251200cc00300120e2400c85590aa2008425d84d300fe17842398d4d1a7e2e443608eeb079e18cc483890d044a00c206bc00903e61dc42a880290abe189c00188fd11da23d46db8f5508e500a60f9809b0006134445c82cb0ad217f4073802911fa23cc2a188f4805322e4001849109a222a4269802901ad039e45c81f30006124426888a909a623ac014891081af22e4001849109a6134428988a9013622b4488893b10e62512014c09b005240d449e4029813620fc40987bd122a22d43178948802307cc3b5400381ae000c0088f1500320084288853500fe15442ac80290012178402281d701ce083c108807303d22e4c074894a8423004406b80030a2214d4022800906be243a0f4c1d7041e01cc0f4420f8022000c78a80450012119c45541e983ae035c00180111e2a006401085110a6a01fc0148119008a157c2a88b9116f6116439686271729075e00180110aa200242b180450db20514634402981ae000c230853b0023000c06b80110052118431540298022000c2a880450abe0cac313401180520d3402280090ed2000c04e80d708c21b0433880d7000611842a888e519b601142ac80210a2222040a28011114a43840c585d08053011401481f311f900a60f9802900123d1c47d4029800600a40eb843b03d107de30f809c83af00a40eb81e983e623b20ebc00301ae157c1c585590c9a2242014c551008a10442af80290c4e000c2b180090db2035c1c481f311ea075c301901119b6230c0d88ce083af002447d88ef11d60f4447a4029800600a43b289048053035c00184610ac600242a880450db23552001c029013607cc02280090ed610ac0018009008a158c2a886d901ae0e246a38d5508be3d02018c0311bad00a62af85590c9a01144a78009008a07cc0eb820f01361dc42a880030abe189c2b186d9003200a40138021118620341c486b31a8e357c49287f101321064887409b80122532001c8b90abe154402285690c5217f4208800900320e3428d809b1c7e000c0fb81e9128107de2b180090aa2011436c85590bc207cc3b88d5b17b6075c10784c70a5220f42e3854503ee23d44a2892d121a4144626901f11bd07de1c48d470ade16f4475822f104208940428c8b19ce076c65d40038aa2156400485e103e601143b881d7041e035c1c4855f08f6039c19281e9098e) (ReplayFast.packedGroup 6 0xd7c0b58333043611cc54284f307a2283c319858f0be6198c23385fd09160ef2434c48f151a1f4c1108a9321ba260415a8a690fd908863e98305140208843fd8779091e3f7c54648678c0603fa2a8c2cf0aa10d2e0f9834a90c70c14017485f815e1daa42cc4c30a0e178242bc0c320f913ce25684f515ee13cc59b4853856a3652417c1f7102305ac3bf47d383e629aa324c649151a124c3e98a931512140c25e8529107a171c2f047d389262a347998981151228d415780eb1b6a01b43a8c5db059e05ac3a84649803214745a58a908033006432b90dd13020b5c7bc8a3502f22802230ce53124e1f4c05180ce8033006454943ad843e1182199c51b0586124c199847b063e0eb436687290bf636ec1d58af91022216c6bf84a71c6d122e27c8728804f19246984019804e2a34013801909162a2424ec51701c604ba245c4c70a06260484e8e6b107a28d42e3854520a2178452a401981b62a1c24590db151a2a24359801914a9122e54680db146a1274544412983e61dc40174027825220bc15a80270186122c7518a8889172a2401380c3136e28d424590e1112a414452a482f824e2602413c34905fd142e075850a904b0f6c185480d8dc21bfc37d824904e5202e0f6870e900f05ac403457383e62a020fac1f50ae64222402c15702b60c7a1afc2cf06bd13ce09a844e825b13cc096443d880610f2401c70f0e2a1b8c0f64801861e2eaa23acbd7182202a45ca4325864a11d23fac3251595035e19280d68fe30c948314333864a0cca2fbc3250bed1fbe1928ef08e730c9439c45af864a16ba3f3c32513791a2e192868a8c4b0c943124629864a18a22a1c3250a85058619281608ad30c942b4407f864a01fa194c32506510c8e192832282930c940a440c5864a0312242c3250909122619284888c1f0c94307436b864a0daa1bcc32506f10d4e19283528ce70c94339431b864a0c6a2c7c3250b1d07be19281ee82130c9408447e5864a30623f1c32522051f861928ffc8fbb0c9483d4563864a158a3edc32520bd1f661928da48faf0c947f146f3864a1bca3e9c3251eed074e19281d28f9f0c9476447cb864a36a23e1c3251a2d1efe1928d128f6b0c945fe47ad864a34923d5c32518f5011619280448f2f0c9460e4791864a2cca17fc32505fd0bf619282fc8f0b0c94663476b864a2f0a3b2c32516ed0c06192830085f70c9417d475d864a346a2d6c325192916761928cfa895f0c945bd434d864a349a155c4af0556420a026c32500990be61928aaf19950bae87e8cb284ff2aac55e4255881213ea0fac405211d07c61928c4483d70c940f541e582ba09da0c3c159030e0d320eac325205506361928e5a82870c9402d82b7028503fe192818d199203fc5ff80ab178903fe1928765031a332407f8d2103ca0bac0ea8b7883cb0c940f8818d83e60c940c68bff01fe34840a98764831b0c945e2818d1926015c0548b7903460c945e28c79028600e40d881ad1a3a33e40f287b10f160c4c6e68d0f04f609fc67482f30695063619280ff1a42065c5bc87650cf206340fa8bff01522f120fac3250b5a2bd40a140ff82d60c940fa80ff064a16742cb876a81ff0c945e28c7904aa34740cc81af192603fc3df87b3062903fe1928cf90eba03fc63c4255864a07cc3ae814301161e145bc876518f22cbc2b889db0f7620d412a82f90b86195c1e283cf1a4634543e58d810846107403b8f710ed909560f987cb0eca0c9412a8d228f0b0c940d88d1d064a31e42b8875d035a33e40b187b10f16065c07f8c928f0706b43bfc32503e91dae68e819919251d9e192814283cb0c941298c7881ff079407f4765864a34623aec32517fe2f143ae832503ea06c41928bc50eba0c940fa8197064a31e468e8bc50072324c42b8f268ebb02a45bc448d878a12323adc0e302dd0df6192837c88fb12bc23e474784ee09e435387468e530c94394475393de27dc505896313ce43145034751845606fa39fc3cf196d197e1e288668cb7197c6ac8d570cb6337a34bc73f027d1a4e34b8693051a031a32fd0b919c6196432f8ce488eb155c2a7820f08e9090616181ed048209ca3a7cc0b026a315a321c5d50b250f261e481228b6702a460644d796fa34a41e78d2c81a33a3c3598e9e80c3034426b806088fb12b423e85b281bb190c53d40d181ba03423a6c51b08651d261928bc6865b05ac19681be8b5f16bc23d830e8e8f0afc12447458af615f46a0432f8e5a0cba0a5c0d90f2d049e06c814b024d1ce680b84fa8e6f0f446fa47338d8e04aa394c51d0e9d1c3639d87288e0f1c54134870c816b02d43ce88410a591c166af86ef1aad17de0e985f70bd60112378c51701c61e12374c32501c6396a373c32519551b3e1928cca86bf1b3442e835e81770c9405d412f864a04ba362c2db0eb91b0657e84fa8d7b31dc64586ef1909114614d86ea877b113c22883bd0cee1932035c4a7095601aa06bc0d703d51a2e345867d03e91ae61a78ccc8c8f13244d2909c866b36c432383348d330ce454c461b855e21ea230d0350d321182308d11306b90af642e82bc885721742154485845618420b6c22b02d90da61b48dfc88cf173430d431f890a119a063c15b018d027618f809c8ce30c943a4421b8446086a2f0c2bf0bc10c5e01283168c930d4466e45c98c921722314c62903d5))) (q (q (ReplayFast.packedGroup 6 0xcf44f9424182d6119c0f5877f0be209041b049258456057a486c0d90319240e1dc83f491231b3442d484b80da3a12421c6cd0ed91b1e1db84528c17057c238c22510960cca0afc4711122182c526815f21ba266c2478abd142a087c199460b88e23de423890dd1336123c55e88910c16210c3638ac5056a21ea363c94708e243744cd851d091e2af4162906f06ee05ac3668643156a18742a585cd0186216c6ed84df04ae0e442b48a9e8c8705ac30e80c30d9a1b1c3728733028605ec32184df071e157245cc3f10375210e4488a150676298a305ca2f112111c6563860b08e205044cd8843149a123c55e8891213a211c3fe8a1500d2398c5314843891e2af4448909d108e1ff44668a148c17038c23880c30282266c2478abd158e427442387fd1086298c55a8891091e2af43238a4d0c1635b45624843912201a450a447183aa1494247876d11222af44b688430a1a266c2648529107e1ef41e580c301c2034c7498a4d01fa04e41e8892b08e2250c6b6893e9087123c2378c5a901b1aac3e643718dee0dc47ff47d582d612fc26f84630e251e2603683cc8f0701ec07b4693876e113a22dc22b0d250cd622d8334842320141084745924a22e2386c6e5101909062b282408da32654367431986321d2212ac51b04a91a7e34f870c8d4b140436844518d4a1142272c5710e8911c63728902878b0f1423843fd878a13921d2c3c507490eae1e283aa874f0f141d3401987fa00621fac3f500310fde1fb801888af115c00c445f88be00621f2c3e500310f9e1f38018873f0e7c00c43e187c200621eec3dd00310f661ec80188bbb177400c45d98bb2006203dc07b0031173e2e7801887430e8400c43a3874600622ebc5d70031172e2e580188ba7174c00c43ef87de00621efc3df00310fb61f6801887e70fcc00c43e387c600621f8c3f10031134e269801887770eec00c43b98772006226fc4df003105c639181708ecb427426480eb055e1e223a3c16b1219045608a812e865f322c644832f190d1cde4938b9081df13e420782fe80c3018407746618b6e18dc33046d590ee19922efc4ad1fe9118e2ef801887d7118c00c43a99796426c602432398062f240548b7c853312dc25587130e861c520a1c20f025637ba00ed0dd02de011c0a183a91baa3794191872301c6387400e8746828714741ee83eb07ce1d940b78efb008e37cc41887ef0f061b541398def09ee153c6ef87d50532263c4d384f90aa6210c39b8143139d210e3b781450a6d1d960658df310850fe61fc80190eca2db2494c42520d1249e6a683cf1a7d1e8e1fc87a288bb117400c4925932e0c144b9492396e632f40578bbc83a708ac0b581d289c305d43bf423194922afc4cb82311d250f26270801883db07b41c183c884e30b3c13844d789ae1ba248dc91b00311ed623d876c8ed7185c097476599a20f3c66a43fb8eca1ed4054876a879b0fec00c416f879a37cc0b7446588ca006248fc7230ed9217e3b2885f0f09247613789198efe161c48549178d021db23f8c0110fe124562cd8eb692271cf43b6491181e204e2412c2d710491e8e1e780188bdb14743d185ed0edd18560008b3705b61852487cdf30031243623d877e92171dfc7e781ea80f301e400c482390462172484c5112079241e23f839486a70d4c367490582d64262481c2c31f1121ee43d8d68876f0edc00c4901a186006226cc4d9003123fe13f8ddb0e9523f60fb847b0ed123ee37688f48ea7096417d41f383e61d4a06ec1f301b911660f9845891f307cc48f411983e6046247bc1f320b519060f9864086eb07cc1ba48f583e62a821a3c1f3068d23ce0f9905691e307cc7c948ef83e623e2476c1f311ed23ae0f9890291d307cc47f48e583e623c2470c1f31461237e0f98a2691ab07cc53848d383e627d2465c1f314ed231e0f98978918707cc51448c183e629ca45fc1f314e91dc60f98770917b07cc53648bb83e625f245cc1f312f522d60f9897e8ed307cc3b4476d83e61db23b7c1f30edd22ce0f98900915f07cc4fe48ad83e627da455c1f313f122a60f98a7e914b07cc51648a183e629e244ec1f313fd22460f98a7c910307cc53d487383e6294a434c1f3145521860f98a6e900707dc3eec22b0efd1f4e3ee8d5484af137c12b41cf839e00623e6c16b057e09e2374c3f9003107962a981570aca1b640f2464989e213e4414461b859e200a2f9c1351a6101f603e801889e707cc090886088e70d2411e82fc86b7392400c42218eca2df416c8b70843707cc4fd40db8b76045a00cc22101b626043e9821b15220ad4264801914aa280410f833b06ba1fec3bc8d6f1db62a243748a8284371f4c06d89810992006452a821b15260c141ad8ece8437086c3ab8a8e86b7211c3fe835b1401036e06d8a8909fe12f4294883d0a8a11cc7998a9088e71f4c06d8a890032295482890dd1525006610d87d3151e123c00c864915210cce30d8d688437086c110c48f1519086e10d898101b2086c4c081410795086e3e9821b146a35a442387fd16ce280210dc22115260ccc54685030436295486d89810a56132441e85c7201e178454443338436438452a422184363de452a421b84422a4c4348a91091e2a343e982250a3a0b5c489865714020cec86e89811ad220ec42388410f9a1ff43cf887106ba0ab407c86cd06ee) (ReplayFast.packedGroup 6 0x60420880cd0b6a308c617821d036206645ae8c290066083412987b10f72067c3ca818501621e7c36a418182d600d43b380cd02d600d40c0867f03d506060668efb16ba00d40b58c2f03022e9c0cc8c2917c6315c2d1858e830300d4095c16b03d5033601a816b03d605ac01a87670b1203342928e9b0795033e0e4830b0bc61cac31340cd82d600d43b38c530456033418f842907d61db462d40cd82d6308c2b8803502d6308c6178767174e162478687b70f4a03342088116819b05ac611803901920e9402580470902305c5ae8073019902de3448c5a80c3314c5ae87a3189d00d6462803518b6195c22c4035806a18640ed80350c32077c62d8c5502be2e9c611803903e219dc62b85e500c231640c08411049604dc1e540618aee1cb4303803c806b057c01a822b186500d601a816b043a057c3bf866b18b500d60af821d04fa018404580cf18ae016c01a406183c606ac0954035843a09f40ad877f016e018401a40cf843a09f402183ca816f0b4405b808b122102de0808c23174e056c01580b705ea033c60b42f580720bd2030c61904fa016c6118ba70b12011c030815f03ee3bec0648f0f18a50186023802b0cae19746298c5b03663c0c77d83ed0c6211ec16880610ee10ac61678010850b1c8c00842578bba057a01acc2318b6313c33d866b02ca15f4629803518ad082678d844c82570a14348815e821f0bec00740f98bb2057a073c5cb1205003e439812b0a36043c0af8225001e0ac42478a6101ce136416286e501fa06347c480f906ee0dbc3b682c50dca1c3c38387a104ba1b0c12b820906560e24727436f858a1b9436686430ad21c4c2a58256820b13c4097400f8562123c5308d69108e1e7c41f87bd1026132408280e70b6a118c039907307ae443424d83d501060e141c7803b021a0ecc04b80c30f263d2c0c68a9711ae003a095c10514ad043e1158105105e08ac08780e7143a23641204105891e041426c812b01ce118c26f8203058a210c42d412b81ce0b14231822b1b7a0902082c1050f7a20fc77f812a820b0ac4266810f01ce123c5308edb107a171c0828493059e05ac25f8a20820b0ac443984cd091e298476d883d0b8e0ebc1b7815f044a00c431980730b0202642088365020a1cac2da83d30eda039c162815f0e5610446db8b9104063f140cb84d5097e43ec4f743d382be1db4164436f821e039c250822b020a16d415884cd021e039c76d883d0b8e124c167816b1b7a12fc1b743af821e039c1d7815f04561d5c51188e304810ebe2ff8873044a195c08282b100e6133420880e714c20d9476d8581107e02644098467075e0e441e9849314b90f4e158807301ce237452f43af8562133476d883f102620f440c850100e6043c073855d0d4a106c1e980c308020ebc2278a1f14b21b343e64467856213345308edb107e204c1128073016a160404c865708220d9432c8419087215741e980c3075e04bc278851d089e2962082c2b100e613344398467044a04142c98a611db602d441f84191c59164e2c985ff81ce043c2ff4467821e039c0af84670a0212822ffca670e2228922c9c8730a12119c301810488cf043c073815f08ce128653088551449119e0af822b01ce176c1588073099a043c76d883f10260f5c24d838f0722359408682ad018636f47a5836f84822882082c2b100e6133407382250cce21d440b846707ae04141c7839101863d2c52f410f90e6123c087416f83ee0c9a073c0e710e5054e1fa801d0031039e073812b891e2982073c0e70562148c264810f11ce29945128a67056a147409780c30b2601b4039815311ea3b6c3e2883f094220dc74586f50b6a1aac09580e90456150c338872902ea05bc10786e9077219d4710412b8a46057c3b782250ec619c438f85fd02563b441dc8aac82a7039c533851d025e030c1b781528b270ac4264887f0215039e26c80e710e6123c5308a6505620ad484e883f106e1cac008849d14be1acc6b685931cfe126436e889b057e05ac63b44d990e6123c0878a2482a7127452f40e790e6136439586570ed20ac453284cf056a08940a28a61021e35a43f680e7144a20fc19b80fd10261ef415f813f0c5e330c3e581531a161b144d98ca908ae07846df88fa8a6f134c43c44d98e56195c3b48a6503aa149447d903714bd0fae26c83eb0a6d16661dd807907ed164e2648ecf107e1ef441b82b51cfe1acc6ee84a10e6a1262273c4050d25119e050881709cd0dc602383a685830ee425c42b18a1a25da08ac51b022a07520a5c2c102950a2e3a8815e846b04ac369867082a30f3c1e6410f8a1a043c4bb414d82ea0e842c9410f821e2984305876500da1d44530810f055e03ac26488870eca182c32b86470186427441d87df107e20dc42387fd119a27c436f814d0dee1aac35885ff04660544145410f8562299a02cc1790dbe03ac15788870992147c23b8d6f021e20ec41f87df105a20dc7ff86f70d6a16642e088510f161ebc02c823505150ac653082b10c1625da158c2b106161fac4bb87570cae298415780eb0992221c4878a5f1ade36d4087883b107e29943ef88370dbe05e41b8436f8896376c355838f0ad1043e25e810e8563127423382af05620cdc19e836e8563119c15882af0d7614344ba46bb94c2119c1578f3312e212f427f90151c99119e52f8a610d76)) (q (ReplayFast.packedGroup 6 0x2360e2822b027e04ec0e2803b024a42b404d81d7050a18a428a826504de19ec07481bd053a004430b808d1b321682142c1d701c204fc069813b01360f440e2803b024a022c3108063102219ac33d849103ee17c47e5847d0e71075e070813f038a00ec07190ad03ae2be43a8828483af14540eb86810cf6003c42f816f20d21ba426b82db05d5071601d813b024a0714856813f03c205ac3b390ad1225078627b808b0299071609f90ad0276049401d80e101a607140f0876d007642b4394824f8d9a1dba10bc2cf08c606ea0f0c1e703c20f44104c2090ee20b3c411420982ba1d0c19882cf0edd07860f0876d063e11bc17f800f063e149c30a8fd709f5071601d813b024a42b409f820902d607ac0458fcb05fa11cc12781c484131dfc1378def0ed9081e3da846e83df1c2438583f906ca0f320ebc7530c5106062fd8208829b247c03b40af8e6e1ba2043c37512b900ee070803a80a332c44108c6c807704ec0928065015e0534028803b1b620dba01dc051029a02bc09f90ad0276049407180650076034c043800f03ae0da41e883b100120f14031910707ca34dc0c08d5d172e32846ac81ef03b615ac2cd8cf519120a1c79741d788220c3c21982fd080a09641e29107191205d64108d4480a30534057813f02760da409280e300ca021c007803b01160cd401180a70012014403181d708ca05d4400877f0d1619e487f417588ca10741d581750ac6160c33c8d59168a34dc6448ca11bd6380c1438cf483af10c41bc824508b50536057813f215a04ec09280e300ca021c007803b018618cc0c081db029a10bc6d8838f100623fa0a6cdcb0276038c032813f215a0494057803b005e075c0a682f50b0610cc19085d6829b372c09f90ad027604940718065005e00ec1b48087001e02bc0eb86330302081c05f83d104ba053411583c4840f04fc856813b024a038c032803b06d2021c00780af0c66060404582fd061e0e3c11580c30c5623fa0ebc087001e18cc0c085670822030c0eb81ef05fa0c3c1c783ab08ae119447f41ef83b602fc1d88009049e018c0dd41d783b618cc0e6836901861a2c0eb82fd017e0f4412e88ff078a208419741d789ee1c9419581d683031dfc0c082590b0a0bf41938207061d02be09f836901c6019401d808b03be07dc0af80af03de333c66e82ab042e323c14e86168557077c0f18c731252334c0b280d30c421ec400480630f162dbc7988c8e83df08943158640815f01940fb813f00760da40578bd9220e2f4a057c1f703be022c31580230242002467280af172d00ee0328dcb027e42b409d812501c6021c007856708220da404c80c305f60bfc05f825909ee1c64392872707a207ac3b38389049e097410e85fd03ee1654090843b065608e401d8bd91ab232e464481dd8ae2045a01dc15f0e9609fc0a386411ebe141c6ed844b0f8200ec2bc87cb21a60f140ee408785ae021c3c882ab0e9210440f786e704ba09641a682df0f55021e16b8411010e2f2c16e8cad05c233b412e82591a7231f416fc57b022d0b7659c82ab811601da043c2d7010e022c15583b300ed0aae04580bf0762093c03182ab00ed021e16f82dd05b20b6c208836916322ed458e8ca704ba02fc12c8cbb0ece31b42bd824f0bfa07dc01c83af02be2d841a787b9061a1e5439780970102021c015880f00c6016c4368f9486d305740ad87db001e07bc1b4837585b60b64653436982ba056c3ed800f12ba07ba032c0e30276049409f806506ea034c1e8815d0aa6055c2b0809b0fb63a6c3b3822b001e189c0f787e50e560da422183b309f61d0442e81af057e1394186893512b90ece59282d916710dd609f862300c90cae16585cf07fa169a188cd091a0e196468540658276049409f831106ea019412c83b300120cac5738add015e08ac59043b3845607aa032c311045601921d7ccff05b632a2032c13f02760c441ba80e3024a42b404d83af05fa0bec39286210012018c032816b0efe41a41b0837f05aa19f4336877d07990ebe095800f0116002403b88c912460b643c84375804604fa188c13f00460c421b4c15d02b61f6c1b44311a15a11bc188836f8242354a188d0ad08de34c43ae815f062232d416d8641001e26e43e54311827e42b4237800906fe076c641831102bd0da6379800e862334c43ae86410f9606b40d78b911a9a0c442348d5103be32d2195c08b0ca601da17ac5850d150b06483802a83d314cc20283c5080e13d42fd83790a6604cc3b782f50df60b040f44321880a0f1217ac4df08ca1dba13ec7d903d9092e00d82d083fb003c1fd8b7115a60b8427d85fb16d107c61e683650e6d067e6168c2717c62e920c0c65b0d1e057a060c6170181033625584b507e902de2ee84630edd02c631081ea80c320846124035806a316a022c8770cc500d60228035185e07c4030833705b6003c19087cf06ea1db2030c0b718660114625806118ae23141b48dd30ed901860b58c230162313c01a81650f6230bc0cf8c290332065c03040b7808a02dc0c08dd3019a1db20c0c0b7008a1da4066c16b184602c4627857d008207c43958182816f296c022c16b184602c46278035185e195c1158c33008a05943d88833016e314c62d866b18ae07f42f485970c7902de0b580350456011433d8c5a816305ac01a80cd03d602dc0af803502d6) (ReplayFast.packedGroup 6 0xb3c13982cb08d502fe5ea8c0f01522e4a05ec1cb01ee04fc1ca82f30aa21baa05bc2c902bd02c60af876d0242196a011c4b909f62f74011409b88be057a048c85711fd02361ce800e80471a8c56f4007808a003c003815b004612dc25a84b10956038404d404d800e008c07d8620808b001c01180fb0c420b5c0268007008a008c25a8091011a02c4066408d8efe096404640b19b96008c25880fb000e0b5c09e81250122013407e80bd0162194446d8013048e076c05b82d107ce02fc07782d9179631f469a8c071a5503be3d587c30fea208205fcbbd18ea33cc6038cee816f02dc01740b185ae011401184b5096204f409280bf000d02460228023096a12c409e81251b060134003848f096e12ac04880cd0d1a02c2066c5fb089d02c609e8125000e011401184b5096202c405fcd7b00ed02c601184ab096203f4003815b091e04f409280b111b502460ad877f00920e5415983e91b3a19d434f876f05a60994389404d800e056c022802301f612d46e585f11e76077c026809106f619ac34084528123010c168845f0565013601180070be23cec09e8125091e0132046c2f9011a0b64069404d8be23cec07e80bd096e12d425884ab15da077c12380910eda0132048c73d0099001e247802301c2011478280f702ae1d9c03f856502ba024405f81af036209cc4118743000d02fe01180e1008a3c1407b81570ece0244314876d0ede0b3c14c4091808a008c07d83691e0a185a022c0cd0456123c022803b004603f42378091026223143f1800f02d61d9c7dd8eed0eda1bca048c0cd0076123c2378045004603ec25a84b10956372c09e81250122010c0d881a305a2054c3b383f50b121812048c13d024a00ec247846f008a02fc070848f008a008c25b84b5096212ac048815706d208243b340bf86460fec27c80ef03fa02fc00740cd8256011601180fb056e123c01d840f004603f405e84b7096a12c4255813d024a13ec1238045009a08ac0ad846f0eba34c45e98cf1181a0b64054800f1722010c04dc1cb072901360ad82f906f60234069804305b2043c1ca404581360114011803b01f6372c0a6804305a217740b780cd009a1dfc07180ca82df1a04408414d81360114011803b091e12d4255814d05aa1a0434383cd0eb61dfa0a6c13d024a056c01180fb0c121dac0e58221001d026e0228023096200ec207813d024a13ec247846f0c12026c0a6884f16d9053609284b7096212ac0a6877f0e7a18140bd8770829b12dc25581a703561c4c3b7409b8e762472022c023096200ec207813d024a13ec05e80fd048e123c0ed822b008a1cec3b64045891e1dbc25b84ab1c261c24139403b804603ec07e80bd096200ec0ae81d50262185c12a8247212500ee01d802f004600ec0ea81310a36026c8498045011a034c16c810f8396003a069c9d1179502365fb8cbd01562ef2022c023007612ac29c81d50262146c022809b212612c412a81cb03be003c046830f078a0f9c05bc3a905b22fdc5de80a916e5026e1b484b101ee012c021837b005e026c043c087021d026e03b81df061e0bf2022c02306d2075409880fb1b96011430b851b0026393c6f6868508ca0b441bd40458046075409880fb1b96012c0fb808d08ca0b44115837a8077008c25b84b5096212ac01d813d008a026c05b804b072a102412a80d302de158c232813b81c60eaa069c03b027a05143da8023095612dc01d813d028a011405b84b1096a026c025839504aa424c2fc877f011a16441e283e504de0994215876e816f00ec09e81450a36008c25880b704aa393c6f6873d122d02de01d813d008a026c0a2802301ee01243bf81f70f69011601d813d028a01143da80b6817f0b6c23640b78a36008c25880b7061e393c17e80770ece055c02480f6816f00ec09e8145008a0234011851b01fa12ac20e869702d61d9c0ad80b18ede05c43b6408d8a36008c25b84b5096212ac21783270096095417e839500ee055c3b340458a36008c25b84b5096212ac346868302de10bc12a82fd009601dc1ca81570c5100ee011813103a9008e0468023035a04fc0468023034e016c058402380760114011403b827e023402d8dcb00860b4401d90ad016d011609f808d00b606440cb80b0804705ac09f808d1b96010c09d806d0076038c0928099215a030c0db821d04560534022818108fe008c22184fb0eda078439e8766808b030c6e590ad027e0264071808d00da06dc10e822b029a01141c780d3017d05360de8581029902fe0468043027e00243b385fd01c6057c02d806d215a02641e8802b1bda02cc3ce879f108221dc184827f0cc5011609f808d1b9606dc115821d01c642b406180bf037a034c0af804300da026400483d10ece17f4059879f008a030c47f41bd90ba229c7dc88a2817f04fc01d808d008606dc115821d00da42b404c80c30b02053405f80d3030300241e882070ecd02fe06190ad011a01b409f8043036e087404c805b0b02053405f80d3001200ac0408caf1a5234043df8c991a760b6c2cd820b0502070a05fc21d027e023403680990b02030c856813b011a01b410e814d027e049401d804300b6372c168822b01c602fc0118009030102fe02180a3017e0f420a6c7db0546239400788d1055e0ce430840bf87ce0f7423f80bf029a06063b3825f0ed905360a682fd0301)))) (q (q (ReplayFast.packedGroup 6 0x2fe33d815e81630bfc00740a78602003a050c245001d0246179800e810b08f4007405d8cae1da2028c6570edd009616b834a8047090c007401f8692003a00bc01f002e0b42000c48f02d6008c028818d000201743b381d5000e04d4012891701ed0096232808708220fcc3b68c7f175a31b464280850ade08ba011c18d004a000422b84650a36021c0ea8007026604d4011874d0bf60bcc04881db014215a40f485ae81431db405883f306f50246028800108ca021c208805d0eda31fc5d68be7190e15d4172402388f6107c0ef802280a30174028800108ae119404384110eda04840ba405d800211940438569049e16ba011c91706f60fc41f080fb0045014600084111042000422b818d08ca030c07188fe809b013409a81d4804b000423284570ab6055c0ad807f100a1d9c24e805107e20fcc0d68237122e007c22b8025014e2014422815702b2119420883690e2a046402e8821190a32246358be70b2e05a4771405d810e02446a2405182ae056c3b3880502ba00040438411122e00bc028805d001e1f94170882119dd0176402849d02ae056c3b38565000201740438465122e02847d9841100a20da42b0855b08ae412409a864b01ee1394410811701222f32050c15702b2085a02ec80500fe01740ce88f90e02217202ec00107de0f7c0ab815b08ae1194043841100a20da401785650ac2055c0ac855b0d7e017400790490fb213dc09983490972085c375405d82b205741708c9116e62ef45f18cf4803705cc0274001921a146c04381c7078a1014219853508f602fc06d818d000e010c09a82d11f62006c02f89170142194409581e70c9a19bc02e86c100022c041068af08143146c04381c7078a1014219847b01b606340038135017e010c16889171f6218cc2fe815f06920714095821d0cc621d43bc80a11dfe22044cc850b149507160ef8bdd01f72b9c57880ab1641036e28d8087038e0f14202843308f6245c05f83cb00860b4402d90cd017e071c1e284050a36021c219815f0822079c0ef81b118c2309461880db175102fe0ea851b010e071c1e28405086611ec48b818d000e04cc09a851b010e071c1e28405086614d4268847b0bfa057c208802f045a03ec1bd842703ce077c07b80bf0b6a43540e28b4d16d607445c341c580e6229c3a2872501c605c205fc411017e07142dd8117179e0f3c5a641c7845620ba0e2ccb10e7e2daa0bdc1cd001d031e010864f0b46031c11b817a838713bc27a842c83731c2447e417b82d61d9a0b8c32b024505be26f80e68277012c09d414d8a3614d40e3411da01e003a077c35705a102262c5846d01de0ffc0448085173503be5f480a9175d02de34a80b681af162407740bd860a219a043c48f0029011e29f800e8077117c3b8836907a209b200ac49d002900b632b876c802b00b400a816b0fb900b600a804707ca0f641f383e302d6057c016846f0846107424481d5074205340c6803b026a04cc04380fb1e7a02f406b865915c22bac0548ad681af047457140bd95b62bbc0548ae4810f2f74011812106963884108402d82be005402383e507b20f9c1f1816b08ae021c01780bd1d3620c40b883cb1b261dfc0778013005a035c2238131026a12e40bd81b91b460604312816e83731a7436c82030352085a0c0cda302de3f24396856d190e35740b185970f621eec3c588350b861c146848195077e327a0b7c16f051e15ec18687b7104a27b20b7cc85190e20e464440d78ece02fc22a865105ae059c17782bb0db2035c18587eb1b72063c07bcbe716ca02a45d640d78c4a0c640548344817b021c02383e70aa60e8c05e847f07a203ea05ecd7f02d6011c1f183e707b20f9400a80870b1a0e8c06b85530a9e152c22a87670bf6370c05e40d78aa60f44051839501ae05bc0dd82a1053e03da0b7c293052a03de003889281af154c1ca854f0a961e843754087808e115c00a83e507b20f9c1f1816b010e154c2c683a30ede035c0b78181072a03dc37f8d7f0eda122c22a81a9037506066bf853c82df154c23f84f507a21e9a06bc34701fa1ffc394876c810f3a6c0b7403f94160cf45214015808e109406b845f002a00fc7d0816e807f117c212858907c611e428b8180802b12744948015084a3e8402380d708be00bc2c483e507b20f8c0b5817101de04bc3f083cb0a3a00fc4858fbb08aa077c09a8131010e0bfc25c824904060a4c2f341ab8bd642ea0d3cba916be02a45f24181935e181206bc04707ce109423786850d020f940b5837b01ae022c0538063037105ee6998d370cb234d20b8c4f11d3604ba01fc589007d05be097851d0ed905360b584250ecd03be23c8e9b017503363a483511775032663983510f55017633784fa808f017406680ef0192145c023816b0efe1e642c4865e819305ac1d284910efd011e07780cd00ba05ac3bf80d70b12144c34080c9008e3cec1bd413d8a2e001c3cc40ef84560172066c05d02d608ac244405d891e0f141b28425084605ac3b380cd20921e64025848d1bbe01740038405026a2f743b680fa80bb101408a82d100b601747d8813f05ee35fc4d183aa819b05ac3b3890d03aa04bc0258007026a0334168801b0ca23ec2066c12f0ece056c2468007019a012c07180ef075503ee5738add01522bc2077cfe51afe4202066c55f0e520c943b7834b0e42) (q (ReplayFast.packedGroup 6 0xdec6398ce5033600e42b88bdf191d00263768159030a05b40b589250efe03440f5807f001a002c013815d0192021c15083150f7620d42b880b9001202841bd819b17d5028603f8159023e040424780c7026a04c415b80a1024616542e083fd0352323c2d68351192d002625284ef08fe03ec0a88377001102e604380d102ee11f405c40d1823e0ad47cb80d1093103260648be7026a31f205cc0010b36123c18a87b10f6e1eec3c5883307b620d405c82d5086e05f45fa8c13043e15020bec001091e0b5408f81010dda0ff40638131088a1b6c37a817d06160ca43cb87c3090600fa0bec11f056a39fc0be8179148905f608f848f140e3b5c0be4027981a1d7409a802682db061408f82b50dda123c47b8bc1031205ac492816d1986179c05580c717f5062604281c7003e031c15b41858dda123c008417b84ae0a520b8c11f00e61ef4176850b20fe042a0b4c51d06ed05462568add167605445a0415f8002123c16882d501de016c2ef414d924a055c167816b0e2a05a43bf411f823e143445a411f8a1a047c4d0813d924a05ac149411f800204f44c3852d023e267c0a68969075a25bc0acc01f000e0a7208fc00102ae04f44c3852d108e1e7c3fe883d0b8e2494458850312d201a41458493048205ac167806d1326047c25f825b036e413425e82750772062403d809f004600ac29e898a829b000442387fd107a151409e85030e2e01a4355896720a2446c4b1895b057e1bc209ec48f0a1a266209dc48f158504ae00088f48243000447a820b154502ee05d820504420644492877e823300045024117891e220208ac00110c1022600085030a0222f202ec001130d01360df81b700be0b42010c10f1f15003609084e0801705ec0b98514800b056415c40018112123c002815f005a00340008411016e0c745e98d4d02d6077c64181dd196900160af848f005a00045e9800519ba04ec09e4005800200346a68bd3004210440b58197035a320c64e8d05007215c40e081170f621ee465a878b0f5e1e5404b8081000a002c0e2831319e202446984021831a008478b80010276139a010c48f001a057c00080e3009a3f5401080ae809b0134006805d01ab0b3c387405d891e0462010c04b075616246b98020809b123c006815f000212340168736801b013400681af1021013600681b9035e00340d9800106fd003e67386cf0e5a338a006c1150362146c06a8001001a36c409d81f4801b146c006804d025d0036000814d001e035408a812b00ba175438082bd10460b2c0b581990a3609cc3538265001901760af805c8257003c000816b190610440a68bd300720c543dc8795030a025c65a80810255045608a813b83aa031c0c641158276045209ec0010c59045600081148277123c06a811982be00b206ac00f027a000408c816b0ece07346b5400f801e02260b582dc801f057c000851b03b20824007848f018e00b40d882fc801f003c0b580d50111045666e862d17a5035603f85350afe17340f640c7826a001a044c2090a36003c000813b085a205420280d503be066405880a7026a003600081b1018e022400640d5800204ec40a81db0a36070c0ec8209001e14d42bf80d505ea155c2d285a9036a045402180ef095604740a2817081ab00046f681f705fe0354269859885ff088c112821b02be22bc0008ded018622b430b8d6d077601e445583f70a620dfa0fbc001082231c44108cd08277146c0ec800f0a6a15fc0af842102760e7c422851b0b9e07da007c15f00020c9c217881103b605ac3b381b10a3604bc026848f001e23cc17ecbd30b662e42007c04b02f6160c23182cb070612341d586a90122003a0afc747124a123c28c800108f610c424586cd00a2192209ec82f02bd031e32b80c6801f04f400742fb8cae3ab217cc65706c905fe32b817e848309040af427d84fa003a0f7c65703dd0bde32b846e819f195c06742d785ae11c217ac6571de507c632b81f083db07b400742f38cae24620e9c2d703a6057a177c5ed001d0bae16b8fca85cb0b5c3a242e18cae242a16fc909001d0b76401815e85b70b5c38642d990b2003a169c65709e504a632b8128859311cc00742bb904e003a0fac65703e907ce16b81f280ef0b5c03b40dd85ae037215cc2d70bed008632b8020856f1f9c00742ab85fa003a151c2d705710a86345815e853f17240af429d9cc6003a14ac5d102bd0a4e2a1815e851f16c4007428d8716057a143c613001d03a6074815e805300a4007409d813a003a142c15f05ae12120b6c16d02bd0a0632b895284ff183c007426f82be0b5c2fa426d8b56003a135c6572151099616b8aec84bf17840074259871a057a12ac00f062e057a127c2d713d90926135800e848f0e040af42459266057a08fc11f02bd090e146815e847b195c2c742378cae1812117c89f001d08b65ee800e845721940af422186c2057a10bc657068d084632b90f884171d5c0af4209a092003a103ce73001d07f66ef800e83ef0d0c00741e98cae3fb20f0c6571f99076e3ec800e83b31e6400741d7a036003a0e8c6571d4d073616b85fa8397195c7e041c79b86003a0b3c65702cd071616b8650833b1c9c00741758e46003a0b9c51302bd05a6340815e82bb19b40af41598cd2057a0abc5db02bd04ae16b81d8824312440af41198cfe057a06dc67d02bd) (ReplayFast.packedGroup 6 0x171c27f84c904be00fc00286ab00160afc09e844b018612040b582850bcd002e004849d11950016247800500122202002c0270012047c044805900e6001428b800b0f1a1ddc181400b800a05ac15680e304f100160b5800b004e0164002811f00e6002426480890a5220fc3de8813002a0ab413c80c3021a126c492886a802b000408f80730012359418180eb11be0e44461400b82d6002c02c802700be2494247877f017e0ac40db400b801201640058035124a017c66e816b1aaa3274641857b02c61ecc3e88227040207fc2f98c0c801700040138059000a047c492805f00e6123c0048089002a05ac15081b7055a359418180eb11be0e4424b88c2800b0014013848f00160042002c06500de047c02c8073091e005c00a8005170e0e4c0b584af124a00245b2830d0c4a036c84c4005891e01640328017002a249414f8245023e040402f816b0f9a0afc1478497000e03840db827307fa0014228815e802f0a7c08f807302022e44121801704b2017c04d816b1905026e6aa875d01fa009c004857b061a1f4c15f826d02e6088415482a31c19017e08f810100bd0196000811f00b201cc247810105aa2e440328c9d00bf017c0c8819b11060b42032c001091e016416a806f04f6002408f84c9004e0224294883f102620ec40e892519ba019456c88d480cb047c039800911a614842cd87c680b300040048027091e218429b88cb00b2238403284df01f2263a02cc0010012009c2b9811f09920224294883d0b8e218441f8837111a0164454406f80020024430403f8012045a013c0e90e521c8428e81d303f9003635582ee801304f424e800d0242009c0068009007e002c55b403f807e009c247806f00cb004400082bf01fa047c264896d0a5220f42e3892502d6097c13784bf04ea179c12b80e11f560192037c00b004f009c0068a50807f003409d4027801a123c5618001004e047c07582af099225b4294883f0f7a00fc08840278002047c00680090202123c55f823912da14a442387fd119a285a006c009091e009c56080270012003408f909d108e1ff44668a18804f003408f80270eca00fe036828a804f003408f80eb055e123c01f84c31426087c145833d1095003600480270002055c167892502d60a2c6de81b700be0034361811f02021dfc0f5822101961654034804d002603842ac82eb04e2024403784ab0e0604fc1a9809901920a0c18d835519bd01be492816b02ae0b3c6de828b036e017c0f5877f001a1b0c08f810100d2013400982eb01c209c40488559051a053405d813106fa08a41aa86b880d3055c16789251b7a05ac14581b700be0034361877f04420a3426f814d02dd003608f81010a760b4426f800d0efe05cc21540598516055c167892502d606dc02f8dbd100e091c4d387d50c2e1b8c37082db04a9009e0138009149d009e2478027060a0afc005829d124a1fc406381c6804f002c004802700b2249424780110d9d01662478954804f000400582bf091e047c080823909ba002484e883d0b8e009c10e821f02d6280c50482d9097e09d414282570bce06dc14b8006804f000426e811f091e040400582391c9a0cdc08f909d108e1ff415f800b001203f400382a701be02140348a188017055c16189251b7a0902004c0590016047c84e88470ffa009c0348008804f0164013800b023e427441e85450202123c004905103e5002e005805900de002436f811f01d60ad4182908506721a643f982570fbe3ad414a406f80b2009c08f82b5091e28fc004830520a222643fe805b8f360d6202cc48f1586009c52880010142026c0138e9f023e133c4b68529107e20dc37a80d10ada2aec08f84cf0a5220fc3de83b500de211c3fe883b0a3e11dc02c850f00b6100c3bd40a1800223ea04dc001023e133c4b68529107e20dc01382b502e23844443405b8fbe047c15a80eb0dbe0ce41448774804f1bb40058027124a0afc196403f891e2aca013c00b023e009c02d803f00e6095c492890480b7000408f82b5099e001c19b813b12da14a442390531435009e00080c30016047c26786ed0202123c0138007066e016c54d8ab1149208c474981770f52171c748817a80b7000408f82b50016133c4b6878d0a521d84039883b107a211c51c8a43103a171c3fe82570f8a121c1ae849f071e02b46e786e9013628f2013c11f01860ad420a84cf091e001c19b8009060a0a441b68a3e8017047c15a848f00da009c061810b00161ef43fb805b0142105451f911b0011028602d811f00da0ad401380c302161ef43fb800b091e29244668a1080b7047c03682b5004e030c005848f158600fe08f82b50186042c3de87f7000e0cdc4d5801e804f009c376800902d6249401f82bf04de179a01fc11f00da00fc15a8449099e123c51f8363052100fe3ac83b4804f123c5618001023e0ad4267896d0a5220fc41b806d0f7a093470886ab076a1f34528400b8002047c4b6878c801300244448779023e123c005909d02b2284c0bc8a4a8017002444587fd023e0ad4005835d043e286a005c00911121de40ac848f007e35bc5614009830a05ac49281eb001243341e5882b00b61882004c15901a205b4492816b030a00245d68bbb019a15c410f8bcb02c604d43d8837b173a1e2c0cd8f1f176100260ac80d102da05ac492877f030a002411580990156))) (q (q (ReplayFast.packedGroup 6 0x79c5ed8cbb035a06540c88b9919462f8c6b0408b91021274296883f106e232c156808b01e61c6416488e1078622a2045c6b311510206070806b80ca227202dc05b093a230202dc50901960ab43598731112a20dc15f88690982361a007c2ad001e013e1828137035222643fe82bf00b5003e50982ad0a12038429588470ffa0d744208871027618cc065805f02ee003c24e8a0c801f05ac19b85b5005a032c01580070fc202c40098d5f0fa6003c6108483010e089c0d681811705012e025821e806f04940c4402b805606bc133820a805700ac2888269025d00ae16786ab055a0044134826704a20afc166820b093a08740d6819502a208fc0f2889302521d9c09784fd011608941138087076e013c01b81f107a212ac035813f08ea03dc015833704a615dc040810f0f721e54306808d0196060c1ae87f70ff620dc3bc852b14922afc6b882e4811b0e6404b8bce8117047c0024083981a320c65a820d1939002611380870011018e11380ac8073161c064401383be16d405b808719a6078c639857119ca165c5dd80390d9e2c840098063191e07043d887b70f721eec3c583db0c1a20d47938bf503860554046820b19ce0c2c01e848f044d00f61cd86b30b85004e0ef86cf03c631cc2da80b71642020c009808b011e2fd4866837b007a115425384b3076e089c09380ee8107077c2da80b705d6020c0e181c68107078c0ef82eb16420234105828e80c716d40ef80b71642020c0e1806302aa062c046815e810716d40ef80b717ea43341bd8083007a26c47ce403d82fe00f4112408383be2eec01c837b1f3a057c395809e807b020c0ef803d191e015c5dd8ce50072086448a403d8a5e020c04c81e303be03ec1bd8bbb19ca00e42cb803d04161d043958d9d013f15c47748108807b15c42da8c3b007a1eec41a819b0df2170a041c0870156040c04181df0396323a041c083007218cc04c80870ae2053c0ef85fd0b36015c5b089150f621ee43dd8215013e1e2c41a8dcd04f6433407d8cd316462c7c05080d3070a21c43b980ed025614bc11385c3070e3f4436f84c1094504ae0888025088208b2081c0870156077c5dd40ab81562f3c0b287b10f16040c0e58bb082130bac18540f59a6a04d423a40e58b12055c091835a81b733746418b91033230fc64e40bb997e1ae43c240ad844a021c1db891a81130edc112400d801a09ec00ac51d004a005200bc025000d003600b800d091e284a006c00d091e2b02006c33d01c21b7c86e8089099e123c00688528113123c4cc4017802e0cdc19c800703ad005e0708333040a43744cf4015808a04ba001c12b000600540708119067a0ccc799805c802b02e40958755002d000e00a800300ba049c05c400381a20054001805c808f071c02380c703ad000e04486d7015a12f407a814b01c204ac27186e5058e0364366898f01ca000c28e85230ec61ca402885fd09c6216c2da81f2811300540448f330255005600a812b0462089411383b7046e036c05d849303da02b416184c9047620f42e386e509be03f425c816b039e042413a4237844e0344107c4df05861b3442e885b0b96174c10787330e5108c609580d10e22005a002c31d0009035e18880048003000406b40bd817a00120c0c181000908ae00082fb000908a63308004844f000417c800482ff0014000817e83df00040f78004844b001400082f6819f00040678004844710f4002422185ae001210fc001074d085e0008370842300041d241538002054a00ec001003907c600081f10009082e002800105e50826002800105c10816567800484033f6c00241ff85a60012094c129000907f600087ee83ef187c00241f580023b0a0f9d0d3000903ce0798004806300c400241ed800225b20f5ce77000907a6140800483c3223c00241dd868200120eac4cb0009074e21f800483a3190400241cb84d600120e1c001078d06fe555800483732a9c00241b78fda00120dac7e90009051e0a380048367410400241a986e600120c8c23d000906362628004831300140008236830b085c002417d80023e820bdc263000905e60008211000905de736800482e742c40024171910a00120b7c00120d105b6836800482cf001400081e882bf001400081e082bb1e1c002415783a200120a8c001039600120a6cfbd000904f67ca80048277375c00241378d960012098cdb70009048e00280011e4504862758004823f059c0024117800204da088cf170009042e31b8004820318d400240f98b720012074c5b700090386112800481b7000451c40d1800228ea066c6010009032e3018004819300042e28004817f00044c140bb80022a6a05cc001153902b60008a968143198c002409b8b7a0012044c001130901be31c800480d31994002406584460012016c02d00090146028800480bf199c00240598002279201fc00112bd0056000801511e9009e0038d92802b0004002801509be01cc26d84bb094e089400b8a9d0476160441d8841013220744388119103e2a54229844f0d9a18cc6fb848a802f0004551401580022a8c6f080010a3a2a744908a3b058a1b3432185cd10b5002e32280048013134c7a440058002002c0028493007e0024355886111962d2421a838f00d1002e005803f1ade20fc41b8015000a1aac004811f115235c44704015823e00fc0058d6f107a) (ReplayFast.packedGroup 6 0x63a00bc0030002032c07085090a56210443880a10c66017c2da88470f3e1ff40d485230e5600b40048089044e089403184df0a7a01b405980990bbe115485d84f9020a076c0038043066e0e541ae86e3055a202a000c48f0006005c025821d009e032c440852d108221c402f85b500e20b3c000871d0a0200dc41e404f8ae6005e00b88808097012c038804f0eaa2202027c04b002f000c000807109261b3416788cb0b3e030c72081cf002d012e001800100e215cc38e82cf009622040168493119603cc6b786ab107a201c38785c701863a44231404b80e20b3c0b5820b02d601c426d804f0efe082442d854d02f100e6113846300c500ae2968002803f00b466e4001800222040a2800105be2202000c08b0a4601c400f804b00023d2c4658d6f108e1e7c032808d0072118c016807109be00ac03683e1044a06ac04c806b016500e6291802d00e200e40bc80d4811b007c0eb4065800201c402584df0116039c03281750952149c13e40658a46007c03880011e96232c025808b005a307c69f84831aaa00e42f585ef1aa60d6c0e840018006012c00f808b0bfa0e3c0438001119635bc0eb883d01ca206435288d48003162400080710a2e1e040c4404b803e148c03280870fae012a032c0030a46007c0388f4b1196075c1c8802d044e34fa00fc0030186022c2fe8071000e007c470889d02ba019446a80d9116a132445b80eb1ad207cc156883d107e16d4249816b0b8e1ef40be88cb097e043426f83b70f11022e001808d011e148c296884110e2211c3cf808b00e215cc44e80cb00ca0774671813b0b6a018c03681970166086464f408f8006022c0988572811b148c016808b850e01c6454848f000600242b980030a3a022c44088b300a2140476e8461107e22d4046807108f2134c33982a511c203f44dd8235018901c600188810a02147404588b308c222d476e883d0b8e014400488cb072e23141bb816b03fa023c0368071005e060c63f80971836041c241800f1d1a0afc4784097818e03da047c0031102147404588b308c222d42808edd107e1ef441e85c7098e01441da88e1057e22740078065016a04bc0618e97090e10640fb408d8006204c03981d502e2232a045c48f11aa000c440852d10762074111889c8113089c0444019879201f400c408589521b243944061844e2404112404b82d60844025854b0b0616242c687e10ece1ca408f802d000901765c882171a7d016e112811119b1006600c80870799016603c8027004a00a428e80210ed50116003812e807f137c448402b879a1a6c0158e0e806f15144248036807b089c01a4003822a000c02280b9007e034401e81150a0614ac42387fd119a046201ec03d0282017201fc03f02b1013e3bf820902be15fc7e14045828a00f201fc03d028a02e40278115007e0c1438e8503099208840da8547066e0cec35580450f9a016201fc115060a00f40a280bf0a0606d419d803e809f050401ec48f0e5600d40438227005a31440b58060806f00b438740318e5600b2007c00f1a0a021c7c6400f801205ac63b8b27165616746828087044e340c02081650afa060c3db87b901c20f6c3068cc306160e6c0ef83af0a0a2f04654833708260ba417384ed06b900260188ac10e56003c02d80090022032c684859d060a310c594816b007a05e42bf819d0bde00dc4d186a0807b1cac00780090022341c004800f0e5600440658d0902d631dc07c81630f7620d43dc860d013603a468280871a0612740208151007a3432004c00900622b02004c05b056a1cac008800f00621424045804f1f7e00243ae87cb060a0212004c0e10e5600240a8898d12ca0a3c35989a8809f050401a8227009d022e018805b0e56004406580bd01fe31941a78d350282021600f8fbe8013038c004405b80622202027c0d901e20f2408d40318062013c02d80850a123b7441e854501961cc438c84c7107e20dc44e8fff059227aa042c509009e00c4007872b0022032c359808d0d563b7442387fd01c207dc661835d1a12079c19b800704f1016e284804f1dba20f42a2803101961c7409b87310d660232027ca19006300c445481a90a1a05644cf818d149d00c606585091dba21044388229107a003c395801100ca04ec0ee816d0c6604042da80f90062013c1d6805b05e2050424e8085148a25bc35982b51a190216042822f038e031c06f405b801e1cac00880cb023a054428681591a120ad44b7404f8a8a142406588eb11d2013c35587310e3621343f5830709d1013e47488eb0a8a206428480cb009e04843988ce71abe1c6c0f385490c761af2027c537011500c62da85091dba20f42a280cb0e3a1cc435586b30dde035c0a68d0503ce021c35e8fd11a05003e395800f00b61cac027802b010200c202dc72b009e00ac02d808f0d66086a047c04f011b1274456405b8e3a14240658731112e1de44558edb1ade3b7425d8879117d00c638e849d055a0afc166816b0472023401880f300b62282046c8c1117e230c463852d116e1b7c19f80eb1076030c3ef887d04ed00c606586b30d6e1abc45088ed11de229445d803103e603ac080810b110e379a045c8a90d66232a027c2ad009d003e04080cb0022127428482ad0116003c046808f0a56211c3fe817302b229143598a4e811f3fbc560408d8056357c673815f02ce)) (q (ReplayFast.packedGroup 6 0x360028009028a089c00b800d03a6008c0328020801b00240a28007000a004c032801a8013123c01e8004800f0014093814100790016247802d0012003c0068007044a05ac00f8c9d1aa20094641821d20ce1ee43c781111aa600141f681af01b62e4468280490066015403a401f80120034003816b0ece089432a8199000900260078007044a162409180091aa5003e0038225001a05ac641875d167e2cf410e8d3f0afa010400f85fd03be2f4c65a805f00ae017403487c90fd6023c3d8878b00860ba41738031101e32744368197001d023e5b08c8280d3001c112816b1906044c69f403185d20b9c407816510da1ec474080a0803f001c112807c801f087437485b5033201a46d68c9c801b001c0408225003d001e01880068007003c0014001801a0002046c2230005022e3ea8002810f21ec00040838c220002004c009028d01fe0d9800080fb35f4001407b8002063400140718872000a035ce450005019e5a4800280cb390400140638832000a02fc09300050176209800280af105c00140538a0a000a027c5010005012e15a800080930abc000404380120c2a01dc41b000500be0048a3c804b0334001402380122aa2010c0091549006e0048990803300244c440138012265a008c35d0001002e0048a1a800f00040018017010e0044070845d000e16fc66f815f0016012408f8012800f002400080030022005c043845d00321fd401080070fc20094127834f055609fc7c681ad00c6006c011803a804b000c0258d348043000c00c8017076e05ac3b3815b010e18fc0178133026a010c1f8807b00f2009401080910181009601281cd1376047c22a4043800600240008017005e04d419b801908ba05ac3b380870fea038413080f501ee270c40487b707b6013c156835d00861fea027c00900220edc0dd81cb0616073422a404b979610646954019802e0edc008801908ba077c024c0091436000c000800901c22684561852d031a211c52887fd00920d7419b824f000e1f8415d40498002002415682b51592137c70f40438ef214b4561402f8006005c0088087175205240968c5118c202544d18385083215bc63281e703be30947828c31029e063c7e887b10f7620d40178c67088e048c09c81a70aa61e0a017c5970bd2170c2a486ed0d5a0544634401188c6010c0d780010012010c0258011002e0fcc5a68ba9005e2f041a78bcb026a2e7402981a5175a317415a8ac88087000400b845d002203840168bba8023000400b83ef07ca0fcc2da80e108ba0edc02e804f0456029405180110bfa010c77a805e80230004001807f01c216fc008877e80870004001800900fe03840bc857f0be208240088b6f19ca064c0cf81350a5a07e4508401180221bf402180490581013e000800300ba015c00b83e501c20edc5f78419009e2fca02ec00300ae005c1f283f3076e012c02e8c090832013c23a405d8006000400b804b08ba0fcc01783ef07ca16d4070849d08c606bc5ba823900ba07cc2fe84191f1a31441a781351a55017600080090006265c55f82b5001d015e001801707ca0fcc1db80990152012c130804f835605e2025c01708ba118c0084031802e117401640178002000c004801717a602540708cdd0eba00c402586c70d26303420680a9172206c40d181971a9a320c0c787b701060f6c0e2830a8097000c0008035002e2f4c04a80e119ba04d43e58d31034206b40d7819519062e446a68c9d00aa37ac19e8914802f123c01883b700961a4c27a81050292001c0998051002e00b2025c48f0086031c462802c8087123c097851d005900c62868030806f015c6f540318062051401a4031893a00c401b81af035a0b3c0218169043e0144057404380120044100875f172100de0008003006a00dc02180110f960cdc09a8c0d00960e4402e80a917a5012e0048001132205ec55b40438002000c01b816b006a05a4006821f00961f2c69f81350722010c0e3804d039a07a2026c083052e1bca025c03700a1010e0008a41119e25ac159833702f500de0018001006205ac01a80e1006e05a41af86cd0c3a21744d380c3018e283c0c886330aaa0ef4200848b0bfa206c05088750ef214b455940378006002401687a1042234fc1c88aba8063000401a80e119ba00c405d813500a200b40b486cd02d6013442e89a70b9a06445074031800600040708cdd055a0b3c15f8011001a05a410f8cd10722290451f81b7066e009a00bc4df12021bf40a9400b8112089c00c4009891e00c4247800110c6002c3198037044a022400b804308aa026400180010012089c26f80e108c600e4101807d00da02cc3ce87f9142626644668a4a8087000c0048037044a089c26f84f90816076c231861a8017000c00080e101961cac0218ce319ca057c2f5800a8087000c000800901960384050886f0a8a04dc01b822709be021c02187ad1a8a35740ef81e719722f64644809302ca1ec43db8dc907b6072406785e30aa6174c30d40438006002401b822709be0b3c01c80670346064201bc00300020384065872b19ba35440af81e7006e06446a940378002000c0708cdd019635445e980950126079c64181df196a1d7418285e91e56072200bc00100061424065872b0a4600b4070852b108206a4438805f0142005c66e8d5103be079c65a8bd3190617a4049809503f6) (ReplayFast.packedGroup 5 0x91e00140018015000a00240008175010a00a428e80810d9a41bc1438207049205a40a1816f000e029c04e82ab03b2077c0f183370186185c13983c1055a07bc0368082800f0014014800104920a1c293800b04660b3c003400b85960002003c0050012143400082870a4e00a428e8175010a1b340b08169053210ac25284df1bc60184039801716e2092c0fa4001800a002404080030002001c0138337010e012c52740079496000e0048005000600ac4208871108e1ff441e85c70a3a020400383370022012c005812f0186003c05085fd001a004c00b81110b162f445c68063003a34f2006c00500a219c483786ab001a2ae2009c009000a089c00180810992013c00781e10b6a00ac42387fd000e0cdc00882ad007d003e002851d025e000c07e8007001600ac42387fd066e01fc0408159107a171c40c883b009e147c3198013002e177c04482271af6115403b800f000a13e420080c306d620a4355825d0bfa0034368803b1fa2079c57d82e318e9004e002851d025e030c001800700160564040822520de06e422580130d5601443388cdd02d6077c0264013800a000c040802b108e1ff4003833700220ab441e85c70dca1b34045400f80a20614480400b80160012001c005008e0024007800300962b02001c00f00a20afc001400f81ba001413d8019001e02041128111037e34bc02d81a30362004c3a740198072005c01a8111037e34bc5c681350b150036004805306cd0026247850d13320024006850d12d20014027852b108e1e7c41d881d0a1a02344c58017044e00e40368059013207aa006c00500121434000896e8013002400680050eaa003e00b8227041d0036002851d008a001408880090eaa089413d8081001a003c02d8c0b092a2e340d181b10027065c6408d4b006e326a007c00500121d5437281bf009e14ac41e85c720de0b0c366808b037100360028755044a04d401a4009891e001c0028009001704d44624009800a002400b822700a2143448782391332001415f816b002e089c48780fd0112020428e850d009e14ac41e88410b8e21c4005863303c202844c985b50bfa09d44148297053622e43ff400b800a0afc0b58017044e243c044850d0a7a42ec22a836b0c92061c2fe813d020a01e406181bd0c2d00260288159010214341128b3d19ba1d7400381ff037e013c295883b006a04d46068009196a0ba4173821300d62582004c0050a3a077c0978671022e01f2003c027000b002c0028007001205141138017001a004c00c806f00e100360048145000a089c24e800d0186005c0e98023004201ec033880d005d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27605 : (runProg 6 (evenMask 217) (s27605,get4 s27605 0) p27605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h70 h78 h79 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s27605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1154,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1154,Z1154⟩,⟨Z1890,(R Z7144 u64 64),Z1890,Z1890⟩,Z2746⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z1365,(R (R Z5788 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2155,(R Z7476 u40 40),Z2155,Z2155⟩,Z2880⟩,⟨⟨Z565,(R (R Z4586 u63 63) u127 127),Z565,Z565⟩,⟨(R Z1517 u77 77),(R Z6398 u64 64),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u45 Z2331 45),(R Z7748 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3089⟩,⟨⟨(R Z960 u20 20),(R (R Z5028 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1677,(R Z6863 u40 40),Z1677,Z1677⟩,(R u113 Z2550 113),Z3325⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1210,Z5657,Z1210,Z1210⟩,⟨Z1975,(R Z7289 u64 64),Z1975,Z1975⟩,Z2778⟩,⟨⟨(R Z326 u15 15),Z4084,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1404,(R (R Z5836 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u43 Z2224 43),(R Z7565 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z617,(R (R Z4646 u63 63) u127 127),Z617,Z617⟩,⟨(R u78 Z1555 78),(R Z6490 u64 64),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7791,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1026 84),(R (R Z5056 u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1769,(R Z6905 u70 70),Z1769,Z1769⟩,(R u49 Z2591 49),Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1284 90),Z5695,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2025,(R Z7359 u16 16),Z2025,Z2025⟩,(R Z2811 u63 63)⟩,⟨⟨(R Z455 u77 77),(R (R (R Z4368 u22 22) u63 63) u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u90 Z1442 90),(R (R Z5867 u63 63) u127 127),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2245 43),Z7647,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2973⟩,⟨⟨(R u79 (R u78 Z804 78) 79),Z4712,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R Z1597 u15 15) u63 63),(R Z6686 u64 64),(R (R Z1597 u15 15) u63 63),(R (R Z1597 u15 15) u63 63)⟩,⟨(R u49 Z2495 49),Z7825,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3189⟩,⟨⟨Z1057,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1057,Z1057⟩,⟨(R u107 Z1830 107),(R (R Z7000 u64 64) u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2651 u20 20),Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1345 90),(R (R Z5746 u63 63) u127 127),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2083,(R (R Z7391 u16 16) u64 64),Z2083,Z2083⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4544,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1471,(R Z6082 u70 70),Z1471,Z1471⟩,⟨(R u107 Z2277 107),Z7683,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4972 u87 87),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1653,Z6786,Z1653,Z1653⟩,⟨(R u113 Z2517 113),(R Z7852 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3308⟩,⟨⟨Z1126,(R (R (R Z5507 u22 22) u63 63) u127 127),Z1126,Z1126⟩,⟨Z1870,(R (R Z7062 u16 16) u40 40),Z1870,Z1870⟩,Z2675,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1158,(R Z5574 u87 87),Z1158,Z1158⟩,⟨(R u109 Z1925 109),(R Z7157 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2757 u22 22)⟩,⟨⟨(R u1 Z206 1),Z3863,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1383,(R (R Z5806 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2178,(R Z7487 u64 64),Z2178,Z2178⟩,Z2884⟩,⟨⟨Z581,Z4600,Z581,Z581⟩,⟨(R (R Z1541 u22 22) u26 26),Z6414,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2337 45),(R Z7765 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3096⟩,⟨⟨(R u84 Z972 84),Z5040,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6869 u40 40),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2554 113),Z3339⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1238 84),Z5666,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1986,(R (R Z7314 u16 16) u40 40),Z1986,Z1986⟩,Z2782⟩,⟨⟨(R u8 Z354 8),Z4104,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1410,Z5845,Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R Z7596 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2942⟩,⟨⟨(R u78 (R (R Z719 u70 70) u77 77) 78),Z4676,(R u78 (R (R Z719 u70 70) u77 77) 78),(R u78 (R (R Z719 u70 70) u77 77) 78)⟩,⟨(R u78 Z1559 78),(R Z6566 u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7797 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3153 u127 127)⟩,⟨⟨(R u84 Z1030 84),(R (R Z5427 u22 22) u87 87),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1780,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1780,Z1780⟩,(R u113 Z2605 113),Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1306,Z5700,Z1306,Z1306⟩,⟨Z2035,(R (R Z7369 u16 16) u64 64),Z2035,Z2035⟩,Z2819⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4472,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5872 u63 63) u127 127),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2249 43),Z7656,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2983⟩,⟨⟨(R u78 Z815 78),(R (R Z4720 u63 63) u127 127),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u79 Z1610 79),(R Z6724 u70 70),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2505 49),(R Z7833 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3206⟩,⟨⟨(R Z1067 u22 22),(R Z5483 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1841,(R (R Z7010 u40 40) u70 70),Z1841,Z1841⟩,(R u84 Z2661 84),Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1349 90),Z5758,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2092,(R (R Z7397 u16 16) u64 64),Z2092,Z2092⟩,Z2867⟩,⟨⟨(R u43 Z521 43),(R (R Z4552 u63 63) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1475,Z6118,Z1475,Z1475⟩,⟨(R u45 Z2300 45),Z7701,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R Z4978 u63 63) u87 87) u127 127),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1660,(R Z6812 u40 40),Z1660,Z1660⟩,Z2522,(R Z3312 u127 127)⟩,⟨⟨Z1136,(R Z5527 u87 87),Z1136,Z1136⟩,⟨Z1877,(R Z7089 u40 40),Z1877,Z1877⟩,(R u49 Z2694 49),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1163,(R Z5579 u87 87),Z1163,Z1163⟩,⟨Z1943,(R Z7169 u64 64),Z1943,Z1943⟩,Z2769⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3874,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨Z1388,(R (R Z5815 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2203,(R Z7521 u64 64),Z2203,Z2203⟩,Z2889⟩,⟨⟨(R Z590 u16 16),Z4616,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1547,Z6430,Z1547,Z1547⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7775 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3101⟩,⟨⟨(R u84 Z1018 84),Z5045,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1742,(R (R Z6873 u40 40) u64 64),Z1742,Z1742⟩,(R u113 Z2558 113),Z3372⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5671 u63 63) u127 127),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z1993 u70 70),(R (R Z7331 u16 16) u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2786⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R Z4118 u63 63) u127 127),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1420,Z5855,Z1420,Z1420⟩,⟨(R u107 Z2234 107),(R Z7617 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2957⟩,⟨⟨(R u79 Z755 79),Z4688,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u90 Z1563 90),(R Z6597 u64 64),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨Z2480,(R (R Z7807 u40 40) u64 64),Z2480,Z2480⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1034 84),(R Z5449 u22 22),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u43 Z1789 43),(R (R Z6958 u64 64) u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2617 113),Z3488⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R u90 Z1337 90),(R (R Z5707 u63 63) u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2046 u111 111),(R (R Z7382 u16 16) u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨Z489,Z4494,Z489,Z489⟩,⟨(R u90 Z1455 90),(R Z6005 u40 40),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2269 107),(R Z7667 u40 40),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4954 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,(R Z6747 u64 64),Z1627,Z1627⟩,⟨(R u113 Z2509 113),(R (R Z7839 u40 40) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3210⟩,⟨⟨(R Z1089 u87 87),(R Z5495 u22 22),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1858 u40 40),(R (R Z7024 u40 40) u70 70),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u84 Z2667 84),Z3546⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3829,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1354 90),(R (R Z5773 u63 63) u127 127),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R Z2100 u72 72),(R Z7428 u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2871⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4570,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1497,(R Z6166 u64 64),Z1497,Z1497⟩,⟨(R u109 Z2315 109),(R (R Z7722 u40 40) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z5006,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1665,(R Z6833 u40 40),Z1665,Z1665⟩,(R u49 Z2526 49),Z3316⟩,⟨⟨(R Z1145 u70 70),(R Z5539 u87 87),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1881,(R Z7112 u40 40),Z1881,Z1881⟩,(R u113 Z2714 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1167,Z1167⟩,⟨Z1962,Z7195,Z1962,Z1962⟩,Z2773⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1398,Z5829,Z1398,Z1398⟩,⟨(R u43 Z2213 43),(R Z7546 u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2893⟩,⟨⟨Z613,Z4636,Z613,Z613⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z6445 u64 64),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u109 Z2363 109),(R Z7783 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3105⟩,⟨⟨(R u84 Z1022 84),(R (R Z5050 u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1754,(R Z6883 u64 64),Z1754,Z1754⟩,(R u49 Z2578 49),Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1278 u26 26),Z5685,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2017 u40 40),(R Z7340 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2797⟩,⟨⟨(R u1 Z414 1),(R Z4352 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z5861 u63 63) u127 127),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7631 u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z2968 u26 26)⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),Z4700,(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨Z1573,(R Z6626 u64 64),Z1573,Z1573⟩,⟨(R Z2484 u111 111),(R Z7817 u64 64),(R Z2484 u111 111),(R Z2484 u111 111)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u84 Z1038 84),(R Z5455 u22 22),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1818 107),(R (R Z6976 u40 40) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2639,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1341 90),Z5736,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2077,(R (R Z7386 u16 16) u40 40),Z2077,Z2077⟩,Z2841⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4522,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1467,Z6014,Z1467,Z1467⟩,⟨(R u107 Z2273 107),(R Z7675 u40 40),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2993⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4965 u22 22) u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6769 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7847 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3304⟩,⟨⟨(R Z1094 u87 87),(R Z5499 u22 22),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1864,(R (R Z7035 u64 64) u70 70),Z1864,Z1864⟩,Z2671,Z3557⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3842,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1359 90),Z5780,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7457,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2876⟩,⟨⟨(R u107 Z554 107),Z4579,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1510,Z6298,Z1510,Z1510⟩,⟨(R u109 Z2325 109),Z7737,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z954,Z5015,Z954,Z954⟩,⟨Z1671,Z6852,Z1671,Z1671⟩,(R u49 Z2530 49),Z3320⟩,⟨⟨Z1150,(R Z5546 u87 87),Z1150,Z1150⟩,⟨Z1886,(R Z7131 u40 40),Z1886,Z1886⟩,(R u113 Z2725 113),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1155,(R Z5563 u87 87),Z1155,Z1155⟩,⟨(R u45 Z1892 45),(R Z7146 u40 40),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2748⟩,⟨⟨(R u1 Z195 1),Z3859,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1368,(R (R Z5795 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2175,(R (R Z7478 u40 40) u64 64),Z2175,Z2175⟩,Z2881⟩,⟨⟨Z568,(R (R Z4587 u63 63) u127 127),Z568,Z568⟩,⟨Z1519,Z6402,Z1519,Z1519⟩,⟨(R u45 Z2332 45),(R Z7753 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3090⟩,⟨⟨Z962,Z5031,Z962,Z962⟩,⟨Z1678,Z6865,Z1678,Z1678⟩,(R u113 Z2551 113),Z3328⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1211 8),Z5661,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1980,(R (R Z7301 u16 16) u40 40),Z1980,Z1980⟩,Z2779⟩,⟨⟨(R u79 Z341 79),Z4098,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1407,(R (R Z5837 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R Z7566 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u78 Z709 78),(R (R Z4647 u63 63) u127 127),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u90 Z1556 90),(R Z6491 u64 64),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨Z2435,(R Z7793 u64 64),Z2435,Z2435⟩,(R u109 Z3141 109)⟩,⟨⟨(R u84 Z1027 84),(R (R Z5419 u22 22) u87 87),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1773,(R Z6910 u70 70),Z1773,Z1773⟩,(R u113 Z2602 113),Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1286 90),Z5696,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2026,(R (R Z7361 u16 16) u64 64),Z2026,Z2026⟩,(R Z2812 u63 63)⟩,⟨⟨Z459,(R Z4384 u87 87),Z459,Z459⟩,⟨(R u90 Z1443 90),(R (R Z5868 u63 63) u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2246 43),(R Z7651 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u79 (R u78 Z806 78) 79),Z4714,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1599,(R Z6698 u64 64),Z1599,Z1599⟩,⟨(R u49 Z2496 49),(R Z7826 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3195⟩,⟨⟨(R Z1063 u22 22),(R Z5469 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1833,(R (R Z7003 u40 40) u70 70),Z1833,Z1833⟩,(R Z2652 u20 20),Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1346 90),(R (R Z5749 u63 63) u127 127),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2086,(R Z7392 u16 16),Z2086,Z2086⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4546,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1472,(R Z6086 u70 70),Z1472,Z1472⟩,⟨(R u107 Z2278 107),(R Z7684 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4973 u87 87),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1655,(R Z6787 u40 40),Z1655,Z1655⟩,(R u113 Z2518 113),Z3309⟩,⟨⟨Z1128,(R (R (R Z5508 u22 22) u63 63) u127 127),Z1128,Z1128⟩,⟨Z1874,(R Z7065 u16 16),Z1874,Z1874⟩,Z2681,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1159,(R Z5575 u87 87),Z1159,Z1159⟩,⟨(R u109 Z1930 109),(R Z7160 u40 40),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2759 u22 22)⟩,⟨⟨(R u65 Z232 65),Z3864,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1384,Z5808,Z1384,Z1384⟩,⟨Z2195,(R Z7488 u64 64),Z2195,Z2195⟩,Z2885⟩,⟨⟨(R Z586 u16 16),Z4604,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z6418,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2356 109),(R Z7767 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3097⟩,⟨⟨(R Z988 u87 87),(R (R Z5041 u63 63) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6870 u40 40),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2555 113),Z3341⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1240 84),Z5667,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1990,(R Z7317 u16 16),Z1990,Z1990⟩,Z2783⟩,⟨⟨(R u8 Z356 8),Z4112,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1411,(R (R Z5846 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R Z7604 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2946⟩,⟨⟨(R u78 (R Z720 u77 77) 78),Z4678,(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨Z1560,(R Z6567 u64 64),Z1560,Z1560⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7802 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3158⟩,⟨⟨(R u84 Z1031 84),(R (R Z5428 u22 22) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1781,(R Z6939 u70 70),Z1781,Z1781⟩,(R u113 Z2612 113),Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1334 90),(R (R Z5701 u63 63) u127 127),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2041,(R (R Z7371 u16 16) u40 40),Z2041,Z2041⟩,(R Z2834 u127 127)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4476,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1452 90),Z5903,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2250 43),(R Z7659 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2984⟩,⟨⟨(R u78 Z816 78),Z4724,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z6725 u40 40) u70 70),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2506 113),(R Z7834 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3207⟩,⟨⟨Z1076,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1076,Z1076⟩,⟨Z1847,(R (R Z7015 u64 64) u70 70),Z1847,Z1847⟩,Z2662,Z3525⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,⟨(R u90 Z1350 90),(R (R Z5760 u63 63) u127 127),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2097 u72 72),(R Z7410 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2868⟩,⟨⟨(R u43 Z522 43),Z4556,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,Z6150,Z1477,Z1477⟩,⟨(R u45 Z2309 45),(R Z7704 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4996,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1661,(R Z6817 u64 64),Z1661,Z1661⟩,(R u49 Z2523 49),(R Z3313 u127 127)⟩,⟨⟨(R Z1142 u70 70),(R (R (R Z5531 u63 63) u87 87) u127 127),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1878,(R Z7094 u64 64),Z1878,Z1878⟩,(R u113 Z2708 113),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1164,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1164,Z1164⟩,⟨Z1950,(R Z7171 u64 64),Z1950,Z1950⟩,Z2770⟩,⟨⟨(R u8 Z251 8),Z3875,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1390,(R (R Z5816 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2204,Z7535,Z2204,Z2204⟩,Z2890⟩,⟨⟨(R Z591 u16 16),(R (R Z4618 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u78 Z1548 78),Z6434,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2360 109),(R Z7776 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3102⟩,⟨⟨(R u84 Z1019 84),(R (R Z5046 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1743,(R Z6877 u64 64),Z1743,Z1743⟩,Z2574,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z5675,Z1254,Z1254⟩,⟨(R Z1994 u70 70),(R (R Z7337 u16 16) u40 40),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2787⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z4119 u63 63) u127 127),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1423,(R (R Z5856 u63 63) u127 127),Z1423,Z1423⟩,⟨(R u107 Z2238 107),(R Z7618 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2958⟩,⟨⟨(R u79 Z756 79),(R (R Z4690 u63 63) u127 127),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z6598 u64 64),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨Z2481,(R Z7811 u64 64),Z2481,Z2481⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z1035 84),(R Z5451 u22 22),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u43 Z1793 43),(R (R Z6965 u40 40) u70 70),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2626,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1338 90),(R (R Z5716 u63 63) u127 127),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2047 u111 111),(R (R Z7383 u16 16) u40 40),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4512 u63 63) u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u84 Z1457 84),(R Z6006 u40 40),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2270 107),(R Z7672 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2989⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4961 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,(R Z6758 u40 40),Z1630,Z1630⟩,⟨(R u113 Z2510 113),(R (R Z7841 u40 40) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3301⟩,⟨⟨(R Z1090 u87 87),(R Z5496 u22 22),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1859 u40 40),(R (R (R Z7026 u40 40) u64 64) u70 70),(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2668,Z3547⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3830,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1355 90),Z5774,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R Z2101 u72 72),(R Z7433 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2873⟩,⟨⟨(R u107 Z547 107),Z4572,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1503,Z6182,Z1503,Z1503⟩,⟨(R u109 Z2316 109),(R Z7729 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u90 Z926 90),Z5007,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1666,(R Z6838 u64 64),Z1666,Z1666⟩,(R u49 Z2527 49),Z3317⟩,⟨⟨(R Z1146 u70 70),(R (R (R Z5541 u63 63) u87 87) u127 127),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1882,Z7114,Z1882,Z1882⟩,(R u113 Z2718 113),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1173,(R (R (R Z5586 u63 63) u87 87) u127 127),Z1173,Z1173⟩,⟨(R Z1964 u40 40),(R Z7201 u64 64),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2774⟩,⟨⟨(R u8 Z303 8),Z3881,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1399,Z5830,Z1399,Z1399⟩,⟨(R u43 Z2214 43),(R Z7554 u40 40),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z614,Z4640,Z614,Z614⟩,⟨(R u90 Z1552 90),(R Z6446 u64 64),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7786 u40 40) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u84 Z1023 84),(R (R Z5053 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1755,(R (R Z6895 u40 40) u70 70),Z1755,Z1755⟩,(R u49 Z2579 49),Z3392⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1279 u26 26),(R (R Z5686 u63 63) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2018 u40 40),(R Z7341 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R Z2808 u63 63)⟩,⟨⟨(R u1 Z420 1),(R Z4355 u22 22),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1437 u20 20) u26 26),(R (R Z5862 u63 63) u127 127),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨Z2242,(R Z7632 u64 64),Z2242,Z2242⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),Z4704,(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨Z1574,(R Z6650 u64 64),Z1574,Z1574⟩,⟨(R Z2485 u111 111),(R Z7818 u40 40),(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3185⟩,⟨⟨(R u84 Z1039 84),(R Z5458 u22 22),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u107 Z1819 107),(R (R Z6981 u64 64) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2640,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1342 90),(R (R Z5737 u63 63) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2078,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2078,Z2078⟩,Z2844⟩,⟨⟨(R u78 Z498 78),Z4532,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1468,Z6018,Z1468,Z1468⟩,⟨(R u107 Z2274 107),(R Z7676 u40 40),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4967 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6772 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7848 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3305⟩,⟨⟨Z1122,(R Z5500 u22 22),Z1122,Z1122⟩,⟨Z1866,(R (R Z7036 u64 64) u70 70),Z1866,Z1866⟩,(R u84 Z2672 84),Z3559⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3843,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1360,(R (R Z5782 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7460 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2877⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4580,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1513 u77 77),(R Z6345 u64 64),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z7740 u64 64),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3079⟩,⟨⟨(R Z957 u20 20),Z5016,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1672,(R Z6855 u64 64),Z1672,Z1672⟩,(R u49 Z2531 49),Z3321⟩,⟨⟨Z1151,(R Z5548 u87 87),Z1151,Z1151⟩,⟨Z1887,(R Z7136 u64 64),Z1887,Z1887⟩,(R u113 Z2726 113),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1156,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1156,Z1156⟩,⟨(R u109 Z1918 109),(R Z7151 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2755⟩,⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,(R (R Z5801 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2176,(R Z7482 u64 64),Z2176,Z2176⟩,Z2882⟩,⟨⟨Z573,(R (R Z4588 u63 63) u127 127),Z573,Z573⟩,⟨Z1523,Z6406,Z1523,Z1523⟩,⟨(R u45 Z2334 45),(R (R Z7758 u40 40) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3094⟩,⟨⟨(R u84 Z970 84),Z5034,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6867,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2552 113),Z3333⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z1221 8),(R (R Z5662 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1981,(R (R Z7306 u16 16) u64 64),Z1981,Z1981⟩,Z2780⟩,⟨⟨(R u79 Z344 79),Z4100,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1408,Z5841,Z1408,Z1408⟩,⟨(R u107 Z2226 107),(R Z7577 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z710 78),(R (R Z4648 u63 63) u127 127),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z6530 u64 64),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7795 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u84 Z1028 84),(R (R Z5421 u22 22) u87 87),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1778,(R (R Z6920 u16 16) u70 70),Z1778,Z1778⟩,(R u113 Z2603 113),Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1287 90),(R (R Z5697 u63 63) u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2029,(R (R Z7364 u16 16) u40 40),Z2029,Z2029⟩,(R Z2813 u63 63)⟩,⟨⟨Z463,(R Z4404 u87 87),Z463,Z463⟩,⟨(R u84 Z1448 84),(R (R Z5870 u63 63) u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2247 43),Z7652,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2978⟩,⟨⟨(R u79 (R u78 Z807 78) 79),Z4716,(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u79 Z1601 79),(R Z6706 u64 64),(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u49 Z2499 49),(R Z7831 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3198⟩,⟨⟨(R Z1064 u22 22),(R (R (R Z5472 u22 22) u63 63) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1837,(R Z7005 u70 70),Z1837,Z1837⟩,(R Z2653 u20 20),Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1347 90),(R (R Z5751 u63 63) u127 127),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2087,(R (R Z7394 u16 16) u64 64),Z2087,Z2087⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u90 Z505 90),Z4548,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1473,(R Z6090 u70 70),Z1473,Z1473⟩,⟨Z2294,(R Z7686 u64 64),Z2294,Z2294⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4974 u87 87),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1658,(R Z6792 u64 64),Z1658,Z1658⟩,(R u113 Z2519 113),Z3310⟩,⟨⟨Z1132,(R Z5524 u87 87),Z1132,Z1132⟩,⟨Z1875,(R (R Z7067 u16 16) u64 64),Z1875,Z1875⟩,(R u49 Z2682 49),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1160,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1160,Z1160⟩,⟨(R u109 Z1931 109),(R (R Z7162 u40 40) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2762⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1385,(R (R Z5810 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2201,(R Z7500 u64 64),Z2201,Z2201⟩,Z2886⟩,⟨⟨(R Z587 u16 16),Z4608,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6422,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2357 109),(R Z7768 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3099⟩,⟨⟨(R u84 Z1016 84),Z5042,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6871 u40 40),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2556 113),Z3351⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z1242,Z5669,Z1242,Z1242⟩,⟨(R Z1991 u70 70),(R Z7320 u16 16),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2784⟩,⟨⟨(R u8 Z359 8),Z4116,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1413,(R (R Z5852 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u107 Z2232 107),(R Z7611 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2949⟩,⟨⟨(R u78 (R (R Z721 u70 70) u77 77) 78),Z4680,(R u78 (R (R Z721 u70 70) u77 77) 78),(R u78 (R (R Z721 u70 70) u77 77) 78)⟩,⟨(R u78 Z1561 78),(R Z6578 u40 40),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7803 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3176⟩,⟨⟨(R u84 Z1032 84),(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1782,(R (R Z6945 u64 64) u70 70),Z1782,Z1782⟩,(R u113 Z2614 113),Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1335 90),(R (R Z5704 u63 63) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2043 u111 111),(R Z7374 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4480,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5966 u16 16),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2251 43),(R Z7661 u40 40),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u78 Z819 78),(R (R Z4728 u63 63) u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1625,(R (R Z6730 u64 64) u70 70),Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R (R Z7836 u40 40) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3208⟩,⟨⟨Z1077,(R (R (R Z5493 u22 22) u63 63) u127 127),Z1077,Z1077⟩,⟨Z1851,(R Z7019 u70 70),Z1851,Z1851⟩,(R u84 Z2663 84),Z3536⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨(R u90 Z1351 90),Z5766,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2098 u72 72),(R Z7422 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2869⟩,⟨⟨(R u43 Z528 43),Z4560,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1493,Z6154,Z1493,Z1493⟩,⟨(R u45 Z2312 45),(R Z7711 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3052⟩,⟨⟨(R u84 Z922 84),Z4997,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1662,(R Z6823 u40 40),Z1662,Z1662⟩,(R u49 Z2524 49),(R Z3314 u127 127)⟩,⟨⟨Z1143,(R Z5532 u87 87),Z1143,Z1143⟩,⟨Z1879,(R Z7101 u40 40),Z1879,Z1879⟩,(R u113 Z2712 113),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1165,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1165,Z1165⟩,⟨Z1960,(R Z7172 u64 64),Z1960,Z1960⟩,Z2771⟩,⟨⟨(R u8 Z260 8),Z3876,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1393,(R (R Z5822 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2205,(R Z7538 u64 64),Z2205,Z2205⟩,Z2891⟩,⟨⟨Z602,(R (R Z4620 u63 63) u127 127),Z602,Z602⟩,⟨Z1549,Z6438,Z1549,Z1549⟩,⟨(R u109 Z2361 109),Z7778,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3103⟩,⟨⟨(R u84 Z1020 84),Z5048,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1746,(R Z6880 u64 64),Z1746,Z1746⟩,Z2575,Z3378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1275 u26 26),(R (R Z5679 u63 63) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z1995 u70 70),(R Z7338 u16 16),(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2791⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z4120 u63 63) u127 127),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1432,(R (R Z5859 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u107 Z2239 107),(R (R Z7622 u40 40) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2960⟩,⟨⟨(R u79 Z758 79),(R (R Z4692 u63 63) u127 127),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u78 Z1565 78),(R Z6599 u64 64),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R Z2482 u111 111),(R Z7814 u64 64),(R Z2482 u111 111),(R Z2482 u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1036 84),(R (R (R Z5453 u22 22) u63 63) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1807,(R (R Z6970 u64 64) u70 70),Z1807,Z1807⟩,Z2628,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1339 90),(R (R Z5724 u63 63) u127 127),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2048 u111 111),(R (R Z7384 u16 16) u40 40),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R u78 Z492 78),Z4520,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u84 Z1459 84),(R Z6007 u40 40),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2271 107),(R Z7673 u40 40),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4962 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1636,(R Z6764 u16 16),Z1636,Z1636⟩,⟨(R u113 Z2511 113),(R (R Z7842 u40 40) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3302⟩,⟨⟨(R Z1091 u87 87),(R Z5497 u22 22),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1862 u40 40),(R (R Z7030 u64 64) u70 70),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u84 Z2669 84),Z3553⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3831,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1356 90),Z5776,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2102,(R Z7443 u64 64),Z2102,Z2102⟩,Z2874⟩,⟨⟨(R u107 Z548 107),Z4576,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1505,(R Z6242 u16 16),Z1505,Z1505⟩,⟨(R u109 Z2322 109),(R Z7731 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u90 Z927 90),Z5009,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1668,(R Z6842 u40 40),Z1668,Z1668⟩,(R u49 Z2528 49),Z3318⟩,⟨⟨(R Z1147 u70 70),(R Z5544 u87 87),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1884,(R Z7117 u64 64),Z1884,Z1884⟩,(R u113 Z2719 113),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,Z5655,Z1201,Z1201⟩,⟨Z1970,(R Z7264 u64 64),Z1970,Z1970⟩,Z2775⟩,⟨⟨(R u8 Z306 8),Z3934,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1400,(R (R Z5831 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u43 Z2222 43),(R (R Z7556 u40 40) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2921 113)⟩,⟨⟨Z615,Z4644,Z615,Z615⟩,⟨(R u78 Z1553 78),(R Z6447 u64 64),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7787,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u84 Z1024 84),Z5054,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1756,(R (R Z6900 u64 64) u70 70),Z1756,Z1756⟩,(R u49 Z2588 49),Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1281 90),Z5691,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2020 u40 40),(R (R Z7342 u16 16) u64 64),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R Z2809 u63 63)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4365 u22 22) u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R Z5865 u63 63) u127 127),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u43 Z2243 43),(R Z7642 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R Z4708 u63 63) u127 127),(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨Z1577,(R (R Z6669 u40 40) u64 64),Z1577,Z1577⟩,⟨(R u49 Z2490 49),(R Z7820 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3186⟩,⟨⟨(R u84 Z1040 84),(R Z5460 u22 22),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u107 Z1827 107),(R (R Z6991 u64 64) u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2645,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1343 90),Z5741,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2080,(R Z7388 u16 16),Z2080,Z2080⟩,Z2847⟩,⟨⟨Z500,Z4536,Z500,Z500⟩,⟨Z1469,(R Z6026 u64 64),Z1469,Z1469⟩,⟨(R u107 Z2275 107),(R (R Z7677 u40 40) u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4968 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6773 u16 16) u40 40),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7850 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3306⟩,⟨⟨Z1123,(R (R (R Z5502 u22 22) u63 63) u127 127),Z1123,Z1123⟩,⟨Z1867,(R Z7054 u16 16),Z1867,Z1867⟩,(R u84 Z2673 84),Z3561⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3847,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1361,(R (R Z5785 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7467 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2878⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4584,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R Z1515 u77 77),(R Z6346 u64 64),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2329,Z7743,Z2329,Z2329⟩,Z3083⟩,⟨⟨(R Z958 u20 20),Z5018,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1673,(R Z6857 u40 40),Z1673,Z1673⟩,(R u49 Z2532 49),Z3322⟩,⟨⟨Z1152,(R Z5549 u87 87),Z1152,Z1152⟩,⟨Z1888,(R Z7139 u40 40),Z1888,Z1888⟩,Z2734,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1157,(R Z5572 u87 87),Z1157,Z1157⟩,⟨(R u109 Z1924 109),(R Z7152 u40 40),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2756 u22 22)⟩,⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,Z5802,Z1371,Z1371⟩,⟨Z2177,(R Z7485 u64 64),Z2177,Z2177⟩,Z2883⟩,⟨⟨Z579,Z4592,Z579,Z579⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z6410,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2335 45),(R Z7762 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3095⟩,⟨⟨(R u84 Z971 84),(R (R Z5035 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6868 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2553 113),Z3337⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1223 u20 20) u22 22),Z5664,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z1983,(R Z7308 u16 16),Z1983,Z1983⟩,Z2781⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4102,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1409,(R (R Z5842 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u107 Z2228 107),(R Z7587 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 (R (R Z718 u70 70) u77 77) 78),(R (R Z4672 u63 63) u127 127),(R u78 (R (R Z718 u70 70) u77 77) 78),(R u78 (R (R Z718 u70 70) u77 77) 78)⟩,⟨(R u90 Z1558 90),(R Z6565 u64 64),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7796 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u84 Z1029 84),(R (R Z5423 u22 22) u87 87),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1779,(R (R (R Z6926 u16 16) u40 40) u70 70),Z1779,Z1779⟩,(R u113 Z2604 113),Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1293,Z5699,Z1293,Z1293⟩,⟨Z2032,(R Z7366 u16 16),Z2032,Z2032⟩,Z2816⟩,⟨⟨Z474,(R (R (R Z4420 u63 63) u87 87) u127 127),Z474,Z474⟩,⟨Z1449,(R (R Z5871 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u43 Z2248 43),(R Z7654 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u79 Z810 79),(R (R Z4718 u63 63) u127 127),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u79 Z1604 79),(R Z6719 u70 70),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2502 49),(R Z7832 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3199⟩,⟨⟨(R Z1065 u22 22),(R (R (R Z5480 u22 22) u63 63) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1840,(R (R Z7008 u64 64) u70 70),Z1840,Z1840⟩,(R Z2654 u20 20),Z3519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1348 90),(R (R Z5752 u63 63) u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2089,(R (R Z7396 u16 16) u64 64),Z2089,Z2089⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u43 Z516 43),(R (R Z4550 u63 63) u127 127),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1474,(R (R Z6098 u64 64) u70 70),Z1474,Z1474⟩,⟨(R u45 Z2299 45),(R Z7687 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4976 u87 87),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1659,(R Z6800 u40 40),Z1659,Z1659⟩,(R u113 Z2521 113),(R Z3311 u127 127)⟩,⟨⟨Z1134,(R Z5526 u87 87),Z1134,Z1134⟩,⟨Z1876,(R Z7081 u64 64),Z1876,Z1876⟩,(R u49 Z2688 49),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R Z5578 u87 87),Z1161,Z1161⟩,⟨Z1939,(R Z7166 u64 64),Z1939,Z1939⟩,Z2764⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1387,(R (R Z5813 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2202,(R Z7511 u64 64),Z2202,Z2202⟩,Z2888⟩,⟨⟨(R Z588 u16 16),Z4612,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1546 90),(R Z6426 u40 40),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u109 Z2358 109),Z7772,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3100⟩,⟨⟨(R u84 Z1017 84),Z5044,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1731,(R Z6872 u40 40),Z1731,Z1731⟩,(R u113 Z2557 113),Z3357⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1245 84),Z5670,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z1992 u70 70),(R (R Z7326 u16 16) u40 40),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2785⟩,⟨⟨(R u8 Z365 8),(R (R Z4117 u63 63) u127 127),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1419,Z5854,Z1419,Z1419⟩,⟨(R u107 Z2233 107),(R Z7612 u40 40),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2952⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4684,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z6586,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨Z2476,(R Z7805 u40 40),Z2476,Z2476⟩,Z3177⟩,⟨⟨(R u84 Z1033 84),(R Z5444 u22 22),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1784,(R (R Z6953 u40 40) u70 70),Z1784,Z1784⟩,(R u113 Z2616 113),Z3439⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3771,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u90 Z1336 90),(R (R Z5706 u63 63) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2044 u111 111),(R (R Z7377 u16 16) u40 40),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u78 Z486 78),Z4490,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5978,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2252 43),(R Z7666 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4732 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,(R Z6742 u40 40),Z1626,Z1626⟩,⟨(R u113 Z2508 113),(R Z7837 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3209⟩,⟨⟨Z1078,(R Z5494 u22 22),Z1078,Z1078⟩,⟨Z1853,(R (R Z7021 u64 64) u70 70),Z1853,Z1853⟩,(R u84 Z2664 84),Z3545⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3827,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1353 90),(R (R Z5767 u63 63) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2099 u72 72),Z7424,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2870⟩,⟨⟨(R u107 Z542 107),Z4568,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1494,Z6158,Z1494,Z1494⟩,⟨(R u109 Z2314 109),(R Z7717 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3067⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R Z5001 u63 63) u127 127),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1664,(R Z6828 u64 64),Z1664,Z1664⟩,(R u49 Z2525 49),(R Z3315 u127 127)⟩,⟨⟨(R Z1144 u70 70),(R Z5536 u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1880,Z7111,Z1880,Z1880⟩,(R u113 Z2713 113),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1166,(R Z5584 u87 87),Z1166,Z1166⟩,⟨Z1961,(R (R Z7182 u16 16) u40 40),Z1961,Z1961⟩,Z2772⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3878,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1397,(R (R Z5827 u63 63) u127 127),Z1397,Z1397⟩,⟨Z2206,(R Z7545 u64 64),Z2206,Z2206⟩,Z2892⟩,⟨⟨Z612,Z4632,Z612,Z612⟩,⟨(R u90 Z1550 90),Z6442,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7781 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3104⟩,⟨⟨(R u84 Z1021 84),Z5049,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1748,(R Z6882 u64 64),Z1748,Z1748⟩,(R u49 Z2576 49),Z3380⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1276 u26 26),Z5682,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1996,(R Z7339 u16 16),Z1996,Z1996⟩,Z2794⟩,⟨⟨Z406,(R Z4332 u22 22),Z406,Z406⟩,⟨(R (R Z1434 u20 20) u26 26),Z5860,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2240 107),(R Z7626 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2963⟩,⟨⟨(R u79 Z767 79),Z4696,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1572,(R Z6606 u40 40),Z1572,Z1572⟩,⟨(R Z2483 u111 111),(R Z7816 u64 64),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z1037 84),(R Z5454 u22 22),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u107 Z1815 107),(R Z6972 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2633,Z3493⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1340 90),(R (R Z5731 u63 63) u127 127),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2076,(R (R Z7385 u16 16) u40 40),Z2076,Z2076⟩,Z2840⟩,⟨⟨(R u78 Z496 78),Z4521,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1466,Z6010,Z1466,Z1466⟩,⟨(R u107 Z2272 107),(R Z7674 u40 40),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4963 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1647 u64 64),(R Z6767 u16 16),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2512 113),(R Z7845 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3303⟩,⟨⟨Z1093,(R (R (R Z5498 u22 22) u63 63) u127 127),Z1093,Z1093⟩,⟨(R Z1863 u40 40),(R (R Z7033 u64 64) u70 70),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u84 Z2670 84),Z3555⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3832,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1358 90),(R (R Z5778 u63 63) u127 127),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7452 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2875⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4577,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1507,(R (R Z6270 u16 16) u40 40),Z1507,Z1507⟩,⟨(R u109 Z2323 109),Z7736,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z936,(R (R Z5011 u63 63) u127 127),Z936,Z936⟩,⟨Z1669,(R Z6850 u40 40),Z1669,Z1669⟩,(R u49 Z2529 49),Z3319⟩,⟨⟨Z1149,(R Z5545 u87 87),Z1149,Z1149⟩,⟨Z1885,(R Z7127 u64 64),Z1885,Z1885⟩,(R u113 Z2720 113),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1209 8),Z5656,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1972,(R (R Z7282 u40 40) u64 64),Z1972,Z1972⟩,Z2776⟩,⟨⟨(R u8 Z310 8),Z4080,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1401,(R (R Z5834 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u43 Z2223 43),(R Z7563 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2924 113)⟩,⟨⟨Z616,(R (R Z4645 u63 63) u127 127),Z616,Z616⟩,⟨Z1554,(R Z6489 u64 64),Z1554,Z1554⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7790 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1025 84),(R (R Z5055 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1768,(R Z6902 u70 70),Z1768,Z1768⟩,(R u49 Z2590 49),Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1283 90),Z5693,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2021 u40 40),(R (R Z7352 u16 16) u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2810⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4367 u22 22) u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5866,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2244 43),(R Z7646 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4710,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1583,(R (R Z6671 u40 40) u64 64),Z1583,Z1583⟩,⟨(R u49 Z2491 49),(R (R Z7822 u40 40) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3188⟩,⟨⟨(R u84 Z1041 84),(R Z5461 u22 22),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z1828 107),(R (R Z6995 u40 40) u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2650 u20 20),Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1344 90),(R (R Z5742 u63 63) u127 127),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2081,(R Z7389 u16 16),Z2081,Z2081⟩,Z2853⟩,⟨⟨(R u90 Z501 90),Z4540,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1470,(R Z6050 u70 70),Z1470,Z1470⟩,⟨(R u107 Z2276 107),(R Z7681 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z883,(R Z4971 u87 87),Z883,Z883⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6778 u16 16) u64 64),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7851 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3307⟩,⟨⟨Z1125,(R (R (R Z5505 u22 22) u63 63) u127 127),Z1125,Z1125⟩,⟨Z1869,(R Z7056 u16 16),Z1869,Z1869⟩,(R u84 Z2674 84),Z3572⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3854,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1362,(R (R Z5787 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7473 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2879⟩,⟨⟨(R u107 Z558 107),(R (R Z4585 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1516 u77 77),Z6350,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u45 Z2330 45),(R Z7747 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3085⟩,⟨⟨(R Z959 u20 20),(R (R Z5020 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1675,(R Z6862 u64 64),Z1675,Z1675⟩,(R u113 Z2549 113),Z3324⟩,⟨⟨Z1153,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1153,Z1153⟩,⟨Z1889,Z7141,Z1889,Z1889⟩,Z2745,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27605 ok27605)
