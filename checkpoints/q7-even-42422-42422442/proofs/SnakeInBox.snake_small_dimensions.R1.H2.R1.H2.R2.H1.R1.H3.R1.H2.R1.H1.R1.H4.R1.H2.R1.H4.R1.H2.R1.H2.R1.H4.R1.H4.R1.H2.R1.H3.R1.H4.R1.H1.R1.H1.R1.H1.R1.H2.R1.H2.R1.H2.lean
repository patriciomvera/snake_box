import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s22834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837764099630121004) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 105565330604086) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 8560054952304818077732) (lf 59928551661581) (lf 59928551661581)) (lf 16846332147)) (node (node (lf 11476885643) (lf 1144024269602144328) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322978) (lf 1144019866924712000) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728663) (lf 846770192460939306) (lf 1728663) (lf 1728663)) (lf 9445881521099733975230)) (node (node (lf 101715094446217) (lf 92369580261406) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557187757) (lf 6936723444023752441864) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 8707709980683172020280) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 127005338443943) (lf 7822239234749645635624) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197728441) (lf 130849266073612) (lf 141300197728441) (lf 141300197728441)) (lf 13282196222757233557544) (lf 3342703))) (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884139) (lf 109964048269376) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092016033906830) (lf 9002839860469435924516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523817079)) (node (node (lf 13892706439) (lf 7822131139562495524888) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 116556286296140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 8781496949281563050026) (lf 8120901657) (lf 8120901657)) (lf 17249067201)) (node (node (lf 10671579275) (lf 105563719991326) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705591) (lf 9445561702846107680776) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925351) (lf 8560172059089269456956) (lf 1925351) (lf 1925351)) (lf 3195205)) (node (node (lf 57727649128487) (lf 109962706092076) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115943859833552900) (lf 1098982770468175884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726059) (lf 3539325))) (node (node (node (lf 2617368583) (lf 14228676692) (lf 2617368583) (lf 2617368583)) (node (lf 34637770743847) (lf 983116) (lf 34637770743847) (lf 34637770743847)) (node (lf 1843409) (lf 6789167522324991524902) (lf 1843409) (lf 1843409)) (lf 113643749955258445950943288)) (node (node (lf 7748434236364146507923) (lf 6862972505321892069400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107875993) (lf 1153002877057916948) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827037) (lf 1062950674377408560) (lf 1827037) (lf 1827037)) (lf 3178773)) (node (node (lf 999903581552459926) (lf 9371783745845017919518) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691307167) (lf 765702099425329164) (lf 106115691307167) (lf 106115691307167)) (node (lf 7315693605) (lf 9003074061943710777406) (lf 7315693605) (lf 7315693605)) (lf 3490133)) (node (node (lf 128104447402149) (lf 7600959372857044434988) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 828740400520232974) (lf 57729796874311) (lf 57729796874311)) (lf 1957999) (lf 900827138058944536))) (node (node (node (lf 110511187370119) (lf 954870335869190202) (lf 110511187370119) (lf 110511187370119)) (node (lf 855780147877691534) (lf 8265096208204882935862) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406036) (lf 9002839861568947552294) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8658002029)) (node (node (lf 10671562903) (lf 837753101628162072) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559979) (lf 1153024867290570812) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321741) (lf 1044949469739221040) (lf 6510321741) (lf 6510321741)) (lf 3227941)) (node (node (lf 1466531) (lf 1144001175227400222) (lf 1466531) (lf 1466531)) (node (lf 9371806279240076607646) (lf 1153012772662198284) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7449927751) (lf 3490145)) (node (node (lf 90068884478223274941366282) (lf 139649654702126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769480) (lf 1153002877057630228) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17248936173) (lf 1008893184392323102)))) (node (node (node (node (lf 1204357) (lf 13087653934) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 116560447045686) (lf 59926403964941) (lf 59926403964941)) (node (lf 43435743043599) (lf 828752495148138532) (lf 43435743043599) (lf 43435743043599)) (lf 2007157)) (node (node (lf 1207006482449645572) (lf 13087211596) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1499191) (lf 954868682172563520) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 1062942977795948586) (lf 1630359) (lf 1630359)) (lf 2105473)) (node (node (lf 828746454143238280) (lf 6420241643651337650206) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565801365676) (lf 6936741458422261956616) (lf 105565801365676) (lf 105565801365676)) (node (lf 1013431976714764496) (lf 8707718987882426777656) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391803)) (node (node (lf 6715398561535624495238) (lf 8265006128515753967656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441922748) (lf 846777889042399244) (lf 140750441922748) (lf 140750441922748)) (lf 15638241449) (lf 3408249))) (node (node (node (lf 2483200005) (lf 13087752250) (lf 2483200005) (lf 2483200005)) (node (lf 129753983303844) (lf 123158187999296) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750412361) (lf 8560136017098110894116) (lf 53331750412361) (lf 53331750412361)) (lf 17114783987)) (node (node (lf 96217938911371) (lf 7822176175558769311768) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558553) (lf 8265096221399022469198) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272265) (lf 9445588743135569625130) (lf 15101272265) (lf 15101272265)) (lf 3252619)) (node (node (lf 12617728148) (lf 116558836432926) (lf 12617728148) (lf 12617728148)) (node (lf 34638307647519) (lf 8781505937789120135176) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925315) (lf 9445669817824467091516) (lf 1925315) (lf 1925315)) (lf 3408201)) (node (node (lf 31339370061861) (lf 123156845821996) (lf 31339370061861) (lf 31339370061861)) (node (lf 954873085387358340) (lf 1099008059235991564) (lf 954873085387358340) (lf 954873085387358340)) (lf 16846250155) (lf 3441023))) (node (node (node (lf 10134610055) (lf 1597560) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810447) (lf 13825409102) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728707) (lf 828753594659766310) (lf 1728707) (lf 1728707)) (lf 113643749955257345633878072)) (node (node (lf 10268876947) (lf 109961363914776) (lf 10268876947) (lf 10268876947)) (node (lf 105565532897432) (lf 1004407181514620964) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810587) (lf 855787287454646320) (lf 1810587) (lf 1810587)) (lf 3490073)) (node (node (lf 6509813785) (lf 864777997927317534) (lf 6509813785) (lf 6509813785)) (node (lf 140200551866551) (lf 855774093314916364) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638241477) (lf 9445831951809099235396) (lf 15638241477) (lf 15638241477)) (lf 3424599)) (node (node (lf 101716168319113) (lf 1008900880974053420) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 7231952417295469838350) (lf 57729259970569) (lf 57729259970569)) (lf 13503584176538450182190) (lf 107212585238552))) (node (node (node (lf 11342651529) (lf 107215269232704) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664227982) (lf 8265006138411358617658) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 729159) (lf 7674692302657953431590) (lf 729159) (lf 729159)) (lf 14020102023849020457020)) (node (node (lf 12282159251) (lf 900803496411463704) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 747672307484426248) (lf 105015911211163) (lf 105015911211163)) (node (lf 761933) (lf 1099008059235991600) (lf 761933) (lf 761933)) (lf 3227943)) (node (node (lf 10773348923200854310916) (lf 8264925063722461151272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592305) (lf 855777391849848844) (lf 4362592305) (lf 4362592305)) (lf 15638257863) (lf 3195235)) (node (node (lf 102815948431499) (lf 864786794020339758) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 747687701318516772) (lf 15772278987) (lf 15772278987)) (lf 17248936145) (lf 1144003926154002462)))) (node (node (node (node (lf 1204359) (lf 107214061273134) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 105565599039546) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929432590) (lf 1044925280483147812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 134706416615636)) (node (node (lf 1171471) (lf 123158389522528) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 1144019866925072448) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288981) (lf 7010591503803715354666) (lf 6510288981) (lf 6510288981)) (lf 70927023808609)) (node (node (lf 972878684850651272) (lf 774706002426953758) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 69823350956091) (lf 846751500763267080) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 9003056044246666379320) (lf 876645) (lf 876645)) (lf 3178813)) (node (node (lf 8486322024707295297670) (lf 9371900844932887904296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 1098979471933243404) (lf 1614019) (lf 1614019)) (lf 7449976939) (lf 3539321))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (node (lf 26941189349415) (lf 113263120072776) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448521) (lf 9002866882067200196644) (lf 14027448521) (lf 14027448521)) (lf 16577781943)) (node (node (lf 14026924169) (lf 6862963498122637312024) (lf 14026924169) (lf 14026924169)) (node (lf 66524279136281) (lf 9371954912317672259668) (lf 66524279136281) (lf 66524279136281)) (node (lf 778333) (lf 9445795908718429044778) (lf 778333) (lf 778333)) (lf 3227913)) (node (node (lf 120958896783508) (lf 8264961087021922041886) (lf 120958896783508) (lf 120958896783508)) (node (lf 96111964126363120197550110) (lf 78068546912268) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1597603) (lf 9003074060844199149628) (lf 1597603) (lf 1597603)) (lf 3457357)) (node (node (lf 57728185999397) (lf 819749695282135084) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 738668407435853838) (lf 5302198343) (lf 5302198343)) (lf 7315742797) (lf 878288798956634136))) (node (node (node (lf 13356032135) (lf 900827140072210486) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 139652204838996) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 1062940778772693030) (lf 64327135043605) (lf 64327135043605)) (lf 1007675)) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 122607894986800) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 1062952873400696880) (lf 2056403) (lf 2056403)) (lf 3473695)) (node (node (lf 158336117375006) (lf 1008893184392658974) (lf 158336117375006) (lf 158336117375006)) (node (lf 105015642808479) (lf 1071946878649925644) (lf 105015642808479) (lf 105015642808479)) (node (lf 15906676901) (lf 9445804952201567518828) (lf 15906676901) (lf 15906676901)) (lf 3391835)) (node (node (lf 828755251310133384) (lf 100067235512366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107132035269) (lf 7674692289463813898254) (lf 128107132035269) (lf 128107132035269)) (lf 17114718415) (lf 10603487262))) (node (node (node (lf 7379454317793297612932) (lf 107215269593152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416605737) (lf 1008908579166224442) (lf 35737416605737) (lf 35737416605737)) (node (lf 974871) (lf 9002857875967457067046) (lf 974871) (lf 974871)) (lf 115457138711704186634747998)) (node (node (lf 6715326495144419672198) (lf 927825094175735832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150620029082) (lf 1044909887320064008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 1153055653616320560) (lf 794719) (lf 794719)) (lf 3457327)) (node (node (lf 1026915284316102818) (lf 109962437656616) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362543153) (lf 1098971775351734284) (lf 4362543153) (lf 4362543153)) (lf 15503777959) (lf 3228009)) (node (node (lf 8633913990596238000266) (lf 95665565302830) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921925) (lf 8560036937906308562980) (lf 44535388921925) (lf 44535388921925)) (lf 17248886993) (lf 13087604776)))) (node (node (node (node (lf 1597579) (lf 1008913530592428078) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 116560715481146) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125297862) (lf 1153011673150652452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 134706416615636)) (node (node (lf 11745222795) (lf 139651063988344) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 1008916275747618888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 7231970447087142141994) (lf 6510288969) (lf 6510288969)) (lf 8658034753)) (node (node (lf 1269907) (lf 95668115193886) (lf 1269907) (lf 1269907)) (node (lf 69823350956079) (lf 1152996279987863560) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925349) (lf 7231979464182001549372) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 22542605918217) (lf 783720901215895596) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 1062952873400696844) (lf 46734412161093) (lf 46734412161093)) (lf 8255266859) (lf 3391869))) (node (node (node (lf 882795696851320965) (lf 13826023502) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 26941189316623) (lf 139651399532616) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712335) (lf 9003074047650059616292) (lf 1712335) (lf 1712335)) (lf 70926621122617)) (node (node (lf 13959807112) (lf 7822194189957278826520) (lf 13959807112) (lf 13959807112)) (node (lf 66524279021593) (lf 122604673695752) (lf 66524279021593) (lf 66524279021593)) (node (lf 680011) (lf 846777889042399280) (lf 680011) (lf 680011)) (lf 3244301)) (node (node (lf 86441664369572064459407374) (lf 7600896314765679738910) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117051) (lf 81367081844748) (lf 140200686117051) (lf 140200686117051)) (node (lf 7852597349) (lf 9445831947411052724284) (lf 7852597349) (lf 7852597349)) (lf 3375445)) (node (node (lf 57727649128457) (lf 7600896322462261133356) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 6936723447322287325198) (lf 1646665) (lf 1646665)) (lf 13429720636300764741676) (lf 10939990040))) (node (node (node (lf 9740205152083657170948) (lf 1144021519950659638) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403384971407) (lf 8264979114614571089974) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974708232082422267924) (lf 6936804525309719674918) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114816699)) (node (node (lf 2080579607) (lf 8264961083723387158552) (lf 2080579607) (lf 2080579607)) (node (lf 67624059232307) (lf 936849883133509688) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056347) (lf 1098982770468175920) (lf 2056347) (lf 2056347)) (lf 3277089)) (node (node (lf 352291) (lf 8265096195010743402526) (lf 352291) (lf 352291)) (node (lf 7084410014100092207262) (lf 828753594659684364) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9003074085041038983332) (lf 3375457)) (node (node (lf 1044936279962452104) (lf 113261375242286) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769540) (lf 9445480644649884631060) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203773452463) (lf 878307491057238046))) (node (node (node (lf 2885804043) (lf 927851487487967304) (lf 2885804043) (lf 2885804043)) (node (lf 1369129474381430824) (lf 900825486644019264) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1777863) (lf 9003074048749571244070) (lf 1777863) (lf 1777863)) (lf 115457101795695841518534718)) (node (node (lf 3825410069) (lf 1008889887468552216) (lf 3825410069) (lf 3825410069)) (node (lf 4362575931) (lf 8560027915313891016712) (lf 4362575931) (lf 4362575931)) (node (lf 1843423) (lf 9445831941913494585394) (lf 1843423) (lf 1843423)) (lf 3260721)) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 104457765781516) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 66527500509225) (lf 3309933)) (node (node (lf 33538393350187) (lf 1008901982096457774) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928551710733) (lf 6789167521225479897124) (lf 59928551710733) (lf 59928551710733)) (lf 140753462165712) (lf 1144021519011135528))))) (node (node (node (node (node (lf 90119) (lf 94568939716652) (lf 90119) (lf 90119)) (node (lf 59926403964965) (lf 109963377180726) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 8707628904894762926116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577880243)) (node (node (lf 13624500363) (lf 113262784528460) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 8265069192104676802624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023647) (lf 855777391849898026) (lf 2023647) (lf 2023647)) (lf 9445881521099197104318)) (node (node (lf 119307280490633) (lf 6862945487022662680606) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559227) (lf 8560036922513145774088) (lf 12953559227) (lf 12953559227)) (node (lf 8657838161) (lf 8781496956978144444472) (lf 8657838161) (lf 8657838161)) (lf 3522871)) (node (node (lf 100616656707719) (lf 8264961092519480180776) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624304824) (lf 134148203610124) (lf 106115624304824) (lf 106115624304824)) (lf 15638257865) (lf 3482023))) (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 12885524544) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 9445561718239270469668) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 11745353871) (lf 8264852997332330070040) (lf 11745353871) (lf 11745353871)) (node (lf 9076653868811560468630) (lf 123153356161100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 9002857878166480322602) (lf 15101272277) (lf 15101272277)) (lf 141304358772929)) (node (node (lf 12550660251) (lf 109961766567966) (lf 12550660251) (lf 12550660251)) (node (lf 34638576082975) (lf 8560136001704948105224) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990887) (lf 8781532987974186729532) (lf 1990887) (lf 1990887)) (lf 3227973)) (node (node (lf 31338833174537) (lf 11543347244) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 1153025966801928204) (lf 125908377215173) (lf 125908377215173)) (lf 16846282987) (lf 3359103))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 17046683724) (lf 25841409253391) (lf 25841409253391)) (node (lf 696403) (lf 6936741474914936373286) (lf 696403) (lf 696403)) (lf 113643749955258445950812216)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 106115288604825) (lf 1004393987374891044) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810643) (lf 1071957873766367280) (lf 1810643) (lf 1810643)) (lf 3375385)) (node (node (lf 999903581552459918) (lf 7379562407478526738462) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200686117039) (lf 90163174998028) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778560549) (lf 9003083069142965534782) (lf 6778560549) (lf 6778560549)) (lf 3539285)) (node (node (lf 101716168335497) (lf 8265042159511796252716) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 846754799298150414) (lf 57729259986953) (lf 57729259986953)) (lf 69826438324303) (lf 107212584878104))) (node (node (node (lf 10268778629) (lf 1008913531397734458) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176664260774) (lf 1008906380142968886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9002984002601856041108) (lf 9445561719338782097446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020102023849557459036)) (node (node (lf 10268893319) (lf 864774696439644184) (lf 10268893319) (lf 10268893319)) (node (lf 138001528627387) (lf 1153044112770859068) (lf 138001528627387) (lf 138001528627387)) (node (lf 794717) (lf 1062963868517138480) (lf 794717) (lf 794717)) (lf 3309861)) (node (node (lf 10773096719422698307588) (lf 94569274638376) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1581121) (lf 93461709930508) (lf 1581121) (lf 1581121)) (lf 7449927719) (lf 3514795)) (node (node (lf 102816082665643) (lf 6863008546213539004462) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262142083443753096) (lf 8707718968091217477652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040960209) (lf 1008893184392585246)))) (node (node (node (node (lf 1335429) (lf 878304193596047406) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 123157516910646) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 846766893926055972) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121131123)) (node (node (lf 9887797121270128132100) (lf 139651063988300) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772796967) (lf 9371900858127027437632) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023575) (lf 1098971775351783466) (lf 2023575) (lf 2023575)) (lf 8658083961)) (node (node (lf 972861642219094152) (lf 94568603549726) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 7010528434717234380808) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 9002866893062316474424) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440955)) (node (node (lf 8486322024707362447522) (lf 864783495485456424) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140750441922744) (lf 1044936275599491084) (lf 140750441922744) (lf 140750441922744)) (lf 15638012073) (lf 3424633))) (node (node (node (lf 4630814725) (lf 12886237248) (lf 4630814725) (lf 4630814725)) (node (lf 129754989961386) (lf 12885884992) (lf 129754989961386) (lf 129754989961386)) (node (lf 53331750395977) (lf 8707709969688055742500) (lf 53331750395977) (lf 53331750395977)) (lf 16577880247)) (node (node (lf 96217938911367) (lf 8264898033328603856920) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524816023607) (lf 1008919574282502222) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272217) (lf 8707746001783609655338) (lf 15101272217) (lf 15101272217)) (lf 3350935)) (node (node (lf 14765211796) (lf 123155906297886) (lf 14765211796) (lf 14765211796)) (node (lf 69823216672815) (lf 9002866866674037407752) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925283) (lf 8781695117560772362300) (lf 1925283) (lf 1925283)) (lf 3424585)) (node (node (lf 26940786647049) (lf 11543707692) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026930679425286276) (lf 1153051255569743884) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15772246187) (lf 3473791))) (node (node (node (lf 11208351879) (lf 17046986878) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 139651802185806) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990867) (lf 846767993437683750) (lf 1990867) (lf 1990867)) (lf 2056315)) (node (node (lf 14295408787) (lf 10201169944) (lf 14295408787) (lf 14295408787)) (node (lf 101717040758936) (lf 1044957720103157796) (lf 101717040758936) (lf 101717040758936)) (node (lf 1827019) (lf 882808885621522480) (lf 1827019) (lf 1827019)) (lf 3522841)) (node (node (lf 6510092319) (lf 9371810767442782191646) (lf 6510092319) (lf 6510092319)) (node (lf 105015911243935) (lf 936838887815544844) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241445) (lf 9445831958406169002064) (lf 15638241445) (lf 15638241445)) (lf 3473751)) (node (node (lf 128105521160357) (lf 94566053675052) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 8560117990604973473806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13503516619794991923246) (lf 1144003925751349272))) (node (node (node (lf 13490135177) (lf 954870336271843392) (lf 13490135177) (lf 13490135177)) (node (lf 26941189365801) (lf 9371810782835944980538) (lf 26941189365801) (lf 26941189365801)) (node (lf 974937) (lf 8560136018197622521894) (lf 974937) (lf 974937)) (lf 14020074998952721350716)) (node (node (lf 10671546503) (lf 9371846792941266337816) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610987) (lf 74770012012552) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305045) (lf 1153051255569743920) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 125905692598437) (lf 9371729708147047514152) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575929) (lf 882798990016725004) (lf 4362575929) (lf 4362575929)) (lf 15638257831) (lf 3309923)) (node (node (lf 6862972516324592599178) (lf 8265042160611307880494) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197963) (lf 6789149506826970382372) (lf 13893197963) (lf 13893197963)) (lf 17248919785) (lf 1144021518340046878)))) (node (node (node (node (lf 1597575) (lf 927848737299611694) (lf 1597575) (lf 1597575)) (node (lf 59927477755949) (lf 109963645616186) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644899552838074382) (lf 1062939679261065252) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16443654372)) (node (node (lf 43433863667727) (lf 1144037461594194016) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091751) (lf 1008916274136842312) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 8560118005998136262698) (lf 5973385289) (lf 5973385289)) (lf 70927023808577)) (node (node (lf 1269787) (lf 7600833264370896437278) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 855758700152225800) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 9445795916415010439224) (lf 876647) (lf 876647)) (lf 3244349)) (node (node (lf 1384489) (lf 1008898683561574440) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 882808885621522444) (lf 1630403) (lf 1630403)) (lf 7315742795) (lf 3187075))) (node (node (node (lf 11074183301) (lf 1335372) (lf 11074183301) (lf 11074183301)) (node (lf 34637904994347) (lf 116561655005256) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027448521) (lf 9445588739837034741796) (lf 14027448521) (lf 14027448521)) (lf 1144050111280365750)) (node (node (lf 1163400) (lf 7379472332187444281368) (lf 1163400) (lf 1163400)) (node (lf 35737953443865) (lf 1144030862041350228) (lf 35737953443865) (lf 35737953443865)) (node (lf 761939) (lf 9003083058147849257002) (lf 761939) (lf 761939)) (lf 3293449)) (node (node (lf 14765490324) (lf 9371765731446508404766) (lf 14765490324) (lf 14765490324)) (node (lf 106115691405495) (lf 828740400519954444) (lf 106115691405495) (lf 106115691405495)) (node (lf 8929278100447367282850) (lf 9445795918614033694780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055)) (node (node (lf 57727112224777) (lf 819749698234925100) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893181639) (lf 6936714440123032567822) (lf 13893181639) (lf 13893181639)) (lf 7315693645) (lf 878294296514854936))) (node (node (node (lf 1122313) (lf 107214598144054) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 15033368672) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632900) (lf 1153012772662280230) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523833403)) (node (node (lf 14295408773) (lf 10201530392) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399003) (lf 116011093688368) (lf 34638710399003) (lf 34638710399003)) (node (lf 1728667) (lf 1071960072789655600) (lf 1728667) (lf 1728667)) (lf 3490079)) (node (node (lf 158336117375000) (lf 86869472280606) (lf 158336117375000) (lf 158336117375000)) (node (lf 140200551833775) (lf 1098968476816801804) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443547845) (lf 9445831974898843418734) (lf 16443547845) (lf 16443547845)) (lf 3440987)) (node (node (lf 1044936279962468516) (lf 105564793733166) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455598217) (lf 8560136005003482988558) (lf 114912455598217) (lf 114912455598217)) (lf 17114718383) (lf 10940039198))) (node (node (node (lf 1138699) (lf 1144019869408149568) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681343016) (lf 9371954898024021098554) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511432038938879508502) (lf 9445579733737291612198) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 115457138711704186634616894)) (node (node (lf 1253401) (lf 8265096191712208519192) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 6125057697579801018376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 7674674294856513683506) (lf 778319) (lf 778319)) (lf 3178801)) (node (node (lf 8412490009117514285188) (lf 11274911784) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862534705) (lf 1153014971685486604) (lf 70922862534705) (lf 70922862534705)) (lf 9076870068535266164902) (lf 3309929)) (node (node (lf 8633913991695749628042) (lf 927837188803641390) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928820162635) (lf 8707610890496253411364) (lf 59928820162635) (lf 59928820162635)) (lf 140753462198504) (lf 900827139132686376)))) (node (node (node (node (lf 1597587) (lf 107214061633582) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 123157785346106) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 7010591500505180471332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443539668)) (node (node (lf 13892706443) (lf 6346391613663047041048) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 9371954905720602493000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 7674692304856976687146) (lf 8120967257) (lf 8120967257)) (lf 8657838145)) (node (node (lf 1269899) (lf 8264925058224903012382) (lf 1269899) (lf 1269899)) (node (lf 69823350956063) (lf 6936804508817045258248) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 9002866895261339729980) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 57727112241189) (lf 100067101294636) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336097181701) (lf 1071960072789655564) (lf 42336097181701) (lf 42336097181701)) (lf 16040960235) (lf 3416479))) (node (node (node (lf 1105927) (lf 14227767331) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 13825065036) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101206729) (lf 9445795905419894161444) (lf 15101206729) (lf 15101206729)) (lf 66528306077753)) (node (node (lf 1704072) (lf 774702706844860440) (lf 1704072) (lf 1704072)) (node (lf 11511056563710617518104) (lf 1044957718224109576) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1007699) (lf 855785088431358000) (lf 1007699) (lf 1007699)) (lf 3293453)) (node (node (lf 105014032031887) (lf 7822257243650597011486) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372719) (lf 855765297221763084) (lf 106115691372719) (lf 106115691372719)) (node (lf 7047258181) (lf 8707746012778725933118) (lf 7047258181) (lf 7047258181)) (lf 3391829)) (node (node (lf 57728185999369) (lf 8264979109117012951084) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 9445480641351349747726) (lf 44535120453701) (lf 44535120453701)) (lf 15906726061) (lf 13087473688))) (node (node (node (lf 10268778631) (lf 878307492936286266) (lf 10268778631) (lf 10268778631)) (node (lf 105015105872015) (lf 8265006136212335362102) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470204565) (lf 7010591501604692099110) (lf 134704470204565) (lf 134704470204565)) (lf 16846315707)) (node (node (lf 3691192343) (lf 9371765728147973521432) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 1004407183125233724) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956932425629850) (lf 1153025966801928240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293473)) (node (node (lf 1351843) (lf 954849990474891294) (lf 1351843) (lf 1351843)) (node (lf 9371810785588751548590) (lf 846767993437601804) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1892455) (lf 3408225)) (node (node (lf 1400875) (lf 116559910174766) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 765693303735009300) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140203773255855) (lf 900827138461597726))) (node (node (node (lf 10403045515) (lf 954873085252239432) (lf 10403045515) (lf 10403045515)) (node (lf 1369129474381414440) (lf 9371846814931498893376) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023641) (lf 9445795906519405789222) (lf 2023641) (lf 2023641)) (lf 141304358985919)) (node (node (lf 3825410057) (lf 9371954879332323426328) (lf 3825410057) (lf 3825410057)) (node (lf 4094124077) (lf 9445471630853560107016) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 7010609525898806263864) (lf 1827023) (lf 1827023)) (lf 3309873)) (node (node (lf 30239724216359) (lf 11275272232) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691421881) (lf 107756703318028) (lf 106115691421881) (lf 106115691421881)) (lf 13282196222757368004648) (lf 3342701)) (node (node (lf 26941055131661) (lf 9371954891426951331886) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 6936741473815424745508) (lf 59928820162629) (lf 59928820162629)) (lf 140753327947984) (lf 783720904101576748))))) (node (node (node (node (node (lf 1106053) (lf 1144008874291871788) (lf 1106053) (lf 1106053)) (node (lf 33538124898317) (lf 12214435894) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028331806791) (lf 9002776810074652622884) (lf 61028331806791) (lf 61028331806791)) (lf 16846315699)) (node (node (lf 909820593553129611) (lf 116561319460940) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1089973376418857106) (lf 927847084408291392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1826967) (lf 882798990016774186) (lf 1826967) (lf 1826967)) (lf 9445881518900173848766)) (node (node (lf 119309428007061) (lf 8264898036627138740254) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107373) (lf 9445480638052814864392) (lf 12685107373) (lf 12685107373)) (node (lf 106390194929471084095537232) (lf 9002857885863061717048) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3211577)) (node (node (lf 127005875314855) (lf 9371765736944066543656) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151800) (lf 140746078683148) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638257833) (lf 3252619))) (node (node (node (lf 2483134469) (lf 13087719478) (lf 2483134469) (lf 2483134469)) (node (lf 103365704237220) (lf 113262583201856) (lf 103365704237220) (lf 103365704237220)) (node (lf 44535523156041) (lf 7231970443788607258660) (lf 44535523156041) (lf 44535523156041)) (lf 8121147447)) (node (node (lf 13892837519) (lf 92369177608216) (lf 13892837519) (lf 13892837519)) (node (lf 1515577) (lf 1144037459110920268) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 9445579735936314867754) (lf 14564368585) (lf 14564368585)) (lf 17248821441)) (node (node (lf 12684845205) (lf 10603823134) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705583) (lf 8781496930589865377800) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892547) (lf 9445615774628938547260) (lf 1892547) (lf 1892547)) (lf 3342661)) (node (node (lf 57728185999399) (lf 113261241024556) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 1099005860212703244) (lf 117111478853765) (lf 117111478853765)) (lf 16040943819) (lf 3383707))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 116562057658446) (lf 61026049810471) (lf 61026049810471)) (node (lf 679955) (lf 7010528451209908797478) (lf 679955) (lf 679955)) (lf 113643491687329514818043960)) (node (node (lf 46730922074117) (lf 102264782405656) (lf 46730922074117) (lf 46730922074117)) (node (lf 864792845495894168) (lf 122606552743972) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810635) (lf 1098979471933243440) (lf 1810635) (lf 1810635)) (lf 3408153)) (node (node (lf 999903581552427150) (lf 864777994974527518) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117023) (lf 828752495148040204) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906709733) (lf 9445831948510564352062) (lf 15906709733) (lf 15906709733)) (lf 3359063)) (node (node (lf 128105521160359) (lf 900814491527741484) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 1062927584633159694) (lf 57729796874309) (lf 57729796874309)) (lf 69826438291535) (lf 954870333587488792))) (node (node (node (lf 11342520453) (lf 1144021520219095098) (lf 11342520453) (lf 11342520453)) (node (lf 1071952929991475342) (lf 9371954895824997842998) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002017000365523092) (lf 7010609516003201613862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020102023849557459004)) (node (node (lf 12282175639) (lf 8265006119719660945432) (lf 12282175639) (lf 12282175639)) (node (lf 103916399583387) (lf 1153029265336983620) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820749) (lf 1099005860212703280) (lf 6241820749) (lf 6241820749)) (lf 3326245)) (node (node (lf 88255274378863047984037892) (lf 6715398561528040243240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592317) (lf 828755793682972684) (lf 4362592317) (lf 4362592317)) (lf 16040927463) (lf 3539297)) (node (node (lf 96218878664843) (lf 8264979110216524578862) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663051) (lf 9002866873271107174420) (lf 1663051) (lf 1663051)) (lf 17248936169) (lf 1008913529518686238)))) (node (node (node (node (lf 1597573) (lf 878307492130979886) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 12214796342) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 855774093315014692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8121131109)) (node (node (lf 9887797121270128132100) (lf 1008922877850550356) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638307680295) (lf 1008911877701107776) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 1153014971685535786) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8658083937)) (node (node (lf 972878684850667668) (lf 6862963501421172195358) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738356244535) (lf 8781415865796572561416) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564942032) (lf 9445588750832151019576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506491)) (node (node (lf 8486285992611741450374) (lf 1008898681950797864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441906360) (lf 1062950674377408524) (lf 140750441906360) (lf 140750441906360)) (lf 1049465172316979368) (lf 3449251))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (node (lf 129754989961380) (lf 139650862661696) (lf 129754989961380) (lf 129754989961380)) (node (lf 1513254010252525640) (lf 9002857874867945439268) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 17114783975)) (node (node (lf 113811198828687) (lf 6420241640352802766872) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772715033) (lf 1144027563506466894) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564270233) (lf 8707800044979138199594) (lf 14564270233) (lf 14564270233)) (lf 3547567)) (node (node (lf 120958896783508) (lf 10604183582) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216672799) (lf 9445588724443871952904) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990851) (lf 9003056046445689634876) (lf 1990851) (lf 1990851)) (lf 3375437)) (node (node (lf 57727649128485) (lf 139649520484396) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276495052932) (lf 1153052355081388044) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9224444023324234301610) (lf 3506559))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 123159530176596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728659) (lf 936839987327270950) (lf 1728659) (lf 1728659)) (lf 1040507)) (node (node (lf 10268876933) (lf 113259898847256) (lf 10268876933) (lf 10268876933)) (node (lf 864792845495894168) (lf 122606686961702) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826971) (lf 936852081955274800) (lf 1826971) (lf 1826971)) (lf 3359007)) (node (node (lf 6510092313) (lf 900806794946347038) (lf 6510092313) (lf 6510092313)) (node (lf 140200551866543) (lf 1044925280483049484) (lf 140200551866543) (lf 140200551866543)) (node (lf 16443613413) (lf 9003074085033454960744) (lf 16443613413) (lf 16443613413)) (lf 3490135)) (node (node (lf 128104447385737) (lf 8265069181109560524844) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 8707691943194918322190) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 17114718443) (lf 1144021517937393688))) (node (node (node (lf 13490266249) (lf 1008911880586788928) (lf 13490266249) (lf 13490266249)) (node (lf 35737416622125) (lf 1008908577555447866) (lf 35737416622125) (lf 35737416622125)) (node (lf 680007) (lf 8707709970787567370278) (lf 680007) (lf 680007)) (lf 14020102020550485573692)) (node (node (lf 12282224791) (lf 1008889885857775640) (lf 12282224791) (lf 12282224791)) (node (lf 7010609527555859234970) (lf 846751500762972168) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843421) (lf 1099009158747635760) (lf 1843421) (lf 1843421)) (lf 3162411)) (node (node (lf 125905424130181) (lf 100066832859176) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575921) (lf 936842186350477324) (lf 4362575921) (lf 4362575921)) (lf 16040911015) (lf 3178857)) (node (node (lf 8633913991695816810658) (lf 900815591039369262) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15772246155) (lf 6936723459416915230756) (lf 15772246155) (lf 15772246155)) (lf 15906709713) (lf 878297596123529256)))) (node (node (node (node (lf 1204363) (lf 954870335063883822) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 12482871354) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967695) (lf 1071946878650023972) (lf 131405666967695) (lf 131405666967695)) (lf 16443654356)) (node (node (lf 9961448981879698046982) (lf 1144037463741677664) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802505339063) (lf 109959216463944) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 8707691958588081111082) (lf 8120901717) (lf 8120901717)) (lf 70927023611969)) (node (node (lf 3959676955) (lf 774706005379743774) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956087) (lf 1044909887320358920) (lf 69823350956087) (lf 69823350956087)) (node (lf 106994141370981130044981282) (lf 9445804923614265196600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211583)) (node (node (lf 26940786663461) (lf 95669054717996) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 936852081955274764) (lf 1663171) (lf 1663171)) (lf 7315742763) (lf 3219847))) (node (node (node (lf 13221666949) (lf 1597516) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 123158724870216) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101206735) (lf 8560226089090658467876) (lf 15101206735) (lf 15101206735)) (lf 66528440393785)) (node (node (lf 13959807112) (lf 774702703892070424) (lf 13959807112) (lf 13959807112)) (node (lf 66524816023593) (lf 1144037459111116896) (lf 66524816023593) (lf 66524816023593)) (node (lf 761931) (lf 9445804915917683802154) (lf 761931) (lf 761931)) (lf 3178765)) (node (node (lf 1302559) (lf 7379535385880762466334) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 846754799297871884) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 9003083068043453907004) (lf 1876069) (lf 1876069)) (lf 3457359)) (node (node (lf 31339370061833) (lf 7379535393577343860780) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512007) (lf 8707601871202370748430) (lf 13490512007) (lf 13490512007)) (lf 7315693613) (lf 774708756306296856))) (node (node (node (lf 9740205152082650513412) (lf 954870335600754742) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015105904783) (lf 139653010145376) (lf 105015105904783) (lf 105015105904783)) (node (lf 102762089264516544363790356) (lf 7010564480006927826982) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816755)) (node (node (lf 954846693886673028) (lf 139648178307096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064487979) (lf 122608297689136) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 1098981670956531760) (lf 2056395) (lf 2056395)) (lf 3522847)) (node (node (lf 303139) (lf 927828392710619166) (lf 303139) (lf 303139)) (node (lf 140200551833759) (lf 1153011673150554124) (lf 140200551833759) (lf 140200551833759)) (lf 16443547813) (lf 3490139)) (node (node (lf 1044928033423917192) (lf 109962840309806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 8781496933888400261134) (lf 128106595131529) (lf 128106595131529)) (lf 16040714415) (lf 10603749406))) (node (node (node (lf 1006739467) (lf 1144021520621748288) (lf 1006739467) (lf 1006739467)) (node (lf 1369121227842879528) (lf 1144016568390189114) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1777875) (lf 9445588740936546369574) (lf 1777875) (lf 1777875)) (lf 115457138711704186097745982)) (node (node (lf 1677910037) (lf 954846691940007960) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 738665108900970504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1040479) (lf 9445579740334361378866) (lf 1040479) (lf 1040479)) (lf 3211569)) (node (node (lf 1026913085091496068) (lf 113260972589096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8657575993) (lf 101158828245004) (lf 8657575993) (lf 8657575993)) (lf 1908841) (lf 3342697)) (node (node (lf 1417261) (lf 8265096203806836424750) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 9445480653445977653284) (lf 59928551710789) (lf 59928551710789)) (lf 130857723298000) (lf 1008913530189774888)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144021519413788718) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 12483231802) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297806) (lf 8560118002699601379364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023543)) (node (node (lf 10671480967) (lf 86871619387416) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925142) (lf 1144024264971583560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 8560136020396645777450) (lf 6510288921) (lf 6510288921)) (lf 70926620958785)) (node (node (lf 1532059) (lf 100066161770526) (lf 1532059) (lf 1532059)) (node (lf 34638576148527) (lf 8560117987306438590472) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876163) (lf 9445588753031174275132) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 31339370061863) (lf 102266124582956) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681079912863791333380) (lf 1098981670956531724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846266603) (lf 3441021))) (node (node (node (lf 1006706695) (lf 14228414548) (lf 1006706695) (lf 1006706695)) (node (lf 61027123601455) (lf 14227767372) (lf 61027123601455) (lf 61027123601455)) (node (lf 15101206729) (lf 9445804912619148918820) (lf 15101206729) (lf 15101206729)) (lf 70926621024313)) (node (node (lf 10134659219) (lf 9371720692151699734552) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 1152996279988150280) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007691) (lf 882806686598234160) (lf 1007691) (lf 1007691)) (lf 3326221)) (node (node (lf 105014031999119) (lf 8264979101420431556638) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691372703) (lf 1071938082556772364) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258149) (lf 9002893917958615629886) (lf 7047258149) (lf 7047258149)) (lf 3424597)) (node (node (lf 101716168335525) (lf 9371783753541599313964) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 6789167509130851991566) (lf 57729259987013) (lf 57729259987013)) (lf 15906676909) (lf 878301993096364056))) (node (node (node (lf 11342520455) (lf 900827140340645946) (lf 11342520455) (lf 11342520455)) (node (lf 131404458746023) (lf 9371810780636921724982) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002018649834406084) (lf 7674674288259443916838) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846250171)) (node (node (lf 3691241495) (lf 7600896311467144855576) (lf 3691241495) (lf 3691241495)) (node (lf 34638576050203) (lf 1153024867290472508) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810525) (lf 1062957271447273520) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 1368227) (lf 1008893186003435550) (lf 1368227) (lf 1368227)) (node (lf 9371810785588751483038) (lf 1044926379994693644) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7449944167) (lf 3440993)) (node (node (lf 32438747504683) (lf 123156980039726) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560226109437932765320) (lf 7010528441314304147476) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9372022478413690945710) (lf 107212987531294))) (node (node (node (lf 11476787339) (lf 1008916280780783688) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 1008911876090331200) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777815) (lf 9445831935316424818726) (lf 1777815) (lf 1777815)) (lf 140204578824383)) (node (node (lf 84628054252196339615170568) (lf 1143997876692516888) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575917) (lf 747672308155727880) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 7231970454783723536440) (lf 2089183) (lf 2089183)) (lf 3359031)) (node (node (lf 56628540153895) (lf 139649252048936) (lf 56628540153895) (lf 56628540153895)) (node (lf 141300197744829) (lf 127550328537100) (lf 141300197744829) (lf 141300197744829)) (lf 13282128667113555558440) (lf 3162479)) (node (node (lf 59926672416811) (lf 1144009971320422446) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388872717) (lf 7010528450110397169700) (lf 44535388872717) (lf 44535388872717)) (lf 7852679219) (lf 11544059948))))) (node (node (node (node (node (lf 1138821) (lf 11678277678) (lf 1138821) (lf 1138821)) (node (lf 59927477723179) (lf 113261912113206) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523106831) (lf 9445498667844487168036) (lf 44535523106831) (lf 44535523106831)) (lf 9224480056519836713138)) (node (node (lf 1206988890263601156) (lf 123158389325900) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8929061901273685835922) (lf 8265096213702441074752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023623) (lf 1044928579018031146) (lf 2023623) (lf 2023623)) (lf 9408965512754617893054)) (node (node (lf 119309428007049) (lf 9371702681051725103134) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559213) (lf 765686706665242632) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005191888) (lf 9445579743632896262200) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359035)) (node (node (lf 100617059360903) (lf 9371783751342576058408) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 1071954575231434764) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638241481) (lf 3375481))) (node (node (node (lf 4630618117) (lf 12483584058) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674276) (lf 116561118134336) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412365) (lf 7674692301558441803812) (lf 53331750412365) (lf 53331750412365)) (lf 8523800631)) (node (node (lf 13892968591) (lf 6862945483724127797272) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558569) (lf 139646433427532) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368537) (lf 9002866885365735079978) (lf 14564368537) (lf 14564368537)) (lf 141304291655872)) (node (node (lf 14832607381) (lf 113260301500446) (lf 14832607381) (lf 14832607381)) (node (lf 69823216705567) (lf 9445579717244617195528) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990891) (lf 8707800054874742849596) (lf 1990891) (lf 1990891)) (lf 3375433)) (node (node (lf 57727112241161) (lf 116559775957036) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276696404162) (lf 1071986461069115404) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040943787) (lf 3408255))) (node (node (node (lf 13355786375) (lf 1335416) (lf 13355786375) (lf 13355786375)) (node (lf 61027123585067) (lf 123159127523406) (lf 61027123585067) (lf 61027123585067)) (node (lf 1745107) (lf 9445498668943998795814) (lf 1745107) (lf 1745107)) (lf 113643749955258445145505848)) (node (node (lf 1243039678052057092) (lf 105563317338136) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105565532897448) (lf 1004403882979688484) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056413) (lf 1153022668266995760) (lf 2056413) (lf 2056413)) (lf 3424537)) (node (node (lf 4362330137) (lf 7822284265248361283614) (lf 4362330137) (lf 4362330137)) (node (lf 105015911309471) (lf 846766893925957644) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443580645) (lf 8707800059272789360708) (lf 16443580645) (lf 16443580645)) (lf 3408215)) (node (node (lf 128104447402121) (lf 927836086473424940) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 1152999578522746894) (lf 44535120437257) (lf 44535120437257)) (lf 69826438094895) (lf 1008913529116033048))) (node (node (node (lf 13490004101) (lf 900827140743299136) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664260750) (lf 1144014369366933558) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778329) (lf 7231970444888118886438) (lf 778329) (lf 778329)) (lf 14020102023849557327932)) (node (node (lf 10671546515) (lf 7822320290746845429784) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 1153055653616320595) (lf 105015911276715) (lf 105015911276715)) (node (lf 761941) (lf 1071986461069115440) (lf 761941) (lf 761941)) (lf 3162407)) (node (node (lf 10773348921001831055364) (lf 6862972514117985091624) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592313) (lf 846770192460890124) (lf 4362592313) (lf 4362592313)) (lf 16577798375) (lf 3162467)) (node (node (lf 129204361732267) (lf 8265006131814288850990) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302231115) (lf 9445831925420820168724) (lf 5302231115) (lf 5302231115)) (lf 16040927441) (lf 107212987891742)))) (node (node (node (node (lf 1138823) (lf 900827139535339566) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 139650191573046) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 936838887815643172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121131093)) (node (node (lf 1207006484530044932) (lf 1144030866671910996) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 93696104730989123407757334) (lf 9371954901322555981888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 6936804527508742930474) (lf 1777753) (lf 1777753)) (lf 8658083905)) (node (node (lf 972878684850667656) (lf 7379472335485979164702) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244527) (lf 828737101985349640) (lf 35738356244527) (lf 35738356244527)) (node (lf 843877) (lf 9002947957855609290808) (lf 843877) (lf 843877)) (lf 3522875)) (node (node (lf 8486322021408760414342) (lf 954855488033030184) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 1071957873766367244) (lf 565315) (lf 565315)) (lf 1925227) (lf 3506553))) (node (node (node (lf 11074084997) (lf 13423108168) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 13422395464) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 9445579732637779984420) (lf 123709085573321) (lf 123709085573321)) (lf 17114783927)) (node (node (lf 7600842271574514024582) (lf 94568200896536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 66524279136297) (lf 1008922872817385556) (lf 66524279136297) (lf 66524279136297)) (node (lf 1008925627771322520) (lf 9003074050948594499626) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3178761)) (node (node (lf 14765490330) (lf 139648580960286) (lf 14765490330) (lf 14765490330)) (node (lf 69823216607263) (lf 9445831918823750402056) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990819) (lf 9445777904215524180028) (lf 1990819) (lf 1990819)) (lf 3391821)) (node (node (lf 31338833158153) (lf 6863008545114027376684) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1153055653616320524) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 3539327))) (node (node (node (lf 11208417415) (lf 878304194132918326) (lf 11208417415) (lf 11208417415)) (node (lf 105015105904807) (lf 14228062292) (lf 105015105904807) (lf 105015105904807)) (node (lf 1744981) (lf 1044926379994775590) (lf 1744981) (lf 1744981)) (lf 1007723)) (node (node (lf 14295441557) (lf 116558433779736) (lf 14295441557) (lf 14295441557)) (node (lf 105565532782744) (lf 1004403883113906214) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728715) (lf 1044938474622779440) (lf 1728715) (lf 1728715)) (lf 3408159)) (node (node (lf 158336117096472) (lf 9371846796239801221150) (lf 158336117096472) (lf 158336117096472)) (node (lf 140200551866527) (lf 1062939679260966924) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676933) (lf 9445831971600308535400) (lf 15906676933) (lf 15906676933)) (lf 3359067)) (node (node (lf 128105521160329) (lf 927836089292013612) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614601) (lf 7231970431693979353102) (lf 114912455614601) (lf 114912455614601)) (lf 17114718439) (lf 878297595452440606))) (node (node (node (lf 110512261243017) (lf 1008913531800387648) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 8265096210403906191418) (lf 35737416622121) (lf 35737416622121)) (node (lf 974919) (lf 8781496947082539794470) (lf 974919) (lf 974919)) (lf 2089087)) (node (node (lf 12282159239) (lf 83570937397272) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 855758700151930888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810645) (lf 1153052355081388080) (lf 1810645) (lf 1810645)) (lf 3195179)) (node (node (lf 774711505958748292) (lf 102265856147496) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8657575997) (lf 1062942977795899404) (lf 8657575997) (lf 8657575997)) (lf 16577781927) (lf 3211625)) (node (node (lf 8633859947400709554314) (lf 1008901980485681198) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053955576127045770) (lf 7674593222366639472676) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17248919761) (lf 11275624488)))) (node (node (node (node (lf 1335435) (lf 1008901984982138926) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 113262180548666) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717199) (lf 1098968476816900132) (lf 131405532717199) (lf 131405532717199)) (lf 134706416615636)) (node (node (lf 10671480971) (lf 139648916504696) (lf 10671480971) (lf 10671480971)) (node (lf 101717107859607) (lf 8265096218100487585864) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 9445561721537805353002) (lf 5973385241) (lf 5973385241)) (lf 8658034785)) (node (node (lf 1302683) (lf 9371720695450234617886) (lf 1302683) (lf 1302683)) (node (lf 35738356146207) (lf 1071931485487235080) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892581) (lf 9445831945212029468728) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 31338833174565) (lf 8264925065921484406828) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 1044938474622779404) (lf 1613893) (lf 1613893)) (lf 7449960491) (lf 3375485))) (node (node (node (lf 13221798021) (lf 13825761358) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060971) (lf 13422755912) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101206735) (lf 9003056033251550101540) (lf 15101206735) (lf 15101206735)) (lf 70926621122665)) (node (node (lf 1704078) (lf 7600833261072361553944) (lf 1704078) (lf 1704078)) (node (lf 66524816023577) (lf 1004392885984198664) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007709) (lf 9445831937515448074282) (lf 1007709) (lf 1007709)) (lf 3195149)) (node (node (lf 4228112407) (lf 837756397210255390) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405471) (lf 765693303332175884) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315726437) (lf 9445804925813288452156) (lf 7315726437) (lf 7315726437)) (lf 3211601)) (node (node (lf 57728186064937) (lf 837764093791649836) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 6789149494732342476814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315497005) (lf 878297595049787416))) (node (node (node (lf 9740205152083657170950) (lf 1008913531129298998) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458746027) (lf 17046683768) (lf 131404458746027) (lf 131404458746027)) (node (lf 102762974726248130400632852) (lf 9445534697741017825318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747)) (node (node (lf 1237015) (lf 7822239225953552613400) (lf 1237015) (lf 1237015)) (node (lf 33539064487963) (lf 127558314950704) (lf 33539064487963) (lf 33539064487963)) (node (lf 1663131) (lf 1153024867290284080) (lf 1663131) (lf 1663131)) (lf 3244321)) (node (node (lf 319523) (lf 9371873817837565493278) (lf 319523) (lf 319523)) (node (lf 140200551768223) (lf 91262686642188) (lf 140200551768223) (lf 140200551768223)) (lf 15369543845) (lf 3318163)) (node (node (lf 1044936279962468488) (lf 11677564974) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035209) (lf 9445579720543152078862) (lf 128107132035209) (lf 128107132035209)) (lf 140203773485231) (lf 13087522846))) (node (node (node (lf 2885787659) (lf 109964249628744) (lf 2885787659) (lf 2885787659)) (node (lf 1369129474381430828) (lf 8265042170506912530496) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1827033) (lf 8560226090190170095654) (lf 1827033) (lf 1827033)) (lf 115457138711701987074490430)) (node (node (lf 1677893641) (lf 9371900836136794882072) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 6936714436824497684488) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 9003074055346641010738) (lf 778271) (lf 778271)) (lf 3244337)) (node (node (lf 1026915284114751620) (lf 116559507521576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8657575985) (lf 103358119936012) (lf 8657575985) (lf 8657575985)) (lf 66527500755017) (lf 3178861)) (node (node (lf 26941055131685) (lf 954858786567913518) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 765702099828031524) (lf 42336231399437) (lf 42336231399437)) (lf 140753462198480) (lf 107213658980392)))) (node (node (node (node (lf 872488965) (lf 12214255651) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 139650460008506) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 8707691955289546227748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8121147507)) (node (node (lf 11745222791) (lf 6862900447727854010392) (lf 11745222791) (lf 11745222791)) (node (lf 9076626847213796245654) (lf 1008922871206674508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 8707709972986590625834) (lf 8120901705) (lf 8120901705)) (lf 17249067233)) (node (node (lf 10671579283) (lf 102265185058846) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148511) (lf 9002839845076273135624) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876131) (lf 7674728343549600366652) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 26940786663433) (lf 105564659515436) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115941660810297348) (lf 1153024867290284044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726091) (lf 3506557))) (node (node (node (lf 2617319431) (lf 14227767363) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060943) (lf 15033172044) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712329) (lf 9445831934216913190948) (lf 1712329) (lf 1712329)) (lf 113643749955258445950943320)) (node (node (lf 12013707411) (lf 95667712540696) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 882786896395665428) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 1044936275599491120) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162383)) (node (node (lf 999886538786652302) (lf 837756400163045406) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117047) (lf 747687700647411724) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693637) (lf 9445777905315035807806) (lf 7315693637) (lf 7315693637)) (lf 3473749)) (node (node (lf 92919941079177) (lf 900814488574951468) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 6936741461720796839950) (lf 40136939708425) (lf 40136939708425)) (lf 130307833233580) (lf 878304192119652376))) (node (node (node (lf 13490004103) (lf 107214866579514) (lf 13490004103) (lf 13490004103)) (node (lf 131403384938639) (lf 1008906378532192310) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 8560118003799113007142) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144052310303654074)) (node (node (lf 10268893331) (lf 7822257240352062128152) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 1153037515701092412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321749) (lf 1153029265336860720) (lf 6510321749) (lf 6510321749)) (lf 3195173)) (node (node (lf 1400995) (lf 9371954882630858309662) (lf 1400995) (lf 1400995)) (node (lf 9371810785588483047582) (lf 1062940778772611084) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7047274535) (lf 3473761)) (node (node (lf 90067113590792198824411146) (lf 11677925422) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262138234951729288) (lf 855765297221992468) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960233) (lf 954870333990141982))) (node (node (node (lf 13624270987) (lf 109964249989192) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 105561169952832) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023635) (lf 828755793683021866) (lf 2023635) (lf 2023635)) (lf 9445881521099734106334)) (node (node (lf 101715094462613) (lf 6420223629252828135454) (lf 101715094462613) (lf 101715094462613)) (node (lf 1423172670715281452) (lf 6789149491433807593480) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1826975) (lf 8560136028093227171896) (lf 1826975) (lf 1826975)) (lf 3408183)) (node (node (lf 88859811084653856798556166) (lf 6863008542915004121128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744825) (lf 129749620228108) (lf 141300197744825) (lf 141300197744825)) (lf 13282196222757367775272) (lf 3285391)) (node (node (lf 33538124898341) (lf 102266795671606) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162573) (lf 7674611236765148987428) (lf 59928820162573) (lf 59928820162573)) (lf 16577896691) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p22834 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107627d841c883313ec20c441f89f6107a210c4fb08411a1e27e86868cff13f433f468389fa1a0a142c16105090a1e0b0828685070584141428182c20a026abc1611aad051627f8144827f13fc09f414189fe0502340c4fd0d011a1627e86848c0f18a43034d8182be3602704c4ed1c11399e276843c9ccb0c2c6aec4ff1ab9398e263812c9cc3153c6f74e5f876610cc1f04e5d8022035272dc0a302460d2c0a1c4ff0285396670786429cab13f472a4e5789c619343108e409cab03b41aa8d5c9ca7036c1474dbf8c5a36fa728c4ef01a604aa727c48b0219393627d83b30919377e27f8dde9c971d043cf4e4982f631ca39dc72907951b1639d84710f361b1407e4e47812e027400e4e45887e01ac085848907c1390624d86971c81390e15786250c851b9e27c86e69c831e64333471d8e3a0de2395c78d0e5538fe070806b0215272621289c89c7b191c3c387a38f4a13d43d186729c77194c27a83210c4e19ca704c4f91c1137ae27f83b3086637aa71cc2af1c6f18943234db789fe0d546db4e358e661c9a22ac44308a9142e27c850a9b7313f46dc4e33821603941634df5876637d23a0c7630e811cce3d287329bbb057c6ee4e31865638aa717c34f09fa1b9a716c4ff0dcd358627f8d609acf313c0dd8d669c5705ec14746f18f561e0c37847998c860a6e14d87989c53386c321429b8f361e2214cc29909160a6a1c3c6a1070d389e06780e5094e0432712c4c709920bc2711c4430c1e115a6e3c4ff1b8d36e61a48db89c4302440594e1f80d635ba70ec4f90d4a382270dc57f0f1138666b8812a9c2f018c02d801c9c2b18846dd4d89888e3622384c79b0e11384e221839908a538463268dd28dfb1e9437e4dd589de37522ebc5d71c19383e6ec87868e8b1e943a284729c1b18a431685329b0f13f46f8834509161a02283c4471b0d10ee27c843b0952141a38ec71f0e39382e3d587358f061cd2704c4410a19381e27f834f1ac138161998e0386060e0a700c1171bc537fe22584da9bfb00b402d8d71025d37ee054801c9bf310e420f4df789fe37da241c483091637de19b8d608dab1c7c36a47018f1a1c02363c78d0d8d37d62e884189be713f41a2868109b205026f8c4fd068a35726f7c6570caa14ca303c44b0caa181a124c24919a537b627e8659069e1a1a6f5c0a508351186223846088bb111c22e47618ec61d826f4c4fd06ae174c34245d98bae17642994de78ca20be43334de58b9a173c2994de389fe0cf407681409bc3045c0974d7781d635da6efc121012e04fa381c71f0e05370e6e1873a9bbb16840f74ddb8eb237663d287a29baf13d431383150ce53756067812c9ba713d4313832d0ce5374631383151b75373e06680c9003937361d983e09b971e6c3cc473d8e7a199c3c6879c8e531cec3cd87289b931e3439e4dc7868e03b46b04dbb89ea19343478dbb0ce637163cc8dc38f361e9a6e0c0e1021936fe2b2867e9ad735ac3cc46d38ec61b4a6dec7610ec61e3a6ddc68f1653193433346e781c235820b2c4f9165100ae01581648d5f1294277845e8ae3015437387930d5d15be2b8856f091936e632c8db78c5e1a02028c15d0ae20142364c7630d9136d629186129b67149c3094daf8ad636ba6d8c08109b536be02581909b5b165c124807903c136ae05f827f82c209fa382c6df0f2a1c126d4c079048607826d3c0d51b4b13bc09743a1871e10041d04da382c2181414146dd8efe1b720b4c15502d1368628d85270b7d367e2a686129b3b01d4043405180a2063a22dc03508b5366e37b87718f0a1dc235bc7950d6d35666c982788d97056c6ac46ad8d5a1b2a0bac15b0a9605d26ccc5510eef056c0ba43ad87220eb22cac59502b201dc20087769b2f012c0c64d958312062c007852103e51dee2aa817182b605c23bbc77703c100260ad80088d571aac3bd477f8f261b9a374c15b006e155c0ba46a98d521ba236cc77f0db1167e2ce859f09b5364e37387930de51bbe3ca86ee82ef056c00381769b23056c0bb4d8f872200dc2ab83aa9b1b056c2a581708ddb1e4c3764d8b9ae204c23bcc7790d771d5c35d4d89894a361e27784609b0b1ae4391c7850e4505be0ad816e9b07056c01b855702e51b863c286e09b0316ac04181f09aff16842df47778b721bb43c98776801309fc14080090a3605da594c4eb0946142258bc1590082090c0bf46cd8f4a1b32586c03f0abe05fa583cb07161a2c4c1238b16961b08dc1198b28960f2c1c586823d161535f604184da80f711dc23a807b00fe136a6bdc07d0b4207ca6bcc59b0bb910f627c84a9087a14226bbc09d1ae52be60d0819515f135d606a812a9ae7045c09f465d8b5207ba32dc65d0cb614ca1f1c12100390f761f1847907b9116e1c8845b0aa60eb22d2c15b0aae05da2d1c5a50b46136a6b8c119023600726b7c4ad021d16063ad857f8f361cea287c5810a1e15fa6b6c121010935ae3cd875a9ad319643414d6795fa2c3c0d28b149acb169c0f947378da61d8c3d6411183d607bc08e85a90b56136a084c11108fa0422172c2e5010207c2177c7210f2a1cda176c2ef09b20bb26b1c25f0321358609181409abf2124423853289631284158864288cf110c23384b108ad357608b81409ab7234c51582a9141914ae29585191ab300cc0bb4d57817e0a0a6aac15502c9) (q (ReplayFast.packedGroup 6 0x236c6ab838891b70cdc46d8a531e17234c781c1491259236e46d8eff949a24a40a488ce9dfb193472c867291b7125477e8efb0c42189446d814912653bf624a8efc9aaf0b0c08e8303025e13b426e8ef903be030c15e82a506fe38946ab80bf0a460354002802d00663c0c77f84951e163bf677e8efa9e1712546ca8f09884602ea77fcf071dfe23ca783c8cf016602ec0a485f11252075405181909e0b1d842824f03949e0b0c08e8303025e02fc06a802d03be030c7818a411ce602ec21f8a369e0713b45294f018c8636f66de850491b7188431288da9dff3bf42508efb14993bf6310862514c93bee3078e909df30c0c15e8ec3867219647618d570c061a843404ef78c06355a0efc1df0d121976181838885e30bc432e82ec9deb001c0f741df85860cdc19c8eef09da077c779c68b0d2e29520efc1df11fa25840a48ab483bf1a34529407980f208d40ef4ef1886a1432777c11d1dcb0c0c097443d854a234c50e8a0d14ae293c06d84f50c4e38ec221849709ce1e9c3d487ad0afe1b1c3a4876108aa03f41d783bf00a628dc6f5843d1dca045c4964deb898a13b45298a410a0a0524213892d1bd62922772c76111a610f44968ee51ddd10f60a4843d14a53bbe4698a4f092e050423e83db084614140978a530702142a381c7030f5d3bb624a8eeb8c1e139c7484ee994a2125430784e71d223b9e3128a0e9dcb0dec0974e6389b2398a3a3c68911a6283452b849701b6139c27a86270d1a294c21d8a370a1a110c21a8a4114920e641d887469dc712c4770ce0f1c751bbe37786f49dbf1364263812a9dbb1e246e5866705ee04b276dc06f058203946b74ec3823a3b0a1d2c3a501a61aba767cecf07b13b662e986848f471e8c3ac4ed78c1e190a3a9c07d00391c56199838486631d4c38a83309dab169c12981ee9da7194c19286729da3014c0bc81d69d9f00c41d64ecd872a136a765c5d31ad10ef61de86449d93174420c4d1f8732347a2edc3430bb61a12763cdef0cfd3b1631086429d8719641784ec19b0a0e3a75fc33f1bde1a0275ec1ab198d3aee66f845117c13ade2558eb69d73153c1d54eb789da142a75ac7970cc5386e70d863e9d6719443a747a181ba384431387490f511c3e38787a08c0318043094eb18cb21a1a757c3b308313ab6072810e9d5701ac0844ea987ce1d3a753c47b0916042a752c3b10f1939ce26f849108560e6473940ab81420072054c0a9015600720f0c04b03c138e62bc8e389d47029405c4ea180d2042274fc0e11bbe35dc6e74e9d8c4e39026a3c3991a8d3a6e2c5843f07ba076401a8e998aae0eb274bc0e11ae51d7e39a875e9d2b03840874e9386aa0502748ce2908ad3a3e72586629d1b102c70586709d1713b40974e8989160502743c34f1d0b19643404e83897a19c273dc6210c9a1d243a687a90f3a1e3c73d4e818c9a18843384dd39ba6383c25847478e8e15fc22947298e52114a73fce0d0cfd168e32986210d2219ca20bc5a3082e0fba71bc2b11c6d39f61d8840c81d303bc0744e7b8ce218fc33185c10aea16bc2fa4e798c9a198a73bc06d017516062c084529ceb382c20547318732115420187310e7d39ce22a857f0eb6141239dc4e507321cec22a4e719c421032737c4ed1c3139b6073801c9c8b1884720c64d0ce538c609f812306b537e623e8d729beb154c1d5461b9c36114a30ac61b0a3618526d4c4ed0a11365626f86970c1e14142c084569ac7045c586c4ef02552be607380c085b30b643a747a58ca619ca3cdc5a703e11e5634b87938c1e12c22d2c0370b491e361f3840a8f1700b4018845e88c700cc23140e981d200723c2c4e31c8104460af81108f0712b472247818c4e38c22cac2090b291df62188df48eeb13ec6fc402b8a8600aa3b5c15f1b291d8e0ab8da8874314fc1d0471f833e2be21cec1a7161907860ae8d6282ff055c0bf415982b207820efc15903bd0e3e1c7839c873f0e3c1cf445988861162206c4f30819115e221845688a7110c229450589e21412339c4f50ce504e627b81388ceb13d433a467189ea19c233cc4f50cf1104e2798412882313cc208440b89e6102a207c4f3081d059e0aa816682c705540b1470f8e3e1c3a3a8c7630ea11d363b1874c8d631e1435847538f2a1d4a390c7950e411b7e3ca86de8e631e0c39847498f1a1d223b4c78d0f151d2e3cd874a8e5f1e6c397474f8f4a1d3a383c7a50e0d1c5e38b87808eaf1c5c3ba47258e2e1c9236dc7570db51ace3ab86b28a2b1e4c28a47678f261df235fc7930d7d14563b385148eab1dac28a47538ed2145225fc753097d1d463aa84be8e9f1d3c25f474b8ea212fa239c74b08e51d263a484728e9b1d3423947478e8e11ca735c1171cd303840a0467789ea19da258c625096136fe27e8dbe9c7f12b471f46af888e1aba6d7c15d1b5d36b60ac8dac9b2f05746cb4d7789fe35da6b9c4ff1ae535ee0af8d7a8cbb057c32e4d6989fa35a26b2c15f1ac90e9e1c883a685cb057c17240c1889a03020b9c15b02e5063e0ae818e832305740c841eb82be07aa286c4f90a19142627c8508831b05740c6418b82ba062a0c4c15d03111196223846488bf111c22f4463888e118a1f7c39507dd0ea61c883a887570e441d5441b89f6106a1dbc393076d07ce0af81f283db057c0f641f182be07c20f7c15f03dd) (ReplayFast.packedGroup 6 0x1e8c2118a41084e10ac52486cd146d187e15e8a0d06160c8432e8a1c8c1b031c3438149125a002c1c08f1e8a2b1a1c063800b0a2a0e0478f8f028a2b031c343800b0a2a3c0a2ebc6810bae1a0a063c697018d15de21885d10bf1145608b8f2488e316940ea40c78d0e127415e8471141214543ae87690962031c71b451589c61a1c24e8505147a11142158a32818f11c40638a33088b01b479140c788e2183430584e30d0e0af450480db0c4a20fc41d849d09e2002c16182a50aee28f421585050eb21d6c3ae8dcb0e561b1c0a48929022e187c07e80c7076229141cdc43917cd031e3a283cd097611141cd80c70d8214542d8866905ee04a230fc149125235dc1dc8a0901b61274278805301ee0f0c1e48745157e2b046c783a70a2e3c1a238c687093a0af4152819309be11c43ad875d0afe372c3b4860f0f2a190c22984570c92207c411861f0c46031432783991409193e29d857d0eda1dbc28a87210c9e0e3c2d8866297cf029405b4b2f80da02e2366c06d1d4511c630786870292127426f85050846185415e82a508e2114c2bf87890962190c32488251042247430e86210aea283c35083450d0a35246c385fb0b9e3982238c60f0c2a002c15286cd1dda2f9c2388d4e8d9b183c343849d09be141430a8193018a03d407b8d4f0d9a2cbc29d83c50386072463e8c3f0abe059c79ac57d0eae1b926a7c3970c1e1a1c0a4849d09be1414211844309e2002c1c086a11e3e24bc73d83dd0776248a343c6151c3a0b0c15e82a511a6234446788c308b2137c31286970c1e190c3c4878f0afe372c3b084530a0a1a1c35088d50c9a198c1fd88ca8d0f0e5c1ee88c9078a0f1c3438d4e9e670cdc1c44f318846109c21588cd119217442c585f89e5f194c3d14f2d8246050a795c925084e249a794cedf0d010f7603683dc9df3188477c4f27823e039c0a04f25887604aa791c43f01752be608f8af89e430c1c78fc11702513c7608e830302513c6e0738df69e33190c14d866c9e2f045c0964eff8afa0154779c6b30ee53ba632c84830d0139b602581909c430f9c2074df381d639b26d5c33706020e22473c0a302851a8e24a849f11cd156635185588d9b353c07b8687839e2cba335c341014605122acc43b0a1610f623d847d1be510ee26484c7068a3a24204c3450d0102b6056814283bf0474181812c8017387400582bd03be247415e82c303be282c1dec1491185077e161843b08b2002c0ef80c3054a10f477f80dd09ee189416182a50886139c3078eed08ae1a5c39c8dc90d9a1d141d78a1b11a2194408a831f077a12fc09c8a3507ca1024048843f0836291a21ec9290c4a3bb434b892a877f1b4c07e813900a63882005c3bf1be211f400584ed0d46142a005c2c3077e077c1a28117028637c424580e701aa00cc21e843b01860af4152800b1352269c4cd86970c4a3bb2005c2bd0586077c1df843b022e0d140a18df10916039c06a8033087a119c3438459006a00340058dab0c2a181c06182a50e860bdc1c08d870d0a192c7748a4d09ce183c22b8dc90f3a379433585890b5e1562774c6971dd227fc504860f19f2351416d8cb69dd31a5c3128eed14323ba405189da9dd30c740ee8ca89cbb361c2638de08d0f07ac0f882590cae1a1a3a3cb830402322a286c6e10d7110ee15e8a0d03be28741df82c303be030c3288a4f0876139c1a281171be2050c24580e701aa00cc21e89ab05f61d1c3cf850d098e1a0452086891bd716dc33447479be2122c1a28a4f11a6125c06187610e82115428684c70d02290434483991bd628da286c9ab1be2039c06a8033022e0d140a184671bc20e046c3865703e2028c4ef831d03ba2ff4641820d16d110ee32888d3149e24b422184e709ee04540a48a5309da1a8c286843b0e8e12fc21b8a4107ce29223a3ca3711a6125c6e484550732290221ec307044a08b40978d7b098e096434343bf83be0b0c15e8e5d077d0f762c5843f07b90efe4698a4f141a139c52b80c3092e1d1c21e86890d1a198452984ed0a1a399c7788423146e29041df8a48887b287424b80c31c761e9c2bf8455072e10f23a3c49709ce295c06184570e7237643a38e3b14391d1e3468a5309da1d1a72ece5d1c3b13b470e4e5d857a077c16180c3054a11647798e5d13fe189477581df1431397615e82c301863bcc22c82a51dd2188472e84e31df6282415280c3057a0b0c77984591dd2188472e84e31df619441908e3b0f461ea421186c7119e036c07e8053017539763108a0b1c761ea43b4864311e7183c52647918d161a5c53947438e8623cc3c88c81042e2d8a479c1f7041a082c5b3479183fe08045bb47438e86302c5a1820517ed1d0e3a18b4104222fea3a1c1fb03f22d1a398c1f7041a2dc2078c0bd01e11ab60028e5c8c8b15546c84467800e005406a4459893623ca1dec443077a1ce43a1857f0e8a1ab43c480fd078619121dfc3e70e610ef6221846708b20efc07e86c30d5a1d143c883bc877f0efc1e487450f0e191278ac7010f5238ea6edcddb0a0923ce24a84a111e515a62b4856709193c4e26f84568c2f155430b4f11947239cc5214f0f829222ea77cc6911df13c360ff820b19191e8e3d185049df3137c7484d57817e0352550c39908a9236e27384e91541077e15282bd0586030c0ef8ef9023a0c0c09784dd09da))) (q (ReplayFast.packedGroup 6 0x142a078c5670c65031e06382c3072e227400587bb0f721b22063c397157e031c07883c30c1b1a5c49643c381e22afc063860d07861b0e34b88488c1b2afc06380f10a3f1a5c42344b98d1a295a259c6830d0a18b46f743c38d92002a078c39700160af4078839107862084364891c87870e5c25983c3088a248a1e1cabf018e12cc1cb8925125a127407880db054a0af428f875d0ed238dc2ba86c70eb2376439986fd157a13c41dc842b0c1a030c07e805307861d1425c80bb016610e4048840d124d18366c782bd072e2af43e9800b09de0e441528ac1123e38ec49786a10d860a3c0bc860d03a91b0e3e9830b063a1cac48c451f872e2afc063800b124a147c27086c31655147e49284e10a0a10ac7958b3b124512ce078800b09660ee408b83911ca21b2428f83aa8967045c07883910016394425981cf0a920eac1e880ba8d93045c7288d770d9112ce0058d7709661b2628a837b0d8112ce585806d105d119631087a481e3002c277846508ba117c0698abf018e0e5c16182bd0966035c3648de101e2017402480b2962713842824785868a1452364c60901860a9417b837b06061e1458986c90c4a209441085149627212442385148d93127415286430f1e1d8436480fd00a602ec2118ae589c61412259c00b09de119422e8609072e2afc06382bd054a12cc17b837b060635743c2c91f125a2af43a4c6510f0912ce15e800b072e2e8406d84ef08ca1174304845f01a6030c55f80c7093a0a943a4862509621e3c3b086c901fa014c39087d70fa61b0425983dd12451d264248847125a35dc3604465872e002c23e8465162624b2232c2bd00160e5c23e8ba10c4a036c005847d09de2afc063849d072e13c41528b2b16261f5c3e98ae502661b04097805d023a247c25987590eba37643b48e3b096224bc30484650d42030c3a44bdd89c21b0e2158504896713c405980bb0122028421189270a0a0ec425984b50d852b9631284ef093a13c415282f707020c0c48f84e30ca21e14304846501861d243ae8505085624923a4c62501b61da43638e3701fa0f241e18ae50e912e86589891c9657129423e89231627357408b837b1b492c2e0ae815b03a92af6496862512391cbe019803708bd197603280ba872f2afc0638149072e2afc06384e316161a5c59586250936002c16187b90f762354196864d0f46108c32e837b02661b0402e80ba8cbb0b0c55f80c716162cac1cb88d50d2e38443d38dcb0e12193419684e316260e2432e8cdb05ee0c1c4628669115e04540fe82de897713bc22e4397957e031c0a482a516162afc063869709362cac31284e30586002c5898ba10a0a1d743b486470aea190c304875b1b961cbc3ac873301ba13c44658397119a174421c85f8872f13bc3dd87b90aea0f9c5ee85f90be610fc2d788c908060ec41cb83c90e92119455e84bb01a6017433482f70d812f762e085d3081e024c45f4ba182923cc44654b3b8b1601b472f4b2b957e031c16182bd07792c4e1c08689157e031c585849b00160b0c15e81490f721eec46186250d4204cc46a86c109c60cb4326805d1e121e8a585cabf018e0b0c577c14911a52b0627781de957f002c41fc4a309d61a942854605823a04ba301c2810c0a180c340483b9e4e358c6ae81170286034c0758dfa9047184c2a9845e903f131c26482f28f5f10fc2c583e08edb1a2c32686431c1e19c2395c5d30d0a1a0c23d862d098e117c23085531bdd1b3e2b7819087830f043a240c78016031c09986ce8dab1a8472e413389de034c09946cf818e0b0c46882bd1416036c00586d506161b3a368c5c707620f9c73a86788d9f211442184ef0d8204bc6bb805d022624ac05980bb0122028409c8a470da21cd43678423081a0ec421f8a348e4313bc6f046d5818e1b541c445159e4e145236ac689018e0b0c46882bd1416036c4228843001613bc360812f1aee0174089811d125602cc50d8091063e04e436a87af1c761a8452a46cf87ce28fa366c439148d1b0e206873508e51b066b88da48a2b391c1f1cf27028a050c07583e2824b383434240c786f60bdc16188d114a6128415e8a0b108a210c0058307060626a450d86510a2a030c09280d30196031c4958d5d028603ac04b801c818f036c152831f022a1b040598053038603f4361870705be076c0ee80c68d8304544228843012204e4367870905be07744ee86878132027c00e451589de358c4958a1b0ca226a417b80db0c4a2114421831f022a14540ed82df0e1a1b4c09c8091025602cc327c11b0232187e032805d0039145618f884510861454306861f01ee2f7c0fd8b3a8c3f2c4c0fd8aee8c1b019402e8e188a2b045418f80db054a2f7416f8c8301ee1c2c3868b0b0e021b4c0e1828f0272024411c80c784c22772005c2bd0016387430a8687018e294c5268a0b0c1e1454495860d06f60c1c18189a914360c7c5f28cd901ee2cac0e48c31041a2e82306c00b025304a426481328a2b3874063800b0d0e294c52682bd1416145452a84e70c1e187c30646238ca2199a30fc1170d123c92306cdf10916045c25887891b9618343258409070204a2306c1170cce0bdc09686a108751456273860f0d1619342588dd30f1224ac6e586631e4228fc2db89a8818f1a1c15e849d018e283452784df0a2a295c313868d0c9a0524496860d0c3e) (q (ReplayFast.packedGroup 6 0x3e0e06785069eff0c4417c8f7e9f030d2c6b04e598c1e1254310831b1efe321c1b58e588cdb13a424d85050eb6372c3078adb018619b27bfc62109ca183c6dd4f7d89d20e647144f7b89d2183c1cc8de71ef3392c2294f7781da0d446ae4b2f887e2cba7bac4370a1211e423e841b09ae04fa550c4e515413dce04f805d0165364e0d08d928edb18843b64ef989363be220bc4c5082d1cee249873a9b7b07ec6de4f7181ce04fa774c34f1dd138de2508e369edb1a4c7b64e9389da3bc26fdc4df1bf536563268d948d471284351477d81da3a4a0aac4fd0ef900ae0aa802a8743009c1d04f6f81c237da7b6c65306223dae31086728c5b18b43148def1bca1a0a714c60f1c52114a205c4290762102a7b4c44709de136c20bc07f082d3d9e310879916513d961c8852d0a3a13bc7ab4f6387ce353a693c69b0d2e21c2671cd011712100467e48e7822e239a656c1171b0d1fc6183822a8e7b32b467181f91a4d18663f886191d421cf4181838c8c331fc473a86189ec3131c0974e75860e0e323f8c51d001a0e541c980190a4a004c3f88307070604a439e8e05066e0cd40c88e750eee08b42f085ef083202bc05b4e7580d2075c6afc5f101751fc628e800d0a4a004c6c8861900d23a840e8873d1c0a0c0c0c883350705186628e852907222bcc29685251ebe357c28e852d0c321fc46a6c60f10811fc63f8851d001a364429485bf194e39d43ff88350b6e35327afc5250a3a3d1c2c64f318a3a14b429485251abd1cf679880c307222bcc294852d0a4a1474414884105f619442738f5f0d12357c30784950e793c16782879e9ebf19441c88af31082030c294852d0a4a147475b88451abe3d4e24884e70c1e1a5c39ec73d08ad3cc63ff8f5f0a5200647a981f3001a14741838f31044a1ddc0348f609ebf14a400c8f5303e6003428e87ff060e0e3411282c30eed3d4e7a983070ffd3d4e29480190a4a004c7b18f5f03e23cc47b2838307120afc1618101031e17ac7a94f6584aa02dc05981010bde0e327b1c00d0a3a36443bb8f31058601a41c68f618bde02ea7afc2250ffd3cc6006852900321474183822b045a07cc3bb82c300d23cc41c1466d89d219b417b81289ebb1e9c6e5866295e713bc5794f5b864e321a251c3910a5a147425184eb1ead3d661c8852d0a3a129c7abc61308b93d5632f84da9baf183c6eb4f538e3e1fc27a8c05301653d1e21f8f4e8e3f159c7a3871f17e206ac5814b6d87220e4c25683de96972d2c5b6488385d2136a43cc883084e10ac43c4883910610a443b4af3894e2bca7a7c391072601ac25683da9e9b10e47a44d1f884a347a7a5cb75171a07f45b24f49872a0e4c7644f478ace2c546088199189d3d160a487c89e870cd41c44ee1911622041cc888e9d1f026c1f5841a9bf712442824dd789ce3a3c22b4d958d1e375a332c665096e19b256dc49b1b292b5603e85a71bf52b262508ee11c6d26be1968327135d2ae65648adb04162b521cec25d03ad055e0ab839c956f2adc55c4f418a4207ba79fc15f03e214a400e4f3184aa02ca72fc3d700e12b5e2b5818a95a3152c0e6802f02e52b2e0e38f3e957707ec72f4ab7956e2aec0d58aca956f06b455b4acf8ada063a566c6f904ed2b1619d838282d33cc40b44ab9958a2ae40d98ad6958f15ac0c74ac395862b44562819715992b0e5638ac303522b3a563c19d032a2b1a2cac53f0b293cfe2b58f3d808a063a55bc1b9156d3cee02581889e7316442dc4f378d1627e279ac04503193c7e02281888dbb15ac0c642d98dba3c7a16bc2d705b13cc628680869d4700fc75144fb89f613fc02180ae9e4b165c0ac4f218aba15f278fc04104963a8a783c4270f4523fe4b3896b064e23fa751c56302fd350e03e8d6499db15f4659c7570dd5091e2b68d9682c700940b1423d847a3364645824719d9329e6108d11035a331211ec23d1a8608dc653423d846608f46594e75836e06c460b4e6180fa09440f74089804e0e3c6c28088804300846aa4e478aba391a72fc0770ddd391e29e8f351c8b00946aa4e0f87a6363a377c597046e09d437781589b2701046c94dfb84b207ba6c9c55f047209d46c9817e9b7b01dc11881589b0f0d0447346758b8e19d26a7c3b108521032654c13d0715321e3458e4498fb12642148504987f12645724c3b81da0cf40a244698f561eb439a8761081611a428240d1894e018c068810a9873033c58643d596ee302c10d8cd0875700c42a483d5075530c60bd832b18b52bf6005838495eb15e44b14af3819e117a2b3c567035a06840dc8af28acf159c0d9819b15f9159e2b38af49803306410b8b8497ff305c10b8b8283ff07fc64e8c2903ee333a0ffc1ff03f2082c60041ff982207fc6434b4d969a30a45cb820d199d2d365ff8b7d04162d325ffc217042230425cac02d00e12d2e5a58c2704022e525a5c20503fe2d2a5b6cc9b16da085c5ff4bdf98622f7c5b38203168d2f7e1048bde98632e646158201193d2fee0cd81a118152f966418c0d03fe33225efc21b17f52e8e00582ca9743031c1654b3b863e0c7448c4b2b980a30e40fe8c1696172d4c61c8215182d2afe60c8b55042a30ea55ecca919b607ec5d147a59b7a191a395c9dd03ba286a37ec5a703d9159e0d38be88a17274415888be878715440b841e18ada07821cbc4eb0946) (ReplayFast.packedGroup 6 0x172e7c58642897f3ee446a43878142017c05c40ab8292030c1c382a5015612fc33786211dda1eec3dc88cf11823c1a25fc78711a902ae24d84e1060e1c443cb879f1bb21d8458984230856109c46288c91eb639da04dc09b01550fce2218adb1c46375c1f98dc9097d0e1e0a485cb070e19bc27b87bb0f723c1c7e188c18872034c3b386c0870f0e1c46a4767814202da2e5c49b09c20c1c38887970f3e37643b08b130846109c2e58c87064e0cbc46e88c10e27029c05b45cb8b960cfc46a4711918a3eac45745cb91aa0efe350838a836723441d183bf060606cc2b0c6a11cf106ce0d983a285ff193431084e901b2128427b84430c1e388c7768dd70e7215fc6e482b90b6616dc2d88dd90e8a1e243ce8c870ce2158431f8b29065e0bfc38987110ee21d9c2be83b10b9506ce1df81b306060cd41c182a5018629543108eed149a04746d24647830e09a20d9ca0b01b212840618e051f220ccc1528a550c423bb44ee832f190e1ea452689790ed21b1c27780d30c8e03f47c781b9036605bc60649398aaa1dda3cac1150ca23f021dfc795077e1e1c50543bf89d2282c3ca80d90942030c1df8ac5054a21144218a1b14aa18841938c871df61ea452686c701a61b0407e809f1ea10efe06c84a10186024c15286cd1436295408a8c870f521eb436383be8d9b1b34193832f13c91b36539832313f5024e06c83830616286c52a89dd022a321c3d686d30272024404986cd016d1e56183878f0d421e541a18ed90c5e282a3cac6a11272282c3ca862f0dfa1a1249cc33f14150e8e1d1892b12720e8c5ee88d10562047418182891ba61a84742847f1f3e13bc5d1861511e6345a6e9ca550c9a374c56088f287d317441f44d89994a32341058c0697bb286c7d28bdd05f626a2686c2f7060e2f764688bdd0e1f286c274830b022a19443c789a906863eac38789dc97bb0ac450d8289063e1e3c3508ba11a1924e61d189391255250627784da92730e8c5058fa502520c0c411cf290f1d10762ea80a708391e5650d89a91f7e27723c7c4e9143629544d483271f5d1e1e19f86a10711141e41185068307060c00e457780fa09a21d1c3a30aee22743c7849b12461e1c5ee478f9f4a10fc3c78fa5087e3f347d48fc68f1f362456086090f1d1e1e7d284e10eb61d746e587691f921e5456089288aef0e8c0a48ebf1f4a10fc24d857712822c4c21389390f0e37647088e769cf30ce41c44e77919a3ea446a4939887e24e24a0c43f0eba1da449cce431cee22922bbc6090c1e362446743e982aa15dc26a83e90b0e39fa48bc3391ad11e3e24d84e109621e1c3c4878f1bb2372c3b08b13084e24e47d489171c7639e248bc9411f56245a7d4c6a10ba205547d48576927324e47d5891287473f141d1849b09c23c74491842b0a0a1d6c6e58fa51f93247c7d5890a9f8b0e8c0a48ebf9d7e13bc24d84e1119210ac282875b1b96077c4628fab115e3e9618381289d7f126c27088cf1f4a2322726c30704590e8e7e2889d1f8a24747e48447074a12946c486af07220e8c75f843f0c1213843098e4d093624bc79586210a0a1d743b48643088a0ae44804ebf9d7e184a7e4cfc91f9b126c2708929125e183c326812905ee3d9c7e5c0f91ea53f2619f86a10c5e1a141c485d1060e3f1e4948f2b0cda242a7e2c3bd02923f1422383a5094a36243578ac107220e8c21f86131d7e3934783c49b09c2231446a88cd0ca20c9c3108f069c9b18ac2978e4c9f8b3c742788f291f87231446788d5022a19441938fc187961e9c6434f29867e1a843178f289f7f0c8c55e4fbd8c1e286275fc62b0a5e148c3508ebe9f770fc43a084529f731a846dc4fb78616321a7dac60f141139e673c890c9f673eac17d870f83ba1c3a7d8c3250f453c162158f051f5719447d54f9f89fa1a8419c86591ad23e7c26d85cd0ba20fba7d7cc870c9a37147d5470f8e1e0b7a7d6c32708c90e1e19f83869f570bec6f54fa98b0e17dc1f485be9cf316dc73c466d8b6e19b2742c3391d093e9e74f8e3e9f4b183c2c04fa3814a35ca1fac64d0f450f2e6e5857f09d21254307845307ea0f2a39ec5b70e79160621583990b021412747c4ef1f1d39361d98e4d1d1e03a27d0cdd9190d3e7e27e86591afa0bca331c5b70cc90fd61fa86629f3b033c0944f9b818604a27ccc7390c4237647694f97894e3e0a7cac1dd05bd3e4e1938f2e9f230af4702410b819e32ac3c5810a9f1f0474182812e9b9b12a42178dcc9f1b032c069801c9f170a6c33145898b0a16246f7441f886a17542848479083d2976312862114b93e263078a269ebf046c0974cdd87261124246461b892a186a655caf3094e37d47c14b2b965632ac10781f7195d32ae674820319152ce65c1845116713216642821503f632aa642ccdd04123212727c5190a421632719c0df018133ee23d8e4e999312b40358e331d550dc65968d3f036630ca1b6c16102ba0a7a1b5c36d06d60dc466b436d998e0db4683436586ca0dac1b3837119910d961b28cbb06da33ea1b2c36906ca32e22a4c06b1ebe2db21edc3e107b615241d64729869a174c7584649895a042c086806f058d0f2e22184e50e95016639483ca80af015c00080588c83190423586489f0f37647b6461b8c361922759c1151d6503465798f8301a237d26ebc4951bad3e1607180610215)))) (q (q (ReplayFast.packedGroup 6 0x154c794405780ae1ac436b46f1823a30e230dc5790c350936378824c85ff02ac17f8dae8d471aa435c466587621cea1f7c5ab07dd0bfe7338ecf05fe3c1c77d8ed91c2619942db88b91cb222f2332c4e90cca0c6c3268c870e1e1e9c3078dcb11720bf433446658d4613a445e88c111ee0bf43078f790cc93b6627b8fc29d9f0bfc4634ecb8c4a3df2709c4ed1f1d373630789da869b0d347654a6b88de1e3217fc14705fd198e17e866287970ac450042ff87960bfc254c11d1d150bfe7338efb07960b4417b8f070952289c51680f905fd12a67c484a1145a188432187890afe29aa217c42f076612a47678dcc8797051c1e543538c5e0d4c76c441f814e107a545c69f1de129ee317867e94d713a47b38a8b1c2629ea1e5cefb14d63c1c5138a11145a0f2c19387a71ed53c8e0fb8c2e9baf030c6eb4f0788820592535c64d0ca229aa77dc69f1c1135f66be81109d23189415586429c8713a47d5457182ae00fc2b84e238c1e199a4b4c96904da258a70cc65109d23eca26dc3fb08a5046e6b28dd30236136a39fc7350e7d36be0558dae9b6b145c6da4daf945204360a388d0815702ac2ff810c95cf1494296863319b91e562968529072a3d521f5c39507d6373a315c1d11b5e07622ffc6a51d6d04663078a50821b04342ff8119015613a4479862b01860e3415282bf14162934312878f892a3a422ffc10d015617fc15f82a509d2046409480c3149a282c24a86251df50f2e27b81150ca20f2a2ffc10d11e613a408c80ab0d4217fc1c1830b066629545268a0b190e12543d387a90afe1da468684531c86030c1cc8979021201bc51a462b823204a22ffc6a1021a13dc2ff830b14aa29343ca8a1a8bff0e0c08cc5ff021a18544798ae709d20c0c17b80ab0232030c066852f175e0e8c1d48d4907ee100433287110f3e29bc3a08e228c030a8414c862b050917fe18383030d421e3a297c06b1e4504360558f9d0156386457984a71f06154c30986010bfe04341bd86811e0d043657984a71f06154c2778f59019e0424086803101c614ba794c3a51f0a14be277852e9e0f02ac0678ac11f3a0c1c3c74e19819e129c77783a51f0a2bcc2538f830aa6033c2778f590a5f184c2978e189ddf033c5798cab1f3a00c41c081089da3033c57982c3021201bc0188caa9d87002c1c64e99806e3a6275fc3a9006a04a275ac5e30cfd3ace01987769d3709546bd4e85806603f273fc5190a36197a73cc0bf050939de1068b989c6f06240c5804f0add374e04181f29b6716840f84da582b6057c112498193020c9c18f8a64930329cc1968a5886db0db415c82b113010a8e26c812e830f061c1514d1389da3bba686c4951c452f760058382937723541588a0e91d70cfc1c548d7867e0e22454c6a507190db645482af11ad060e23e847b053e0db40c148df8a3236ca46ec4ed060e1812387c64d0e1d230647b839911d5208e312862113091d9e31786848e2319441c38eb48e1f3d74643447788ee136a055c1351c3a02aa1c3c4f71d65046608c83868747125424f8a96823304647d281290c2a23cc31284e905ee0e8c152838106f6351418f89bb14de16dc24a8f1887471e3c350870f0715046657984a71f06154c2778f591f4a3e7430086130a5e17fc61c81190236385c084838106f61a043c7438794163e94411411381ca282a055c3a3012602ac49540d387ce109c2e384690ced02ae055889d01a6030c15886251dda0474181871081a722743b3862501860ac4776849b0c9a138448f87d30fae044c494832101a61b041c387a28ecf22741588289125e247c5d086a1071639d41a1890b123216dc0ee8d13192e0b4e2d081ec815702ac16980c3123a188408e83031c0a0a9477687119b4a24a21c3c42308563cac1c3892285a712fc49740ab8156247432686210936138427880c3123e044c38889291c463d4c1f9873905a63e82388c91f0fae1f4c32684e101a61b0438885050f461d6418583251bb2237448c471188461d9c7954113923e13841838fc90f2e1e7c6ec87611da62c4c48c84230e263caa055c91d093624bc3178787060e13847e4892f0f3e1a8419f87610d0a2c4c2e88f2a81270e8c0558113012515862138b128227158408946c780da3a6a2b0c0c30512158408e83030292126c27088d51c221e9c2bf8e231b4a233a1f4c6a107d1044e06181490936138406e86250d8e0cb4708864d0f4e1eb43d1857f1b961b4c2118e230e2202dc1838091017604e40168113022a369c06588de8d8f052446a86a105121b1c5d08e748d8f126c27087110f3e1d8458984230856109c73b88c88ac30c0c76140938746024c05540fd8aa23642049c8d10126030c07e43bd8016075a07ec4bf06060ac425080dd0c4a0a245d08a5507060cb470883350f5227743b486c70e021e0471b80fd051e25e42ba8ed08127343431280c305623bb425080dd05120ef4337832d1c221ea45d08845108629343b486c70e02034c36080931c6e03f41478f73034e25e21decd0d05122e8452a81b38d420e32055c1b301560ef225fc3030ac10fce24d84e107e502ae1d181b3029202ac19983030936030c25f86210c9a38141528eed119e034c3dc87bb09c21b0446085050f461d641978dd9117e2376338809f030e170413448c1884610ac21388c9070e2332050c0a10171) (q (ReplayFast.packedGroup 6 0x11bc7414f51814a3dd426284c90836122409f4f298a8a163278ec2bf1c3d382e33b8e0b08253c6632c867e8a8f151c6da858c9e2704746d34f0587920e3a780c21f01f90126024804d091a041416445ab8b5607ba766c69b1d992e8e5d182c8882f135c20b4ef189223c4a6ffc4911bfd0e8e24d83a29543124c5504e7b823e3dc26e9c5ab1ba513d627a8e7a8da3109436846c182661b023d0c4f50f413bbe22680d49db708ac6cc82249db308545a34ed78036003406a4ed18a961b2a334c64d0cd13b363468a909d930ab43c04a6b884e29aa1e5c3cb118d3ad615b88ca9d4b0adc46a4ea388923b32738c5ef1d6904c608e81309bff137c229465b8a66196c6ff4e3d88723b221d9c3b308d9030613e80c09c571a1c0594e1b9c36115a39bc7370271034e27080d28cdb0f9c3364df58846186a6f5c75f0a09181e3038de49183194c3ba462d8c5a1a0238bc54f07591bae15582b711b1118638b86ea88bf117c6fa84608f0702ac4c647758c4238f2388c03302dd1bc61558a028cdb02cc05d809108461032320c19f1d45154e0b0815f05d913de019893888db029c2ea8774879b0ec421283cc81270e9451180930a0202aa131c26304ce012c0c7432981ba0ca471543f38a9e153422e43db887e0f82049c3a511821bc424d80930aa6030c06780cd07e613dc256806b199219041ed80930de2154c06780cd07e613dc03584ad1992138c24d846c8c83138c24d860f08db28f4522842708d913de37883f30606024c2a980c309c619b43208cd90e7215fc6ec87890f0613dc18184e30936160425f83831f6e28e2320c6f107e6024c2a980cf09c6126c320466d8de20fcc0498553019e138c24d860f0c8328cc51e842b08db14143ac8dd90c810fce0498553019a033c06186f109360fcc256806b199211b430783db95b63364211857f07b61e242448e1f054a0afc3218625140a109c503446d89c6286451e8a45084e0f9c28287590e660e1c2368e7087e7024c2a980cf01861bc4271866d0e22336439c857f1bb21e243c183f3142a19447a982f709ef0e0c1c6830b0d42321c52143f389c6126c27b85811426045432883f28f07126c15282bf0c861894502858114051c46271849b0f0628cc51e8307085614143ac8dd90e220a9415f861b0c4a2822336c0930aa6033c37884e30936183c3c18a33147a0c1c21585050eb21d746ec87690cda1c4673a83830d420c2c6438a508cdb183c15f82c31f6a37ac4bb45538de23c742a94641860612fc5288c871c220c2c50482bf0705154e049852f0de2024c76b85531f4a138c24d86410a0a1d6c6e58ed10cda3a9450a46419f4a138c24d8ed10e2228bc50a865105f6199c3cf879d0e821da422983c50c8218fc15286250c4228144758a428e23110c27185810b6e1c445094ed1934616044d04e578f521da431f45538aa63e9424d87828aa72bcc7cb84a718723e74768836719563bbc6c785531b6a034426c82f706f60a9415f800500c6163424586811cae063c38f897c9daf3e9424d86090c1e3e5c3c1c4e31432269c51e8f0514651cee03480ba8de3138c24d8093074a1cec3788a231f12289c2c08a21095a01ac3c180c3019a2b6c664842714491cee271849b01260e9427b873b144628447c48a270b0204543288a2107e6030c3c1473b89c63e5c253860914461cec0688a2106ce039421582a51402370e312861a9183230451f4daf990e370c66c40939b5e024c46548eb8d4223aa767c4d7025d3b2e2d78f4b0412085463f4daf829228fc049c135012636ba758c30b05ee0e0a6d7c3a5118e05246d747119f561c447dd879e8b97188432685ca9d4b194417d86668b9738a430d83fb0b95396605b80bb0132010c00e4e39892a3b5a6f5c49f1c71379e2738dd18c1e379a69ec51d003934360618eec85830e6416088b895172a2c2e88435098a131c20c84870cfd22e62128ea4874b0e940a58a3f069222e266cc4e71a1922e61d2814711951e662738de68e53138c30dc49b1e010fe61fc8668874f10fc2fd43a5829602aa1b4c2ab056e230a1b3caf31956033c018810885831cfc16042ff87320b02055c2ff01560d2625584ed0882142218bc69f1d6d0b0624a84e508a504c61828130856b18bc1a48eb08227153c1d3410b895a033c1d28f8515e60e446e840ab85fe22e4460810b01560a9415581131c3d02ae17f806b095a1cec05580c3019a18545268cc909d223cc6868eed0886291c39c861d0c4a0f9c50583871db6286c4bc87290692277418b826f19b102ae17f80ab0f05042e45c88c105fe042c1d182c1054a0aac15a89791d42033451a8615149a0da450583a911e60e641a483671a790b061d182ff0f32030c30a8a4d06d223cc776861b0c4a0b04505479991e60e8c17f8a4d0f32186a45ec6251e31186e2728a3512f20e6430d47999bd628d47658a0a86d328d47bd8a1a8217129c7c1810b0c1228d450588bd093e1894155879911ed0b061a482c11a160da46624cc9876610cc1ed47839992162c3c14deb85823a826e8cd71187123060558a28917322e405588c1145122e605582ff14521cec45c42fd89d20bf46f548f789d2379a460ca4d1cb2295245cc8b9117b1bc450d48b98216129c7c1860914aa282c27482f91ba1042e25384ef01ca042a39dcaf309de129c0678f831eb2) (ReplayFast.packedGroup 6 0x3a7c15a435588520ad406780c315b60b06420883d1d3d0ad61a480e1056a37c47488649058228e452a8a5714a212642718fbb0232160452142c18f1a0ad43248e6b06820d2425a82c106a912d607082b51cd60d046f88f6f1c021e341a48d7301220c2c27184b5093212dc5248a171f7634fc3298ff30f4512de18584b713be3edc506875f8c4e3a0a25ac2b509c61e343248e6b06823dbc70089d51406284c51b862714621a34735830b0b8e1bc47f584b508d11bc62138a2e8c9339ac2568dc106f604a215ac78d069203846b980911cd60c2c15a8a25145228ac32484b71c7e288225bc691093610a425a8d4f0e661cd43ac87ab0a0a12dc7b5464986920ad45148e6b0f3203846b98091056a1e345128349145228b472a864914421bc43998759085230fa378cf6314450ad60708d7301460ad225ac49b0c4212f425a87a2856b1e341a480e11ae60244735830b056a3a3471f86f1148e294c4ee8a35147e18842e383b107ce382a378ce6b06160d243c68e8d022e30e437880e11ae602442488a4b149229043af8a369497137c248811718721e340708d73012218845258a3b146210ac7c24a4b9496275c4ea875f884e3d8c3af8b1294973a0c7f78a2e8de328f45278a4d148a276c31080d286ab0d246b18a4c8583113c5238a5313ba28fc4798a350b8e0b0215ac0e11cd60ad43788a4b0c920d546b18a509497045c5868a328de33bf415a86f101c2295c6dd8a368de339ac3cc84df149638fc51c8a2f1caa109c30786f11b86280a525c78d01c2292c6dd8a30856b3bf43c680e11ae6024473581170772126409584dd09de0ad47f987990a0a1d643ad87331b963fd47c28a431c5e379a7faca491ec629027f9c429085628ea7c2cff30b01379e6f38a14856b13bc1dc8a4f148a28f421482b49dfb0d24070811714aa294c72a8649141628d431282ab0256127c26e84ef147e29341cc86991c513a4627780cf094e3e12746c6950d26294a6ddce550c911e6634b8fb68f1b03847d146e78c1e188477e42b59fe61a642748a4514660ec41f3849f056a294432686211d1a171c4ed878d1b761e8c17c80ab149a2864494834b0dcd1e36185831b1cd624a215ac699062e293458987590eb61d743998dcb0ed21e343cc8e910b82286415a8a089fe713a43078a4514660f9c1d886991fa20a3473580e11ae60c2c048840d0e661cd43ac87ab18fa321c479831702311e6647b879914793a0e63e85c70eb21ccc6ec8e83081522e639c873311713fc601781089fdf1a5418c80d29a2f0e5c30a8d169b6f13842138db69fdb042c6554feb864a171c3298678920f306c62d81951975240e4818323064a241a481c903065e261a7a8c81f0c093c160b0815d05312c5e29d8f048eff158c2cb82451ea11d8e3bf86ed162e144c3b14cb382fe32cc2bd4e1589ce183c70a4fe98d420d4a7f3c04b04a20622686c6251a193f962bf8cd89fc7038409f4f89812624826c2ce171c552fde6a68848811b3614046416980ea086c2a0816893c708245fb43cf9f1228aa023c3cf008e0eda146c60f1251090616d8241051a278a6bec11d05d635f27f0cdb91ee21bf433f4c3b814a30ea7efc0ab13dd3f763108e571f5918ee31d863d0c7234b231dcd390c7634ba722c54104363912237c7331bb21e3423786709ad712642158e431ad62c4a7cac65105f63e5266dcfdd19b60dec6634cdb99b63f761c0837d197536de2e383e708d219d26b7cdb709b21df2209c46f08251e2e2558da880c3038c0308d6e88bf1e2c22f4fdb81da0502460c32511813aa62138b131d521d627ecc1ef066a07c214bc47d052e3f5e028818f009e12327eaca570d3228b2718cd2713d321bc34c889085b30b644fc869913cd0b6634d869713d1059e16c816686bf38c41af4fd38d2e1ca27e8c69907493f3e10f8ad09f9b04040944fc991f61a2c47c4fc7999630940ca8c669ea305fc0018158815b0d04056411f823e04fa21bc4371ea10346253810b01a1358e0678d629583033c5604199833206ac6294fc5800e01f476d4ab78d1a25823d2c15b02ba0b0c0e8443389361e92050c4330141265e71b818b0ad62ada4b4c07d03e501160ec81d3008a0642138c96904de09c44cb4ee78032005c00786c09a7f18847734d3d81c237c204ec66b013a2024403801c9043209441080a913a130ce0ad8d3d0eed2cb666d8c750342067c0ca8d3f165a30cc7e1c02f02e93eee7dd8e6a9f8305ec4bc4a0f941e0abc4be4fbf80fa07aa7ddc697068a3ee63458a549f6f1a6c25c834514553ece08a80dd063e04e27d7c03d1f57007c02a4c2b985608b474d8224985700cc6cc87770456146403e825503e5085e10b8c2a8aef07b42bb81f09f5313fc08b8ea29f3f0334094440f8e6637642074e27857e389a7c2ce6b1e2e0dec6e04a6b9bb21ccc2e38a6b0ce13e0e2d0859d05e53df6007818c9ef706b4722408b80ea022a76cc041047205fa73bc045037e01c21eacc09183a06845f54219822e050a10bc219042e082c73b421784322dfc10b83d48433086410d820f16ed30ae6158ed9168608741ea4ed984263b62615cc13169e08446154f7986c60da46ad4f758c4e0a3a7b8c5a903d93aa627984e11d513d7631386950f453d6e34980929eb3189415783289eab2e841644ee5822e3b92207c411081e))) (q (ReplayFast.packedGroup 6 0x13a43b2890711191d963e48dd08e3b0b44224866f1efe1e54277888c85af1f0424c882d10721fac16b814d0f790c3625284ba85af0c34155862509361a74168801b0a5a0a1c27983910a4a004c0a683dd087e1f0c0c782cd0f660f9c27084270ac233cc2198c5d15b21d643b281a105ae1c723f5cf4709311f2614d8e388f8320b43e0889109323d1c4fe47c19cce1262339c46b0ce513e60708ae6893320b424c8efb088213e416884490f8213b4704878b0f2a1a240b281170fd61f240a387e68fd7024c3ef8f7f0fd51f0616884f9089213b470487950d12222404981170fb9199e0518fe2893320b441c8e31093221fc43e849b01261f6c33388811eda1eb43b0856110ed199e43f839109c6053472a87c110a22bcc31282ab10f62014307861a8933211441a88391c6212642b087590e663d8c048882d0cce278474b89fd829a1f22333c4990ac21d643998f6301221d6c6e584e113fa35cc74b847d1eca194417c86670c1e05343e24a13829a1f324fec14b0fad27860a587e693b3201c0494907894a3d92454c4910b0121261a2838a900335745098d728e5b20046068bfd03f62d22201c4e908860e6424983870e5a1ce4201866108a520be294852d0cbe13b47d4482789fe048c75145cb8c1e138c34b849b0b95204e0e68fc2900b108c7a788789007019c05d4801900208341008c8290032de40fb8b688ff7168473047b5968a2d941018b8c8f3727ec1878a728e4f1c9c31b8639197e30741068b8a8e4f1c9c3cd863d184208345c8479b986e08345d2472799ca18f4662449f96ea2d140fb8b64881b0c1c45443cd87620e641f383cd1c6a1032178c34105e238744ee447389e60b061d8844307321d1423987270e6a0b02178c0a9068222fc1a2834113c212741a082f10616138c313868d0c9a3a743d187ad08461d845f389d90ac2275a241c6970d1a27f2178c33d06822742156c68b0dcd0a3e4078429102505860b0828f06822652147c161051209844ca428385e207bc293828284c313fc0518e5b1b0e19ac11984d3024211f42458fd70a4215b40f882668467028c72d8d8704c209a4090879a82c3058424f8963051208bc0bd828f105e0ab411982cb18b508ce119832b0d4226b2119c963051e0a240b0822f105e05ec3978c75063a0cac11989bd05eb0c0c79942338e5e31d41178ee908123efc623823318a50a3e4b1849f06160d1419b82f5051e0ab615688ae85eb1cbc45889bd01b63b2416ac7010f523a72147c345135a0c2c4b1817b093e1cbc3138e3b0f521c0414780db115d058624f89630e5e1ed406d82ad1006189458687fb02f605841858345066e0a3c4028f151001058658687fb12c6127c3da82ad02be056c0ae81610e5e0bd440082d5104d0bd658687fb12c6127c3da82ad02be05740b0812305ea120c2a98659070230c440242d585aa0c744248381120d2c360af815d01460d0413042d582f60c746318c57188e31d416a837b18e5120e241815d12c61cbc72d8e87066e1fec402832b165923060d48c52893f14bc4b18f6f01c219ac4ca8b0d135626745b6872f1342127c4608d3d13592db62bc89a0962f0abc2194b0d855e26aa550c32b01a52a2e00b88ae94970adc4d54a39832e32fa368c6210ca61b42518c69f1515284e051835a94070d5c47348bd892a183c45e49d59cce2682160c3cd00a60b02419c62706561b42397c8071065191639786449393317c5e582431925270e1ba8cb880b3124c1cc842507620162318c0db1d910a762918631050a0a7245dc023162d22e662f81ad1891212e6258bc30486320241ec9a9107a22ba424c17b063a311416a8c64904f05ec413483d8292242a41dc3031e8520de1a0883a906726ac34b89a8881305140a1848b09b21022417c18b1e760624292800507c5209e18e8c54904310c4757480985f22672403c6891c111e363c6842913911e364e18427137d1bc60a388ba807b00f41e480551de6143a347c5b711951a062af81a50082090c659466d94521a3c52a4649834e157c1e4853f19da055a2b3c55f196512f60188eb8896f237c2df43a999560ea225ac1291dbe0e04340441391722a82207c0a911a10d566df858c85830ec433642b580d202ca078c343077d02a61a482b5002e21144218e9e813b1a645294017813a005c71780a9056a033c06184b5105620f441382f90ca23d4c423409d802e395405484b7056a033c0618841105a212441284910c4a0aac7754017802e0272054c01701c237c404ec2b5109a212c74f401781520d5415a80c9019a0d240708d7305821244078815d002e056c415882f1c3e01ac04e8f6f054a031c41388470fde3eec2b388c081e30d5415a80f110623a7a078c0a90cde12b415a80e109fe01ac74f8b6d0a5a20b466e8e0101e102a63c683550152108c21386f110663d3c25a434b897a104a054c6950f1a0d5415a80c9019a03846b980911cd60b046fd8759081e171c054880710123e9c4ea42c1856a033c16040a98d2a37ec3ac8dd906c60c2c7bb834b104202a471d88288153137c248866f0c9202a432988268f1b0ad43c6883686ab0ad43c68355106f20e441b8e9e86ab12dc1aa47998d1a1a6c51644b78f3239aa1aac4e318fa03846b980910eb21ccc7b18355096d19261178f77015220844258f5d105512de4198849096b) (q (ReplayFast.packedGroup 6 0x7ac00780071bbe038414a42bb868208ca143c02903260c1c0b341a5834a0a1c6b381b7036a2c0a143c1a515fe31240dc8c5e834b0694143819f03422c72143c1a5161e069c65f41a5833a06940d18b14836306c414383d5033a069460841b1857622e40d481b1189d0aee5f58be9036e2fc2143c195033628e20b4c15f000e006403e83e282cf05c40b78519000e07c2090cfbf03d604840a140218a820082014c3070052041e0518fbe80530864183836305e20d0419e837b06fa0b4c0f68fbf03d61bf428c8527000e005414380291b220aea014c029020e083c10d8b571702092c5984107820e3144673824b1789041e1068b5f04762e9a014c72f02d200a4675823b1aa100a62a0810717c233bc5e3802902cd05a60b48bd8820f08ec08342bb85760b5c160872f17ea08ec61e42d797d230541258bb08583085459f823b16a10aee6098bf304722ed214ac0b71cbe02ca0b4c02918f62d840b48bba851f09646a1428b81da1802083c1950a82041c59e8b8f170e00a414580f91aaa1c1415d4107832a391436f86f504f5036e19b80a51e59016634b868b1129005e00b805901b60c0c006801b1e2604a202cc10701b63cc441c8ac10c32002c2a48d4d051e223444387f510fa13a42bc8058851f036c5608f31020e186400585490746353415f82a5100a1a5c375875d0ed2190c3128621097e2162083cd1301b5005e00b8f31020e0a3c4ec886e851f005c7e88f30820f3cc46938093002d036e1608828802f3cc406d82c1020e1efc250801710c61f5c08b84ed1f52192c147885b056e0a543be84a3109e1a6443086251dd6139c3078e3901863b7214ac2c1020e1f5c00b882f10c50a3e3eb82c1002e041c43184ed022e13fc2248748820f041c00b88448283183c3b6410781b61f5c2518123001a006c2768d7481b71f5c27f80e101b6041c0a084ab0bc9050608387d701b63dbc070801709fe3cc443788950d26371c716885715ce0c2c155848f094e1b9c44641078fae38bc06dc7d7002e0b04431831709da149407084ff0956337429686330a12045c07084ff095633740a0813f052a02c474a40178fae13fc160801701b63dbc083885d095a045c16b41078582036c7b7828f0772038427f8f3110720e4408b8e0115e637c430c82d710c2137c083428f8b96036e3618f31058220e4147845710ba036c700884f0c4a0ec4656880a8763138c741843d10c9036e41c828f0582115c42e842907621efc3618f31093613cc43084431bf61d641ec862501b61d1222bcdf708fa3d9419b8dc71746380a147cf31051e241c6a6428f920e0a3c79888390606115c3e287c3084e3e6c56d44579c021b0c798883908ae215431282b109c61ecc30d4457851e3cc41818e010d8620e426f849b1f36115c2bf87890eb612c42b08852851f1b0c79882c110721efc14784e31c02213c31282b10c36109c42f43d99c02213a147c2c11e620a3c3078860851f18241c8830c802f1f5c160801710b6126438e40178d863cc441c83d9002e0a3c43a862109c63d9423e84a510ce3a0c7c0880c8bcb371c573428f9cb6005c7b284a508fa0f64277839115e6284c7d4864b0d863cc424d88390c42138c2f2828f1cca1e8a2f2ce831fde21da00bc3d90a021a9c33b87931e621884296851d0c2220e400b85e51cb620522f2cfef1109005e3618f310c1e17940a68e5b002e1eda3c9cf310cee14b428e86110a020f6435386c310d6183c2f28e5b101919de1ec884c8bcb20e42948525045e171c2ee8d5289bb171c18c86768823183c43d43d982461b0c1c88393069e196441384dd1c0e050c23e848b01223a1c6f685c10bd217941ec8f310936104443c8dea8e531ca46f64411907221e47108411076221da3b2ce870e53122c703446b88d61f6238ec14d0f7d19c63db8f47101d11be19a8e0288d705343d8446989c20f9c234846f0ce21d6423585048dab20441cc880e8cd737646ca42c185823cc221ec3910a5a1474350843b087a3d5a27cc62109f1172e070866a89f3126c32986911f61041e00985250322003428e82c3020e16343bb871f0fe61fe43f688230d223a0a22cc2bf11d50b5e16b83451cd10b5e6f184f885830b5c70e8845058211640a487ba8b0302ac44342c188b20b5c41c82c1057e1862160c5cb07222bcc5fb849b07222bcc7a382c110aa214c42884df0d2e1602160c62501ba13cc4208835058220c22e5c5ff108911663eb82d7107212643b28e01022e13fc168844908b2172c3ca84ef0e39172e7008df1068a1a8423e838b1eca2e8a22cc6d51c02045c27f82d108921e5432884dd09de11643c982f107060e2415286890e52172c42b888d06421b9a2e5c7bd064221542e588528f7b188437387a30f67109c44247938ca21e4c44a86970e511e4e310868b1fd60c943d487ad0ed21d843c988571b6e214a3c9c459106a15843e3879311191ca642c88950f9a222c44786250562109c30787288ecb0b5c08b84ff05a2112427687498ab21e5238ec2f717ee209442287bb0c4a0ac43a446eb962637ec442449981521f5a16bc7c1093220b441c82d70dd63d1c24d869d029a052c3e187b10ac239543ac8f870f991bae16b87c1093220b43f58e670f8e221c0a387e509fe045c72a871d11290b5e3e08499105a0b5c7a38e6710ae1bac312888713d2) (ReplayFast.packedGroup 6 0x1e6e27388bc84c33ddc130431986321e6a428c6991ba112de2a684b6909f0adc44e47358e6a2102155c2ab123921061f388408bb33834738442187260e5421045d78bb2175a426c5ed0175211600b8439043921062128e7c854f2104153417b93de297c0bd898c88c71694231484185520acc4c143cd892610941e64839802e1a1a41ac3991a491376188831b127d104e4ee8a470b8e104a18cc319062227921a5c3190b8e13741a5867481c7038c02d810e906324d41cc8936823f02cc6b680650c3e37cc08f435186a23f6a417c58b074d20b61cc894c9053088416948278352335a124cbc304923202209ca47146a104c51f42a791b20a9c45548259f82282a40ec195184d206e256806b1991107621c841c903337147d645878b7a161c2fd4815805e0892133c0a71b02099a408c62715411c9605d85ef045919e608a8653064e19e2316c61511e634e2305c7250c590cc63058330832f065c0d844218842005a279c08309e505166e381448f6b06c40d28749805e3662121c9c904862ef46208d9318fd090e3a48bc1048631223a4c231046a2eda108c749192a1ed41008c1e84170844408820b041a2e72408cbff19a908466168c1704222d4a407c1f7194520364bc897b0d2225f2405c97912e210ac4b948058f5e1cb23fcc2c31d411fce79d8f1f0165190611c8d590c811fb601f855f1dfd1bae29c86370dd500f6650823f177d008e011803c831b0e540c647eb898a132404247d99b3609e23e7cb09194207e62a48c42835f2bb45cd854916b506a60d48ca504222dca0d4c1fb03f22e7a0cbc1af03522b2c0cb8cc7032a318a0cbc197118106be6118c19036a067457d8acb17e906a60d78b2103522c620d7c1af1d7910666c484191e46335a20ccf0d03f2306210ec393072a106400b42138f9e08745ba82131719087610e821119811f3e65c8b89042a34023e6c393072a005c21c841a89332604498893d0642257a20dc41915aa175424c841a8f9301f405b478d8f1a27344e3842b138106361c9818d002d1b363668c01041608445aa46cd973e30bc1068cd68c031804366891b064a257a368c9f5155e2ac45378a9f15521b4454b4207840e06840cf8af0840f2ba40dc8b5c834f2bac5ab81a716f9081610287c90f9a07ec10347cd8f92327c1088b6e8f93084c10a81fd16cd1f1e11c8c428f8b2294142c979029224020c6c439083500560f581ed001e00542908527031a0a1414c47c3805e03f2300c6cd127917967828c3b002e1452150c601054202fc67d420382de1c4439b413f8bca080a040c1eb1f7e020409f47c197b6085459b464599162dc410a8cae82ef07b40f5851902ed18ce07e862f8c6618ba22ec64508b91efe0fb820d16e51db660c8c8d04022e12101c76d0406086c4f142039686080c5b147bd96a607ec60245698ad216323dbcb55183207ec60347b3997634241078c1a8f6300bc0b7427f850209fc293801503e115be06381d885e72afc107820d17550bb62b78f34853b0bb46d182f2851700cc73c851b0eed051679380ed028a0a2c14e8d96898f240c47f42a3898e0a8a3d7c7af12ca259c190896a8f5f1ebc192831d13091ebe4bf832b130d1cde03181088cf3106420d85c101221cdc33c47958a2a1e4e08b8e50862b0c547ae476d8bca304c644820116fd1d263da820904362fe23a2c53f004e0e3a2b8c1a7048a007c2b8465589ee04a2111c55104461b2a113c22717be1cba2ecc6550cae1764092471d96761c7448e47258caa195c6f281248e3b0c7c19189d08e2f351468583811a351c3e0728f1c8e0b08943a1872e8dd701042af823919651b9e0f08c7282eb00cc0ba46d59622069c66745918b2210042dc46938342190233bc29304b63cea338c56d04ba0642325c2371e49190e39286bd011d19062af8ed88c7f00c438b419b8a7a066c2af857c8007015400180868a9308ec32045258a9214947668a8c89a726ac30789a688ef05340a58a8b121511d626984c3025d10b623a847685df0e3c177842c840f07e45cc4205840a18fc5b1820716ed18fe10e8209190108165bf8c89040a3342319cecb1e9607ec64a462f9d9633022f2c5e5041a08540fd8c028bcb17945a781f716dd17960fe820f168116ae22389408a931a2c7ea45418d362a62292ce8d1fa913d64798a5289e70bac44144ab96722dea24fc49f095630240fd8bf8895708341008c7e885f005c21c842e88af138c255442f88ae207400b8393072a10642e0842f103213cc271868d103612ae24d8ddb095513ce2178819002e0e541c9841b014a1f3c0a486710856204217fc60f05fd10be00b8393072a10d420c85c11462207428e816510362054310868b0956125430784e70f4e1ea42bf876908a618fc2ba842f0da90a5e24582968763139c1d84409868a1022050c62f1fc1017e02f80a0899f08347bd44b189c222a2255c68b1d01105e0178e7687df133c20b408381060fba24cc0830b55115e7a4801688933d3400b443d84a2365c2908e6087b31a2c27a411b8b4e046a1eac4951c350ec624a8e2885af1a2c38742c180da1eba15dc4ef07590a561ad82f106c1091e12f824684673aec6784029860e00a41bd8169046607aa143c287052a303c0d08c34852b066c0ca8ce0850f31dc62681ad17dd00a60148193060e0a1c0d881070576))))) (q (q (q (ReplayFast.packedGroup 6 0x30bc3668d2f004a0a542654089806a335c5cf808905ce00bc0be823f83ea03f20bec02f02fa34a42f18d3705ea1ad435d86ed0df605ec2a88dad047e329413a821f032605ca17ac02704e336740bd417d804e05f413886b90d6a1c8c37682f51a5e14ec1e2838e85eb177c7e78d37194a01dc32542e781122e7c013803519ae1b3414a8c2f0056132c0c981951a5e31cc2a2856b0b190a5637186bb1b3a2f5c13880b11a5109c60be808e81132e7c013803519ae015c69982150a7e10041388d29016210e40478bd70d721af403a87230d5602241d085910b7237ec2c987590e66102c51d4271973e34cc200853f19ae0854013803500ae140414a808f1a6e1ae43708723099e0f14697856510262e7c66b8d33042a30bc116802b0f1a064c0ca85d51e6a31ca01ac2c11a4a09c45938cd7058234946c78c2f03561b341c88b9f003e2b7c5718d33045a008437186bb1b3a021c5eb807300ee32940948ebf02be00d427780cb0d0e0442160cf091a522c9c66b8b9f05ce34cc2f685e31a5e0b0469b42e79a52007c10a853f0802023c35c86bd0e461aac45d85911a5e179c69b42c183722aec65285a1003e0f2429d8f210fda1dbc3b98c730dbe1acc2658faf185e2f5c10f8e60854f13147674277878a09da14ac08f0ef23ce213bc3fd0a760222138c11302663ae20bec3ff07fa34cc25e8d2482f702c45eb40eb8a96163202bc057095203ac02b8dc701d6015c17a80eb00ae05ec53e811d151a05f47358dd51c5e0c2c5438a8f09ca19346438dc51c4505f65468a5b11ca0ac443e417b81d602a40a9887c81d703ac13b415391a20aa4505415180da0f742c58470829f124c23940eb80ae0d8c1c484bf1e86335c199814f07120ccc66b838d1e862b7c5718151001613bc7c78d7d194a1b9c075415187f218b20a7c30b00ae1f8c3f08951123605444af89310dce1b6436d84e91d3a329437c87a705ce372c67a8865165217f42db85b30b621d5413d855b02fa064c0c58c72820f087c6ee40eb93de02ac4fc405782a6045c745815300ae32b405180eb06d6041c5eb8cd7016607240e781c30d9a34bc6c98c72820f32b405180eb06d6045c1a88667058903ae6bb841900df10fc05b405782a635dc08b810700ae03b46b78fa30b92335c037844502f60c64094812f018613bc20986d080df03b46b982711ab9015e0a9810706c6015c164836a80af054c0838363064a03ac08b813501e637540a786d70dc2335c1b58295032601bc0348ebf164e349402b8783079209b4697802b039630ba14ace6b04e309c4615812881d711246bb8e9704320a545978cd701d6205c3608ebf0ce10a561b182a6820f35dc08380ed1c0235bc7d18d5d1ae6279c5478a7d10da21bc5348a8306161b0432985c70cea2a1c69b87a709ca0a3c6e58ca5075208ac2d78668820f35dc16085c9064a0e2466b82950dce03ac652815f020e25a46bd86c10252393476182cd8a323aca160cd770582397420c84450ea10b066bb8d73081211f424489e70832296c160876b13110a9e15382cc8ce31e0c69240eb97ae03ac6b9406f8772064c079806f00ae2c9a075c0eb047e08e469b867118e51e0e4f789eb073227d23b5c1891c911d4652d89e71e7639244c445a98b5225a2383c0a3016d015e02b814e883329f4436886f14ee1b0475f8834864b0d6c68e831908320c944f3417b91262a943608ebf02f6349220cca7314ca0c744fd415382a61062166c2cd1a0d180655280ab1569106670482768753279c0ee899e84ef21d4495417b95620e6454d41539c1205ec3008707110a2b74570838d07120cec13b8aa5018e2a8c7d687a90e020cec52f830b054a335c0a9888301b2263456481a11ee909de08a80ab156a298c3298e3b09d21e9c3a583e507ce1074555415399ae08bc1b180f31f3e054c36c86f904ee09e40fa83a902de31cc12784188e0f25740bd895f12a224f43008cd7045e0d8c1c4830b08ca1e9c6e581510db2390c56646019256180468e836119ae0e3415f8293057a21ec63983a9132518b63c1897a87f3335c1d487f318e50ea60d08195033e34bc4288c2e82f7382456e8ae10752221408a88d70712335c1c6830b068605ec4fc8aa30dce13a432882df0e1a1c1c3a8879707f22e7a0bdc0ab13de1b9c0638ca502f61dac63943a98752228c4ae88d712620ac45d08d06875314bc7cf8cab075234943168886911b02ac51f488795462abc1cc8a98905b254c416895a906320c449d4835906a2a1a442ca6d015629c2441c8ed015623e243ec2c91a0d21ee0558aa514da23b44f7865308ca045406c87a70f5a1c2436982df027208d466b46e7846208d411b86e690f316846e98db103e521d60498a5290cb13a4334424197c609042288d3a848332bc67b8d41048231e2431c0bb0bde085a42fc19f17e9118e3bd846302dd21761958e9c90b7392c17f47818f521c043c048578602215a192c3250656296242cc3370705215e199838290a3204c5934849843633aa373cd370dce2f5a1edc06b07b5172600b8597814a0632230c597007e158c122817f82fe11842e44469884e11a23a2c28d1259115e350884886831a5c22b426186820982240c4e710a10ab624a82ac852f120414b44cf88021d12265c53d099d0fbe26583ee90ab173c2e685d1002e14ca429c1931659) (q (ReplayFast.packedGroup 6 0x68c1134037803e000c03c85d3006e0e3425f808702520a3c6b280b31dce04042334037803e01e42e785cd0ba600dc0ad800302d6382416c81cb0e5e08ac02483a700ae09bc044802f1e6a04a427b80eb1fda0f3c63881a11a5903ae038800f00223c4c0f94089816638241478db9058e00f41bb819a8093000c00f803700f205ac70485d305b2072c397822b0b9e056c2a580eb02360ee42778e99035201ac79a8049020e0dcc0cd819d16b631b40448c66835306a400f41cb84da09ac0cd416b8ba2005c2e785cd0ba6056c704882f010e0084017806900ba193c1db81290d8204bc25784c3017a05ac23381ee817b174400b85cd09fa056c706848d017a369a010c5cd0ba2174c0d485fb004202ca024c5d1002e056c305811b09de174400b82c90c2a0a443034021802e13f40ad828f15aa01f401081291b7218143b2816b03ae130c0578e0d009106a62f380ba8237174400b85cf0ba613f442a8def0c16112c279811a80f300dc00f80030352072c1c480790bf610e404381590b4e095c0db41ab83562efc1188bb8839706a401b815b003e043c2fd8439071a0e2400b800b057a1b0427786c91ee606e61b081df1f1e1b2c29581b78a2e17720dac39d070906ae11a87c68353000c704852481d7159407541a384ae0e220c2cbed176630a43758c2c82f7198432a8cd4803f007c01b85f300f2043e0e5838c803f00dc2f9801f0006043c0e5817b1d6e0b3a0bdc54b03963acc00185251c6205ec2a581cb02b6160c6f78a7b058d05ee731817a821f382465c810f0be6152c2fb8cd10a4a38c40c2858d0ad6312c4098b110346015e02b819b9312015c34b898a830b152c0ad858307a237bc33f86290cc2335427b86af0c21043e2f98cd1039a2c442c58d8f199632e40ad85251c62162433f847b0916043c5bb80fb06ea1004471417f8ac605fa0c0c47f09a219fa092c6590cae37bc092818503020d620bdc3550a4905d65cd823b16b5058e0de838c803f007c2f9408f8ae63b1a00fc037102600dc00f807982ea04a200fc58b006e072c1c680370382072c6c78079003e2c6a03cc5f70846110421c8845006e363c0e0854b0006021c0ad812901860dcc2ba85250b1219fc23d8e0d0c52184c25d80790c722a2453f8a850cca29e203cc0791a6a31c4397823b03ce0b6200fcb890426340c6718c59003e1524351808e82b33acc0944107971234040448cfc810f08ac102872e80f32e7410a8d3080ef01dc59181a1160101de0dc819f18d501d62418f3713f5015e34c869b132501565848b25160208c413986f70de61aa4376877e807b00f459181b519fd00f60dc81b7163500ee01e8237046a2f5201bc031000500d612783888063085c116872e804315b42d38415051e07846dc85dc80072e7c01a83b900ae3494010800300620eac69780371e02329403b8cd702c6209c3778d37007609d437b86f30ee21bb40ac85110a2615f201dc23504622f5c63981bf048d00de02b8d250042153c5cf8c2f006e07d41008d7f194900de02b8d2500060eac697853d173e009401a80210c7e13bc018854f07220ee45718cd7035a132c72386e30dca1b7c69b86bb0eae1bd42cd8d9d010e066c2be827517ae01cc03b8c730ab608bc02183ef194a05746b28d710cb5000e02b8d25004201d401b8cd71e0206a45cf80350042015c692854f00ea00dc7808ca500ee2c9c66b81630576056c00f83910772000c69483d11a5e021c35c86b1052a015429c803b1a72116c6c5400380422c9c03a80571a4a00dc74c8cd702c62e7c01a84a50a9e0aec0ad801f07220ee42118003020e1bec3b98d2f07c201e41da86b90a1e362c358845b1f5618ec6cc803f1a0e06f4639416383263662083cb27173e335c02b8d2500ea00dc00f8021006a0ee400186fb00f21ae43588fab007e36640e08c7280f3021c039807704ea3294117810680eb2e7c593801f006a0ee46178cd70d9a06ac03a8c2f02c62e7a001c01f0005008602b8d25006a00841e983ab0bf5008669980571a4a0e4401a83b9173e2c9c00f802102b600dc2ab8e990576335c10a807917ae05ec69483d11a5e06e429b87ed18e6012c6c58f8d00fa08ac2d2417b964e2e7c01a80571a4a34cc0108cd7042a01e45eb8557006e0aec74c815b003e0e441dc83ff011e1ae435887770b4a064c1158fab00fa00ec7c68d8a811b07d42d2407980ae34942ab8037173e007c01a83b91b3a1ae43588faf03261dda010cb27003e0ee4617821b19ae06ac01080758dc6000e35d86b30005015e01a8b9f058209c40178cd705ea34cc11f803505820ee41388b9f19ae0bd4699807507ae34bc211805704ee32940bd853b00ee02341fb84e1004e2b745708d9d046a1ae435a86a90e461bb4349839f02b2192c03c8c731bf6166469b81bf0ada3cd43ac825d0e9e0b7468e42778aa216840bec21f0b7d01d666b8b9f1a5205f40fa882715a234bc2fc827715aa01d45eb417d87fa009c173808f0a2214ec35a8d2f0dda3f3c0be8ca485eb0ee4044427185822e7c0138035077230bc2a18cd70d9a0b9c69483d71a5e132c37186bb04e10b9e01383fd1d82023a046c027011a0e3a14ac1b90ee23c842f18d3682fb01dc6de815918e608bc11a856b0382365c5eb4089804e08542008643099d00d65cf8cd7006a02246928d8f0756) (ReplayFast.packedGroup 6 0x178c05a8f3504a61d243824027804e2bb2011ccd5101e30b200fc023003e001a010cc250042332a011c0770e5e001c001838d004606fc0e387430b4205d42df854d0e4e28aa011c003007e01dc3978193016a17b421f81d91b1e15446bf802300760154021805d0c7a0dcc3ec853b0a1e15ec1e4855d1649010e0218b9280ef00fc0c6800702ba000c2de85bb071a073c292405d9a062e2455d8c8e8087348c55d8c98807f0124001402582c6001a00fc1c30165001e045801f000e17442e980770086009401f8704804b022c01287490005009600f80070ba2174c00185df00ee00940ea870500ba00fe147807d0eca02ba012c0250006022c0368065039203f4001800702ea007c2e885e3043e06a408d8213007d022e00180070113178c05d4025803e000c00385e3004901de00180070093178c05b403f83363332012c0250e0a0e2407580b68057057c1f1835f03460d6a013cb0904022bda00fc0770006149400385e3003e00961c681c90175007e00180070a4a00fc03b801f0bbe075411281d304b20a3c03e800b071213ec17482eb1ed1007e03b8193000600fc0fa852506c6001c2f185df009202d403684bd004a087c0e4818900ea007c13d80890dee1bcc37a87710d6e009c5e98bb917a2157c29d83c50af9009e013808b07fa326c3b18c68803f2f0c6678c81199614ec00f4025804a09ec04486f70dc200ac5f68c290c822eca0acc02f0eed01de001803f0b7a001c2ef880d02b2067201fc003007e1f0c03b404996ee2d6c0248b9680ef1cbc00180070bc61d0c56a80b680ab32740fd8b96807f000c003859b007e15442df403f800e000c2ef81d500ee2032010c1f71931001e01f80030b420084003891700aa087c2de817d030235ec00b821d0686176c2f6847b033a05fc7b28afc82ff1fd434b87f682fb000c01f85a10042001c48b80550b7a057c21081ce80ab15dc1a181ec800f00fc0018055043e008404780071e010156010803f0006015403e81850b7a023a02ac17d0326000c01f80210b42057c210817f00aa16f40e740558e5e16fc5a6854d00aa18dc105417f8a8a05fa0bec00302fa16f4010803f030a10840af85a1039d061671881818b42057c70684b31e323a6a0bec003007e0084047807d00ae06742f680b6811f37741a68db280ab2d3429a854d0416023c02a8c4b19a62f0c020818a80ab08340c24021800600fc13b802100a9023e5bb8b5b0dd62cd2010c02103a6031c29240558042067440640498c822cd2010c003007e00842d0854502f900862928055035a0082012cc0b00922f0c6658025005614340454021800617b402a83ab101a023c0e58fc707fa140c010417586ee270a047cb7716b606545a34077830201dc625404999960ff4666403f80061c142a881df007e0e340e48158807f1c140ad80490006154442281df0cde01540ab819303ae002c059803f0b76023c02686c082af08fc3824055909a000a024c1df06c61c1411381e70bf202c421f8d8f047e064c0ba81b9009209ec02a86f70d5206bc6378ca11a5608c40ab41b9989632046698b11199e06e42b8423f800607e62a8815883cf000c3828551109a07340ac41af957607e2024c04904f21bdc35481af03f61f3a0efc0030e0a15440ad85250cde08fc0c981e7108a09242fc80b1046a00fe12281df0e5e16fc02481fb0b1e00fa124c1930cde15440ad81cd02fe077c2c785bb0e5e012412281fb007f310c650803f161109165cd8b5b16ce118457641df83be312a11fc52500061c142a8815b1c6208d411f42138a06084a11fc7050786000a11ac5bb039f3834151867e8093073c02481fb046905d65bb817516b508d6621823b1941089e0c4826500e9084e53b84251505079e0c4826505b1023e706808e83bf32046698461162105fe706817e839f312c640824519a5072e666881d18d106760ce8c4b17f6333a0ddc293071100ee01d8248807b00f46678cb903762c42011cb11178632e46658ccf0c7a008a0dccccb0792333a0b5c16b03c106d62b68f7d1da906b60e7838c8357294c15888d082ff162433f417582ea35645768549173500fe01f817e835314942e982d88317092c2b341898356212a0c0c6d50342067c591417b82e205bc28c8ef4823729f434b8a7e821f18147af8d64820f175c29240bd8d321502043c18b0312145c002817280932e6c5ad824516cd011e0c4818b001e3d0201bcd691ee21a0a018c18109fa1d9c342847b1c6d0086552868b1545007e65c83850c7a09743408c4a8007007c01b8cd1000605ec018401f806e334400f8003004208bc0438047199e012405e8c4b071a0e9c0e48d8f1622192466540bd837e06f40da4047808e021e2e985248043007c0018021017a00c40838086817b06a402385fb00620e241c6843900160af400b84ef0d9206e2023c10f0061008601b8ad3000606a400f81ad039617ec01881df19aa15541d380870b9e174408d8021099213bc034802f008e12bc05e812883bf198466841cb99a2179c2c58ccd006207345888d8f19960fec1e38a930d2e2a520d6c525000506a60ad815f044d01c6007800700e1068e0f48df2833b06740ca81a1185106765f681ad18d5066e64d823118d105ae6dc828e820f0e340e480b3071203ae19c828e811334845e78d9318cd01e66f98d728093))) (q (ReplayFast.packedGroup 6 0x2bec0ca8b0481372c640cc8c1880eb205476d404d83ce06fc1808131023a0c047d28f8f009a0ccc15f8e25071202fc0fc8da6809b06fc05a8301097e078c7c784ef098613047d280c31b4a0a9416580f31f3e14bc06480ff0202041476d80b315ce07a400e809b009a123477b8e25061607fc03a81fb039619343458a6315462a644198aaa83ff25744af82ad12b1072e30081cb03fd080647c88a3015623b20ffca63055a29820f1c80d03c507ee47d8a65156a2b04312832915623f9437f407593f201d47ef41e38c5a241205ac301037e02d4098c1e3066a207c0988edb0066089205ac0b503cf38047b781e6816b0c0405a83330aa60afc7d28f8f07123d442778e2503d23b5c356827d003a07e601680330e49079e0df82ca816b06fc1658f8f09de130c2608fa501860c046d281bf054a3e7c29780ff020204140648edb017602cc0f48423097e2b9c6e7809b009a123430e80b5141a3ed47e940b5816a20344bd8eed12ed02d60f380b50d1a07e43a2895b12a612c44a641f98d1a1934271832d03961e8c24889f6816b2a744b08ab3154e02d455641f7953a2acc7398aa683cf138c34b86251dda10cc2bc8a3283bf072c19582ad11410756310864d0d16183c7c58e38839f18c419582d4839703743c08e10838f18c419587010f52321a0e2cf1f132d07062778ee4837f3a3c00541bd8d2e2ada0ddc42b187d06e628087910d1a29d20c2c6970d1a299a0a2ca3714ae1d7c5244107985602ca070c33d1e4e0afc78280e10b96041c0c28145021200cc0ec8d5f071506d623d86290a0d06be34b84b8835b0a0c14e41a98b8e11a203bc2b100ed069e1b483ca81173de404541a3895a0f6a0cec2530369066e24282968317081c0d3418983261ed20c2c33d0bc9060639887bc80071a24001417f887e049472c417d88721c4a0abc961129e24cc0ab86250af22c5a0bac1f502c60b4c0b5c2f3157e21245c241638eda1efc3db4157929e10a44ab41218242324209dc5c7049a19d2092c43f1005046e2ea8267083901566b980550431041e6ef85c91c2d001e326868d1f96001a073c11501cd03ae1ab8e891bd1039e1918f9481ab07ec65840b581ba053a057c2c901160842044c2c91ef2084202ec05d119500fe5c2803f19d500de37e803680a7178c37e813e807f100466f403b99de2eb40fd8cb4803f007c704403187ce109420140279032390a011c60f09ce38e414d8622803f1a7c733801f0d4a1a2428082f7088205940118089004e02ac51540238882059400f86a500761a2417b8023061628b40188a2a804f009c01f8948808f024c515401f86921a7c00f86a50076014c34484411b5205942478a43008e13b408b812b0186294452b84e91d4a183c46a878f0d8a3362023c92f0126051c47e403d883e0d7200fc03d003e11043c5892d028e234a012c04711dd007e01d801f0f1602c474b401f8cde00ec21b8d77022e399c01e84ed0d4a014c34482f7004a0c1409584411e0e00b46ab80d5172a36a400f80e708f6024405180b51002236c05786690b5e03ac11480830b5210b2075c1c9082e0a7a057c7970e6637641a58a48804b00ec0118117007a13b435283091b8e009417082c9025600b405789aa817b194c16f40b593e227dc4f683cd13e500f61a486890d4a024c05a82f7109e11046d48165091e1d1476287891b96001c01e8b28816b00ec011830b086e399c17b84411e0e007c0488c871c2a1eac5198a3d0e6a2912057c633093d023e674820d1751008e10c80b10045022e1e58d5a804f009c548408994fe024c4a240879b8a19a203bc6251ca501760a3892480af22747e888d280ab03b41ad4047828e254a021c5e1043900fe0498943128e2514326885b004100f62748a3c8077110405d4031990e19343d38dcb0042289a013c94b01562a02012c3471ef1008e2768d5d08fa1422010c4e71c45007e2768df90a11001e273860f092a3d9a001c007003e000c010802500461d240134025800e007c0108247009600ec36e8f3b004a00fc0188293007a015a01fc0250a4900ee003801f0042000c128803e804b001c00f802100470e3433b83888043001c00f8003004206fc0e1838d004d00860118021003e001c0018025004f1c143fd85bd0a4a05ac0c240258e0a012c3fd8d7b00fa36ac0578439004a071415e81e10bf1009638a862a8047001c0e080030aa2008400f804b004a149471880230bf2009c2df85210b3a29ec0c8402782ba154430585bb004e383409d8f611ce1008e04480028043007c00382510086001c00f825b04be09440ae80030076011c0e281bd0a4a38c434285d708f6121c2a7854d0b7a0f7c39781ff0042008c05e863714f1011e00f800704be096c01d815d0006011c0ec85450bda08740834047800e057400185510a4a38c4305403b800e00ec00f4043837e1c1201dc25b071100d628b805c804f16f42dd815d024a1762010c02703fe0f24010401f8076007c003800300aa00d402180770e0a028402340778aa2021c2df859d14f5015601d8421003e001c0ae8003006a0d4c02180550c16093c3828173000a063c02ec5210b7d015628b8551031e1c14007808e808700ec00380030b7a10840ae8235006b1494003801f006a0e340dd87f2806b001c01a801f02ad00fe0fc87048077007c00380030ada) (q (ReplayFast.packedGroup 6 0x2f9c4e040b987ba162c0368e990add01ae3978e3b0f5a1b4c3d3864d0846189c044849109be110c28084f101ba052408a87a11f661d2c1d7809107ca02e433c878d00d622da0efc089136a26e45f3890d029214bc45841378da6037408a8139080e1d32061c0890922137c39780c3026e183c25881b31bf606840e588b48343188439c857f1b9237643c4879d0341072e211860f0886336422980f507760f620d9c6210eb21d6c3ae8dd91b961da40d0c1b3054a38e209bc0890922137c397864d026e245408b8de3195a26cc4cc862706561e8c741842317ce273a09bc0c302633c3c04440c38342077c09881cb011212443978995026e0cbc06180bf0ff22bd20efc1a1089e022439782a5057e134c25889cb055a0cb44d84131834211bc09881cb889e022439789cb09a612c2098c08909221cbc09b860f018612c43fc89b70262258a0d9c64d190e3ac401041a18152022439789110962183c48a41378c1e188424884df088613c47788daf07aa2b6c09b83c10e7102264d480891c3a267a044c9a901120684220878b0de106860448915014e26a2044c0891352032e276801f0c0902264d480890c1e068439789d50196290c4de82ff1c9623da065c99d06220be406541a193521a7c4d48317115e06844d4899f062e007c39783971496134c30a8d171a720b246dc8808834326a439785591356242c05589a2833f183c771419589c60fd20abc5d10d4d032e70a8089934e022406541459aee1b02065c9a70e5e20fc049890a811313ac04440af803e3e72053c4ed0113007c6f04071811202ba037c32f05ad019e2d2845c809b01bc0268067060e0e347d286890d423694053839b1c0235dc03880170d823a7c0fc40a7860e01341c6868900ce01bc0c34067860e01341c1830b1f4a030c6d2838d0d421a2403384e3014e0e6c7008d7705e2005c36086c70196041c6d781451419041e5048a45102228f2065cf1114a1029e2718307009a0e0c1858fa5018636941c686a10d12019c053849d029224bc3eb892d0c9a36bc31087a3019624a2053c15709c60c1c026838306163e940618da5071a1a8434480a700ce235446987bb113a041c462849b0c423e4c065cee70196072a0abc307009a0e0c1858fa501860e3435080a71f1e01c478584ef020e05244978daf1251041e46a8daf119d029e033804d0ff201a43d28307071a186439d82b50be217bc0eb87f1009601f46e7406780de013403380a7060e0e346568689030d029e0378067009a0c1c1c68fa508de32b4562838303661a241538c2b020e00b4185841d016e108c21f80a71e16126c2718ae50eb2376464387c502ae040e0a488d4814f3e9418380c9014d038e07282a1053101be026840c80cf01340378307071a1a24033818680e30c040f9406f809a038c08183071f4a0e0c033819510ae30ac037807080cf0c1c6d2804d07063e9419b85c900cd06563f9804d060e0e0c1c6868906c23e3c27787c50c2a3c2c0f38195051a3ed46e6814903be23520cacc61198a06540cf81a118422c7c4098d10820701343508e7481c70c1c02681b30706040c7d28619019e369474f836103fe038a081c04d070606cc19981031f4a033c61584e3016e108c5288a19149e13e44ed410381ca01341c1833306160e3434481b30a5e3e9430c8da50186041c6158dfd020602dc26084c3084617bc1768dfb1c9a1d641458dd9053e1874720844f15b607da071c04d07060c2c1c686890366138c7d28f9f0c3203246d287f31db607a46e78e1701c602ec24784230be214140d28759131e3e844c841ff809a0e0c0d9836106160e343448fa51f3e18640648da50fe63b6c0f48e170176108c2f88dfb034a1d646ec897d1d3a25b20f9c04d10b1071624e8ae480cf3a7c6bb86c108ce041c5ca8c2b00ce01e2038c071020d05660e281b0814f01341c182b503fe02ca03ac0a7107101c6038807503e6168428c8159045907fe6d28edb03ca095412b84211c2d06ce02681b283f724b45068e1114ad07e652988f31436282c4688ee314a9079e15c82af1185061e0fd8a52825f2474157892c81df183c16b40bf8c42183c72b8c86809b0c1c02680bf0e42002a05fc1e7009b031c0268e1d017e1f12026c3071b4a3e9402682c31f3e032408080ef1db602cc05d8389051e3f142f788451b0a07cc1668e4c81df3e94183804d0202041a05fcfa501860c1c70e8193009a0a940ff82bf0f0e03bc09780bf0e8a24bc4948ef9125904be70e81f9025e08040c3868907120c2c5268a53055a29520c3c601064e2934156818684033f24100412f82922354193820681df0c1c23a8da51f4a013427781331dce032c0978edb099a135c26c80ef1c9a21e419d841d0712005c2f78e58840f233c15688d283f307e40a488c483ff064c0ff82ca817f25744af80bf12b107e605a81f883ff0c1c6d28fa5032601347cf80c902023b6c05980bb020e3f147f3828f071221142f88d850e3e0b340f941fb911a24aa0fcca71127a02ac53641e79c0202a416541879e06294a077c0cb057a1ba449c8eb318660a2c25d851901de11ec0f9833b030d072e30f8f08837f189c0a74199914a0afc4b6414192fe0afc45341318af23f72082cfb914a502d63c88a70813702d404d819910bd03fe24a8140817f18843458eec809b237402640b58136) (ReplayFast.packedGroup 6 0x17cc2fa868906fa061c211812f0f5a1d846fd8c3f146504be0fd812f194e1ecc3a28fbd063e3ed2097c193025e283c1578fad13fd0046006819301722b1c56b8005001e00446c240df809a064c10181b101be12b40c080f11c9e17fc0108189027e15142df41898326080c0d884ad1c9e07c403e8189016d037e0268193040606c456180b90bfe14bc0c080f101be06262f88105032d037e0068e4f009a008405b80bb0132018c6c281f1089a037c09f85450ad1060602681930406393c0f681810a8a005c2c64181809a04fc010417382c217fc026802106660cec0ba833f020905861be804d00421d0c10b85a10bde1f247ec415f8e3e066c123815d806a17ca0acc19302b1056e00f84f4808b00d40224157803e04120aac0690e7617b40ec4105835e0412087c1550c8a043c22887c082ab07f410484aa81ab0134010816701aa2eaa09bc04d00420c0c00f8eab0ff225c44bc89731ad625ba099c49b11a5023e099821b011d04ce5d4820f170504c61118ff101f9043e6428b6a821706043a38c16818700346bb8ddf1f1902fe1148020817302e441580bf0186052c3e940c3817e02a40a687b8817f210c05f831701861ee40a380a70fa5030e05c882a817f02e44158843017e029c05c87d31eb6211a05fc0b91086029c3f48873028e1f2c75b86890126225a05cc079017e0e040ad815d017217ac0e981890fdd02fe0ad8079003e210c026802102be147c0b140b9809a00840af815b027d02060268743004101e6026802102be056c3a1404f801a0644007804b00f100a602681ed00520204290804f032101be6c08f71018607aa02cc14d1139010e006815f0ea5006e1e1806a80330c140104017809a00d2009c1d71da20742006c013001a010c00b839115e63d94251847d1f4604c2009c019001a010c251801302150066021839115e61eec0218f6508fa052400b8fa30fad004e0218f6508fa13bc294852d038237c432f8fa8801b1a2400685290a5a006c29880190a3a004c03780bf1c62016402680b8817f128c021406f80de0134344800d0a5214b400d8531003214740098e0911221a3405c889880df010c2518e308087005c0378e9300de005c05f8435008502fe05f801700de10d410e85d5003e13b4087822a817f01bc00f851d002e0e5429483930b7e10d420d806a80df005c1ca806f1c6202fc099887110d621a430784b110ce055441086a70b8204da099c133002e055c7e885970fb9055e422813300de005c2e081570ba23f4409b860f0b921f7a09bc0bf00de38c4296851d0c22005c1c88d49026e352c1a084311dc104de1c8806f1c6214b428e86111a920ff45d74133817e005c0c680a513c102fe0378e31017d01be099806f017f1724085406f826611241c9801708da172421788450b8201343e68439004214a428e85bf02c201bc4448a3d11161f7443b849b0c1e06841a0832f1bfe0f1405f406f89c6013401083910b6e01bc2158d6b026e1cf4181886082c31f34296851d0c220e4400683dd02e62fdc59541378856351a037c87f11021f6c208806e82671b0c09940b990aa16fc48b8f3f017104ce00b83950726224471e80588263042c098809308d504c67a287e6821722442c087e4807f00fc1198a3c81bb0cdc40f40b9809a0084006851d1b2204fa044c217004101ae102822b0041000e1b78002804301ac04485010e5e26b43fe87ff017226ac4cf8021107a22bc72a83450f0a266c3ca81610c4a0ac427184d300ca37d405d40218152242c05c899f00d626b427e87fd0e5e037417b8303133a00844d3844709de033c7cb84a71c4e06d47f687f91b6a266c39b89631fae0c7c1c0837b10a50086328808909c626ac39784430c1e00843cb879f070e1d843a08dfb1bfe0fc44d140dd8172267c03589ad01ba12fc4ce40dd8ffa036c4d3844309a602a448580891356126c3978651022a268c2588ea9134204c44d240db82663fb2061c5ab08cd02b608b80ad002e20da035c9ab0186022427180b9133e01ac1818cad133a265427c89a30846109c5f389a480d701ac4d38ee709de045c6bb812d0b921ff47c640c38112140441e80b9133e01ac4d38ac11c4e030c4d780b9133e01ac4d380cf15e61cbc3fc89631b061ff406787f91f2e129c277810b1fda0d9c22f813307020dec2a38370818701ac4d380b9133e3a4448540b988ee0222035c08900d6267c05c814d115d02e6054890b00d6267c0a5808880d7030c4d0806b0e1e02e40448149115d02e60358e01121501ae227872f00d60c0c4cd80b90eb237647088e9d06160e0c0d9800b02c2245205cc06b01860224280872f1bf603740a480b9121e036c3c640b99336022406e814900d60c0c248844f017204dc19b8bdd02c104de044872f122224242b083b3122502e6227872f039e02e206ec06b018603747b781370a5e243a09bc99b065a030c39780891bf6124426f8137137e271430781a109b60b5a09bc52f01b904c67cf881a81bb030c035899b0e5e0224248844f116622d42b088b70766036c456889b10ba1ea409887011eb202e605c896280d7266c03586270186022424884df089e110c278872f133a38ec19087ad1e5e04dc485816101722682035c0c30112124426f872f00d614143ac8dd91c7626d421f81de80d7108c061844f03be01ac48581610172)))) (q (q (ReplayFast.packedGroup 6 0x2e400684ef022e04ac061813d1aee016c09a839b0f2630e423e848b01da04c4000808509fe16ac21f804d019a00ac06780b30cf619f45ca80610be5000621f80b900b601cc27784d501060fb409b8067009a02cc5ca8193025e008405f8e0f039a105c04582430082000463f8b751982165465e400184ea1bcc37a86bf0d6e0002020cbc9179a2ccc2ca8bbc8003025400080411b3a2d62097c193009a007c2f185ef1ce20d6c13281c30116149468a8c970dde331a033c067025e04fa09bc4ef06060064097806700e104c605c800d09de045c09580c3027a02da097c3f3018903d62d5808505c603d2094c01f0cd9023e00f8153145100860478020803707d400d412183ea057a037c1f500dd01160fa8044823f07d46d0400f83ea003a033c1f500cd01360268020806b07d401a411b83ea0482088c1f50359042e0fa811a806f07d401b402b80560082084c1f502a104062c3802081ff07d43d8401583ea005207ec1f51da103e60fa8176814307d405040f583ea3dc2077ce13004103a60fa8e8481c707d41e140e183ea1b2a004c1f50011037e0fa852a81ab07d46c840cf84420082066c1e5004103260fa8170818b07d42df40bd83ea07ba05ac1f50221026e0fa8308811f0b1405981c9045102060fa80808113283415f88d280ff3c0c0c3407d809a00840638217003705ec00d407b85f62312006c00d0f2901e6006814480d700340bf402b801a00aa034c00d023d018e00683e880c300342c4405b801a3e32029c00d01d1014600686c0809f003428a404b801a14ca00ec00d00390126643870300ed010e5218e1d147e0034026862100861934271868b0942012449281171b0e380405c8a050736275c02582b11476071c19581070eea3a0c4b98195028a1e543c98575145e0544211837d0bf215b4027404b8c1e110c271868b0942013401081b3034207147788dff0396108c06280f901ea0f6407f81d5080a16d417740498292010e00288ca80630ae40ea401389ce03ba007ccc30dfa31fa002c0050586003a002c5ff000a004c007852f0062203415f82a5009a00840218f6f03c625ec41189770c1e202c7e94043815201ac0c34031802600144bb84bf001e02e40098615057e17fc00280f3009a00840318043006225ea021c2fb12dd00c6350860f19e20a9402680211a720dec38b80890c0632dc67c82db03fa1e6c0a04017809a008440681628027129c02680210172118c06d8f97187212dc46f82e5027d003e007801700d1003e006803100b60184007806901723a7c06680cf0192014c002804d0042361405981eb0096004c3888049027d00c60068069003e02e474f80cf00a6001402680211b9e14bc02183eb00fe0ad40184043801a01a405c852f003e3a7c0678053000a0134010804302620554024841d00610126026813100420b4c02881750c2a25ec024872680a30134010837d0d42131c3964043801a01a405c8dcf019a014c026802100860ad403e813f00a21b2a021c00d00d202e4297801f1d3e033406780c900a6001402680210e2204fc02180b7087200c64bc896f120225dc4b8897512e600c46b5406b92de25c44068d6b12e501a6006810900b61cdc034801f00f239ba034c1290ff2001409b806392f21a5c4bd4053860604a418180179f3e0e0c1c6804d02c203f4295820300d6005c15a4051801a146c28b80691d42032473c805108b23ab40c18e7f056a01ac093807a80a3003475080c900d2013400982b51c5639b200bc07d1fb1001600282bf0326013410181730716389c30a802100a617bc00b808f1615005e0268005057e064c10181731c0a008400b838b00a617bc09f81db08461a2417b8e270e1e116407085ff0e8a056c03183a300a21ecc31a81950231018e2718a1d14ae04543298327017a1c3438487610f4e19cc2824053800a0afc0c9804d040605cc70280e31c4e185422c80e1004202dc21e810b0e5a1d140288a1d064e295a028c119064e3ef2024c0351e5100460d883810bf100160c9804d002200147cf816e800b004400b80050bfe0134010804907123f34431404986fe0ce40268021020a1b3200bc193009a080c00b40118606001605c85ff03260134010801100a20dec1c0800500a609fc044810502ea00341c0804d06f6064c01080b50136040402d80631ae238cc0b58043009209a205ac251033a02d42b5815c816b3cf40594089801a182c01b85170a32174c2bb81f1001e063a029c005002201441bd804d1cd602e42ff802101121cb402980b5093203540de4053801a0134010813f07020dec0c9860b0a2e15142a7854d15e6042c0ad850300a6174c13140538326013401087f30e3e0a1c08080531dbe1a0a06ac31f03090226002801100a20e04026816300410016008805106f601341c085ff032600842d2816f07861dec0b88d8d0e221ec457980050a2e3a9c25a818f0316041401f821501a901460c9804d00a202060b3801a80a317fc026802101020e2404481050686014205ac1b90169022602686cd004102060268021042e01342f780810f9236ca028c05105a61d0a028c04d011100460c9804d0406004400bc38d02c20e0a008c0df03261fcc05c8011021202cc06680c900e900460788193009a098406f80510022068c10180b90bfe008402d80631e7a2b3c7f68db5002e) (q (ReplayFast.packedGroup 6 0x3cc00580210d120134003801f020a0d1418181171c02286c0758a0b1eaa277439581ab063a046a005c689003e0414003801f0606286c026800b067e3fa4050838b13ba1cac0638323190609ac4bc400b800e007c00288d101b2286c08a8a53009a282c7aa831f035603c44ee872b01ce1c2c38687010da601dc09c82390496003a003c0070606001c015801d0042002c1a780230071002e003801d004200ac0548e5b0032371c09180b91ac2050c006804f0916025c51380231d0e1ca42f0800b0bd201c405d865d01fd008e003802b003a008400c8dc7145a1e64016401d800e00ac181801594561a5c0494007800e0074004803500290076003801d000a234c0a480090041007634b8007000a00740268023006e3d5435080f101f205d201bc023000e0074026833f006e0e041a980a080471a5c0038005003a01340118e01067e00540a4803707022af41918353117d00de00383bf0039008e34b8007000a00740268f55001203c400a871d022a052445f8e19119500760038005000e008c00a8f0b003a040a011c009000f00ac5088037004200ac05488c714560bdc0118a2d000e00e2011c02b14561a5c05482f71caa28040d38625004600e60008a26806f00ac51586970056011a01ac149000a2312015c035015200ac0a688d2805700d401b802b0152053446a80390002233a01cc0a91caa230c31288c500721a7417b8022806f00ac01d80210152006401c8dc71eaa053472d8dc70152230c45f88d5062609b41a78cba80571a7401b8019007600846e384e3005500ee34e83a4806f053401b80a9006900de310869d09360d8c46280930622168c01087ad0ec200dc05180b708462c4c46540378cde0d8c02a88bf014a00dc466403986c60adc01a81170152022c0768e551f460d4446a88cd117e188401bcfef119500d60a58020806737643298a6b1c76274c7bb8a00805f124424e88ce805b0c0c50084df05ee396c4e9885d0f4e372c33485b7144500ae0a680a905ee230c6ca87a71b961a3c33440298152053446a4021804200ac07280b901a214bc49189290052007c495874509622492015c0151242007c02c892a8053007c306892a8043007c4958021113a00540a689208043007c495860d000a24840148021125d00a6014891d1b2a19343d38dcb05fa2492014c925009a248400f892b123a053444e802900421d64335892e8043007c495892509c20bdc010804d1242006448f869b029a2274014875b1b96188c3048f970e8900a600f892b009a248434d81bb004f14bc491402180420c0c0134021924a16dc490891d003e24ac17b892d0d3a0aac04d80210f36047461c8928804f247c00f892b124a138405c892d09361a5c6b58e4312461e7c3b0850500c63caa00ac027000a007c49580151259009e00f892b000a009c497801d1259009e7f480051eaa03c200ac303123e0074497889d0d2e013448c81dd002a3d5448e871d0562336c3508c9701f220a417940158606247c026891903ba140419f8015054a0efa00ac33f009a009c142826b002a0e0401b8c8c802b0cfc026801518fd009e06383be80431a5c0108f88803b00740088021829a015a00ec6910cde01341818043002e052401388c4802f1a44310889d123e390c3cb879f1bb21d847698465038a2464185810b1e55004646381491241002e2d380bc8013000408b839b09fe013400283031b0e3804004812700de00740108029027e002c2f68545017603140168eef0b3d002e18181171b0e38041cd800509fe0134004806f0002007401080291aee04fc01a8191002217e421f801700160dec5ca8d5d02861cb409087ae802f013409f801f0362011400b4011809a04fc1c085eb0bde074c0084029809a02e4074803301fa013c1be85f28043008409f80df036e0382010c0351af100760028ba308ad00261cd81171b0e01340958021006a00242f0859b08761772004c04d0606380408b8d870052002457c8d77017204ac01d801d024a00040108113006a0644015803900ca130c00f802f002202c42f78d73043210240b1847d06f605644064011809a17e4008837d0d422012017c04d0606380408b8d870052002457c8d77017204ac01d801d024a00040108113006a0644015803900ca3ca2015c04d01c600bc00580bb0bda075a010c04d0606380408b8d870052002457c8d77017204ac01d801d0042131476f8001027e00bc05d86170056146429085ad019206442f383bc805701341818e01022e361c014800915f235dc05c812b007600ac00e403b812e1faa015c04d0606380408b8d8700520e6c09f802f005605b46bb85170322152c0468009000a00045d184570c5e06942ee87af12f617cc1b6837d021e0902015c04d0606380408b8d8700520e6c09f8021025613142618005000235dc05c801f09fe012c06a80c90b0a04940178069001612bc22b862f03ae1b3c0f0813d19521a24015850b13bd00ae583823d01f6056c46588c311aa204446640218606380408b8d8700520e6c02680011aee146c2918527023e064409f808d01aa0324017800b0176185422b81d70bba17c41c582f102ae00fc01d82370476311a004c0090502047c09f40018172003408b8c3909de35dc1cd84ff026a04ac061805b08fa122c076813d026200042d582e3004203d4056809a8043) (ReplayFast.packedGroup 6 0x1e4054839b144e00bc5118a25004a158451680330eb1001e0028003000e28a4515849b012624847bb8e5b0e0e280c47384e314ba28442118a2d06163cba003c0050006110451580930e0e2482002c04d0002001c1c680c7000a002441d801b0d990026000804d01021b32002c001000e0e3400280271c3a0412003ce1d000a013400080b90d121a840038009195a01e41cd8e01003e18547aa8383061607e40058a1f14ae04644dd82fb1a09002e02680050016041c0068a0d14822044524400d808618840698a07003a285a005c8d511a61a3c00988ce8013001c35086891c3a0014026818709c6002c00488d511a6231403d868f010e3eb2005c005009a24b44978017124900263448e1d0292061a003c005001611bc7aa828902fa0a9419a822f0d4200043448e1d0012061c271801505a2013400180b90042010c2db800f02922354466864d001a11a446785c100a2001c323400f8faa1f444978f2b124e18841a08433001e186c2e285c30a720cc2005c01f000200243448e1d00160a247028019004301fc0444019809a0004004801f00163e441998e0505121a843448e1d030e047423a80430b6e01f42f7811f1f06367c062854f004201342db800100360524142892f003224a4773830d017a00a44914021809a000400d82a5003e001446a889d03320034197826b119e2ae45f284ef1dce02d2005c6a100021a2470e8187000a005402680b91eaa3c2c69f838300860c2c2db800b11aa034c009800f119a233c215805100be2322005cd3f0292247449781cf0092003c4808179085604244914009995a3c6c7008117009a3b9419b80dd02d20442001c0030042295c004892d0016294c0118aee8043008c01a803100420432018c009000600c201ac02300120d8c34e809300b1008e004800306c6000405c834901b600d42928187012624a40118924806b0d24004800306c614940c3814b125900c6497800b125500a62158b4a8013000c00080b90152045c03c839b001200d401784e300521a543268031142a285c2138469062a171c01b89fe8063000c1cd80350052193434a8001017201e427180a9005e045c1888031029a23342138db7062a007c1a888c2806f0d4400f4035800600d40538a54806b002400080b900f2002c50d8a4d147e3dfc529400980060d8c05385250152371c7aa83630002000c353836a8007000401e803b006a000c6e38f550011000e77d8003007a00e201ac0031df6294c01e803b11a20adc0008a1b006a0be401f84ef0c2a23cc01b8d04807f000c77d8a53007a00ec46882b7006a000405c8e5500f23c5c5058d0d149900f60018efb013900ee77d8003015200e649583a514a500d646881471255005624e81328007000400a80390012053428080150152000405c8079006a000c017839b119e231446685610eb6372c24088d28073005405480379caa3d5201ac015006302a40a688ca802b00540a58924802b140400080b90296053444e80db002a24a2001c001000500ae00a8001004a1a240158025005b1a5c5154025804a0004350802b871a009e3c38f54804b113c5158615079e024c2588921144239541cd843f01163d5451284271a1d0056012800501520052012c0010296000c054844f00471d142588026802b0054490401f803e22fc00289d301522464011814b13b9008e00f8349117d007e00f89dd004638744e94023803e27740538147123100861b189d8803f007c0a689d2803f007c48c82f1000202a47008f550705007e0a48005117d0076345819e8033139c018400f8d1a0652006c4e703a9002e70480cb014e0d2434484411cce0594005831b0622137444f88311276188415b83b08017002c344800f001a1404344800b015611040b28f7f1251003e2208da908f2059400f8e671d7e002c3378363001e24fc4a6895b105a0be468c8d1f06ba11b44aa400f803e19bc00583490882399c0b28ebf001e13b41b182f9028e23d44748d1f073223c401e8d18801f051c470400d8a0202ac48f400b8692029c492800b147a0c6c0128eb50559002e05380af00b900261a78364800f0474728811d013e026403a805b00a60302000c007003e294c003801f000224ac0048fd1145100060038009003204a4003801f0016029452380a30122002400c86890152234408b877d0eca282c0008a3f149a003451a843f01360404092800f075a0f7200cc01f000e02e4000839b147e29345238019003a35cc10c8e7b01ae03b4505802113ba280c0358a55037e28d2010c009003e001c51480a901da023c505830b05ee09b41bc87191bb2026c00f8007001228a41a78d9514a9007600c8007003e00245148001147e02a417b80a313ba09b400e8a0b011e0c4c1bc871b1b96056c331401d800e007c0048a290146277413680910736291c6e38e5514361cac18c8a550ca604ea00cc007003e0024514839b148e00045268a3f0152234417b80191436002c04880a313ba0c3c0068a35087e02ec036897904de003c159837914161c6472a87331bb20d2c52a400f800e007c4ee8009145225e413788d105120aa41628f3b104a3122006c49709ca0f341cc884101ee1cfc22a400b803e001c1cd8a470002293451f8d73016e035c076843f141628d40a7862514a500260058007003e00240c3400b800e007c0058021081e))) (q (ReplayFast.packedGroup 2 0x3c514800d0012001c00f80050006371c1cd8a01144a2044511400f801204740028003000203bc2768a230b6e05940968a2b1bae289a004c007003e00140018a11001228a42208a231cce3bec0b28a21145a28ac5138f9905fd0026001800514220024006c0471241002e06d80108013001400180010172) (q (ReplayFast.packedGroup 1 0x4513802b144500060018005000e28b477d8a29000202e403c800a800f001c00f8005000619340048441087228a451281a91445002600280030c9a) (ReplayFast.packedGroup 0 0x80050006001c0168a28800f201c000c0050006001c5168efb1452))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22834 : (runProg 6 (evenMask 217) (s22834,get4 s22834 0) p22834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 33] [40] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h70 h72 h78 h88 h90 h102 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s22834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4326,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1101,(R (R Z5588 u26 26) u90 90),Z1101,Z1101⟩,⟨Z1962,Z7418,Z1962,Z1962⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z237 65),Z4620,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1302 u90 90),(R Z5767 u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2234 107),(R Z7569 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3260⟩,⟨⟨Z605,(R (R Z5195 u26 26) u90 90),Z605,Z605⟩,⟨Z1547,Z6797,Z1547,Z1547⟩,⟨Z2435,Z7737,Z2435,Z2435⟩,Z3575⟩,⟨⟨Z969,Z5357,Z969,Z969⟩,⟨Z1664,(R (R Z6979 u70 70) u88 88),Z1664,Z1664⟩,(R Z2654 u56 56),Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4422 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1130,(R (R Z5608 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2048,Z7451,Z2048,Z2048⟩,(R u43 Z3005 43)⟩,⟨⟨(R u72 Z333 72),Z4931,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1411,(R (R Z5825 u102 102) u124 124),Z1411,Z1411⟩,⟨(R u43 Z2252 43),Z7602,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u109 Z659 109),(R (R Z5237 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1585,Z6847,Z1585,Z1585⟩,⟨(R u113 Z2511 113),Z7777,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩,⟨⟨Z996,(R (R Z5434 u26 26) u90 90),Z996,Z996⟩,⟨Z1756,(R Z7014 u70 70),Z1756,Z1756⟩,(R u113 Z2714 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4448 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1159,(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),Z1159,Z1159⟩,⟨(R u120 (R u72 Z2095 72) 120),Z7491,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,Z3074⟩,⟨⟨Z455,Z4968,Z455,Z455⟩,⟨Z1447,Z6229,Z1447,Z1447⟩,⟨(R u109 Z2313 109),(R Z7648 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3412⟩,⟨⟨(R Z773 u80 80),Z5267,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R Z6933 u70 70),Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z7813,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3713⟩,⟨⟨Z1019,Z5474,Z1019,Z1019⟩,⟨Z1843,(R Z7108 u88 88),Z1843,Z1843⟩,Z2787,Z4088⟩⟩,⟨⟨⟨Z176,Z4532,Z176,Z176⟩,⟨(R Z1195 u88 88),Z5693,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2204,Z7529,Z2204,Z2204⟩,(R u62 Z3169 62)⟩,⟨⟨(R u107 Z545 107),(R Z5009 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1494,Z6599,Z1494,Z1494⟩,⟨(R u45 Z2331 45),(R Z7673 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5311 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1624,(R Z6958 u70 70),Z1624,Z1624⟩,(R u49 Z2587 49),Z3762⟩,⟨⟨Z1065,(R (R Z5520 u26 26) u90 90),Z1065,Z1065⟩,⟨Z1888,(R Z7237 u88 88),Z1888,Z1888⟩,(R u120 Z2868 120),Z4233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4372 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5592 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2009,(R Z7424 u88 88),Z2009,Z2009⟩,Z2946⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4640 u102 102) u124 124),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1360,(R Z5776 u124 124),Z1360,Z1360⟩,⟨(R u107 Z2239 107),(R Z7574 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3264⟩,⟨⟨(R Z612 u80 80),Z5208,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6809,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R Z2483 u80 80),Z7744,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3591⟩,⟨⟨Z983,Z5377,Z983,Z983⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6992 u70 70),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,(R u120 Z2667 120),Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4428 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R Z5612 u26 26) u90 90),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2054,Z7456,Z2054,Z2054⟩,(R u107 Z3037 107)⟩,⟨⟨Z340,Z4946,Z340,Z340⟩,⟨Z1419,Z5838,Z1419,Z1419⟩,⟨(R u107 Z2273 107),Z7611,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3322⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z5241 u26 26) u90 90),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1589,Z6860,Z1589,Z1589⟩,⟨(R u113 Z2516 113),Z7786,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3653⟩,⟨⟨Z1000,(R (R Z5438 u26 26) u90 90),Z1000,Z1000⟩,⟨(R Z1779 u102 102),(R Z7032 u70 70),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u113 Z2725 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1164,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1164,Z1164⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7502 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3078⟩,⟨⟨(R u78 Z486 78),(R (R Z4982 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1462 u90 90) u124 124),Z6320,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2317 109),(R Z7652 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3437⟩,⟨⟨(R u16 Z784 16),(R Z5274 u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1611,(R Z6938 u70 70),Z1611,Z1611⟩,⟨(R u113 Z2551 113),Z7832,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩,⟨⟨Z1029,(R Z5483 u102 102),Z1029,Z1029⟩,⟨Z1853,Z7130,Z1853,Z1853⟩,(R Z2809 u56 56),(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4560 u102 102),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1199 u88 88),Z5712,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u43 Z2212 43),Z7533,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u107 Z554 107),(R Z5026 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1506,(R Z6717 u70 70),Z1506,Z1506⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7683 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3501⟩,⟨⟨(R Z908 u26 26),Z5335,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1633 16),(R Z6963 u70 70),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2604 113),Z3767⟩,⟨⟨Z1076,(R Z5548 u124 124),Z1076,Z1076⟩,⟨(R u109 Z1930 109),(R Z7399 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2874 120),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4392 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1109,(R (R Z5598 u26 26) u90 90),Z1109,Z1109⟩,⟨Z2021,(R Z7429 u88 88),Z2021,Z2021⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z300,(R Z4700 u124 124),Z300,Z300⟩,⟨Z1387,(R Z5787 u124 124),Z1387,Z1387⟩,⟨(R u43 Z2243 43),Z7589,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3270⟩,⟨⟨(R Z617 u80 80),(R Z5214 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1576,(R Z6820 u88 88),Z1576,Z1576⟩,⟨(R u49 Z2491 49),Z7761,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3598⟩,⟨⟨Z988,Z5407,Z988,Z988⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6999 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2682 49),Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4436 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1149,(R (R Z5618 u26 26) u90 90),Z1149,Z1149⟩,⟨(R u120 Z2081 120),Z7466,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u72 Z386 72),Z4955,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1423,Z5856,Z1423,Z1423⟩,⟨(R u45 Z2297 45),Z7629,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3353⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z5253,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1593,(R (R Z6889 u70 70) u88 88),Z1593,Z1593⟩,⟨(R u113 Z2520 113),Z7792,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3675⟩,⟨⟨Z1004,(R Z5446 u102 102),Z1004,Z1004⟩,⟨(R u43 Z1789 43),(R Z7070 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u62 Z2742 62),Z4056⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4480,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,(R (R Z5642 u26 26) u90 90),Z1186,Z1186⟩,⟨Z2175,(R Z7508 u88 88),Z2175,Z2175⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z500,(R (R Z4986 u26 26) u90 90),Z500,Z500⟩,⟨Z1466,(R Z6456 u88 88),Z1466,Z1466⟩,⟨(R u109 Z2323 109),(R Z7656 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3464⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z5287 u102 102),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1615,(R Z6943 u70 70),Z1615,Z1615⟩,⟨(R u113 Z2555 113),Z7850,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3735⟩,⟨⟨(R Z1036 u88 88),(R (R Z5509 u26 26) u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1875,Z7139,Z1875,Z1875⟩,(R u120 Z2821 120),(R (R Z4201 u26 26) u90 90)⟩⟩,⟨⟨⟨Z191,(R Z4580 u124 124),Z191,Z191⟩,⟨Z1212,(R Z5744 u124 124),Z1212,Z1212⟩,⟨(R u43 Z2224 43),Z7537,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3232⟩,⟨⟨Z559,(R Z5039 u124 124),Z559,Z559⟩,⟨Z1515,(R Z6726 u70 70),Z1515,Z1515⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7687 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3540⟩,⟨⟨(R Z931 u90 90),(R (R Z5343 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u16 Z1642 16),(R Z6969 u70 70),(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R u113 Z2617 113),Z3795⟩,⟨⟨Z1093,(R (R Z5563 u102 102) u124 124),Z1093,Z1093⟩,⟨Z1944,Z7406,Z1944,Z1944⟩,(R u120 Z2883 120),(R (R Z4264 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4404,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,(R (R Z5602 u26 26) u90 90),Z1113,Z1113⟩,⟨Z2043,(R Z7433 u88 88),Z2043,Z2043⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u72 Z329 72),(R Z4728 u124 124),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1407,(R Z5808 u124 124),Z1407,Z1407⟩,⟨(R u43 Z2247 43),Z7598,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u62 Z3277 62)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5222 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1581,(R Z6828 u88 88),Z1581,Z1581⟩,⟨(R u113 Z2507 113),Z7769,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩,⟨⟨Z992,(R Z5428 u124 124),Z992,Z992⟩,⟨Z1742,(R Z7005 u70 70),Z1742,Z1742⟩,(R u49 Z2699 49),Z3874⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4444 u26 26) u90 90),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1154,(R (R Z5624 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u120 (R u72 Z2085 72) 120),Z7484,(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,Z3065⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4960,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1433,(R Z5984 u88 88),Z1433,Z1433⟩,⟨(R u45 Z2306 45),(R Z7643 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3375⟩,⟨⟨Z750,Z5261,Z750,Z750⟩,⟨Z1602,(R (R Z6905 u70 70) u88 88),Z1602,Z1602⟩,⟨(R u49 Z2524 49),Z7796,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3707⟩,⟨⟨Z1008,Z5457,Z1008,Z1008⟩,⟨Z1837,Z7086,Z1837,Z1837⟩,(R Z2757 u56 56),(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4512,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1190,Z5658,Z1190,Z1190⟩,⟨Z2179,Z7522,Z2179,Z2179⟩,(R u109 Z3147 109)⟩,⟨⟨(R u43 Z519 43),Z4997,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1473,Z6545,Z1473,Z1473⟩,⟨(R u109 Z2327 109),(R Z7665 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3472⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5298,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1619,(R Z6949 u70 70),Z1619,Z1619⟩,Z2574,Z3758⟩,⟨⟨(R Z1041 u88 88),(R (R Z5514 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1884,Z7214,Z1884,Z1884⟩,Z2831,Z4216⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4596,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5758 u124 124),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u107 Z2228 107),Z7562,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3237⟩,⟨⟨(R u16 Z577 16),(R Z5048 u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u62 Z1523 62),Z6788,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7732,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3548⟩,⟨⟨Z936,(R (R Z5347 u26 26) u90 90),Z936,Z936⟩,⟨Z1647,(R (R Z6974 u70 70) u88 88),Z1647,Z1647⟩,Z2648,Z3816⟩,⟨⟨Z1097,(R Z5578 u124 124),Z1097,Z1097⟩,⟨Z1953,Z7413,Z1953,Z1953⟩,(R u120 (R Z2891 u88 88) 120),Z4312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4358 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1102,(R (R Z5589 u26 26) u90 90),Z1102,Z1102⟩,⟨Z1964,Z7419,Z1964,Z1964⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z239 65),(R Z4624 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),Z5769,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2236 107),(R Z7570 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3261⟩,⟨⟨Z606,Z5197,Z606,Z606⟩,⟨(R u78 Z1548 78),Z6801,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u16 Z2455 16),Z7738,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3579⟩,⟨⟨Z970,Z5358,Z970,Z970⟩,⟨(R (R Z1672 u80 80) u88 88),(R (R Z6980 u70 70) u88 88),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,(R u120 Z2660 120),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4423 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1139,Z1139⟩,⟨Z2049,Z7452,Z2049,Z2049⟩,(R u43 Z3007 43)⟩,⟨⟨(R u72 Z334 72),Z4932,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1412,(R (R Z5829 u102 102) u124 124),Z1412,Z1412⟩,⟨(R u107 Z2269 107),Z7603,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3300⟩,⟨⟨(R u109 Z660 109),(R (R Z5238 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1586,Z6851,Z1586,Z1586⟩,⟨(R u113 Z2512 113),Z7779,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3635⟩,⟨⟨Z997,(R (R (R Z5435 u26 26) u90 90) u102 102),Z997,Z997⟩,⟨Z1771,(R Z7015 u70 70),Z1771,Z1771⟩,(R u113 Z2718 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4450 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,(R (R (R Z5631 u26 26) u90 90) u102 102),Z1160,Z1160⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7492,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3075⟩,⟨⟨Z459,(R (R Z4979 u26 26) u90 90),Z459,Z459⟩,⟨Z1456,Z6296,Z1456,Z1456⟩,⟨(R u109 Z2314 109),(R Z7649 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432⟩,⟨⟨(R Z774 u80 80),Z5268,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1607,(R (R Z6934 u70 70) u88 88),Z1607,Z1607⟩,⟨(R u49 Z2532 49),Z7815,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3715⟩,⟨⟨Z1023,Z5476,Z1023,Z1023⟩,⟨Z1847,(R Z7109 u88 88),Z1847,Z1847⟩,Z2801,(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4536,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1196 u88 88),(R Z5699 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2205,Z7530,Z2205,Z2205⟩,(R u62 Z3179 62)⟩,⟨⟨(R u107 Z547 107),(R Z5013 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1496,Z6600,Z1496,Z1496⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7674 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3495⟩,⟨⟨(R Z904 u26 26),(R (R Z5314 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1625,(R (R Z6959 u70 70) u88 88),Z1625,Z1625⟩,(R u49 Z2588 49),Z3763⟩,⟨⟨Z1070,Z5521,Z1070,Z1070⟩,⟨Z1889,Z7268,Z1889,Z1889⟩,(R u120 Z2869 120),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,(R (R Z5593 u26 26) u90 90),Z1106,Z1106⟩,⟨Z2017,(R Z7425 u88 88),Z2017,Z2017⟩,(R u62 Z2947 62)⟩,⟨⟨(R Z270 u8 8),(R Z4648 u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1362,Z5778,Z1362,Z1362⟩,⟨(R u107 Z2240 107),(R Z7576 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u62 Z3265 62)⟩,⟨⟨(R Z613 u80 80),(R (R Z5209 u26 26) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1572,Z6810,Z1572,Z1572⟩,⟨(R Z2484 u80 80),Z7746,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3593⟩,⟨⟨Z984,(R Z5379 u124 124),Z984,Z984⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z6996 u70 70),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,(R u120 Z2673 120),Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4430 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (R Z5614 u26 26) u90 90) u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2060,Z7457,Z2060,Z2060⟩,(R u107 Z3041 107)⟩,⟨⟨Z343,Z4947,Z343,Z343⟩,⟨Z1420,(R Z5844 u124 124),Z1420,Z1420⟩,⟨(R u107 Z2275 107),Z7614,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3328⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5242 u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1590,Z6861,Z1590,Z1590⟩,⟨(R u113 Z2517 113),Z7788,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3654⟩,⟨⟨Z1001,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1001,Z1001⟩,⟨(R Z1780 u102 102),(R Z7033 u70 70),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u113 Z2726 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4466 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5637 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7503 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3105⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4983 u26 26) u90 90) u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1463 u90 90) u124 124),Z6332,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2319 109),(R Z7653 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3439⟩,⟨⟨(R u16 Z787 16),Z5276,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1612,(R Z6940 u70 70),Z1612,Z1612⟩,⟨(R u113 Z2552 113),Z7842,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3721⟩,⟨⟨Z1030,(R (R Z5485 u102 102) u124 124),Z1030,Z1030⟩,⟨Z1858,Z7132,Z1858,Z1858⟩,(R Z2810 u56 56),Z4118⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4568,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1202,Z5716,Z1202,Z1202⟩,⟨(R u43 Z2213 43),Z7534,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u107 Z556 107),Z5028,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1507,(R (R Z6719 u70 70) u88 88),Z1507,Z1507⟩,⟨(R u109 Z2356 109),(R Z7684 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3506⟩,⟨⟨Z922,Z5339,Z922,Z922⟩,⟨(R u16 Z1637 16),(R Z6964 u70 70),(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u113 Z2605 113),Z3773⟩,⟨⟨Z1089,Z5554,Z1089,Z1089⟩,⟨(R u109 Z1931 109),Z7401,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2877 120),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4396,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,(R (R Z5599 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2022,(R Z7430 u88 88),Z2022,Z2022⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨Z320,Z4706,Z320,Z320⟩,⟨Z1391,(R Z5791 u102 102),Z1391,Z1391⟩,⟨(R u43 Z2244 43),Z7592,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3271⟩,⟨⟨Z618,Z5215,Z618,Z618⟩,⟨Z1577,(R Z6821 u88 88),Z1577,Z1577⟩,⟨(R u49 Z2495 49),Z7765,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3601⟩,⟨⟨Z989,(R Z5409 u124 124),Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7002 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2687 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4438 u26 26) u90 90) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1150,(R (R Z5619 u26 26) u90 90),Z1150,Z1150⟩,⟨(R u72 Z2082 72),Z7467,(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),Z4957,(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨Z1430,(R Z5861 u124 124),Z1430,Z1430⟩,⟨(R u45 Z2298 45),Z7630,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3357⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z5257,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1599,(R Z6891 u70 70),Z1599,Z1599⟩,⟨(R u113 Z2521 113),Z7793,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩,⟨⟨Z1005,(R Z5451 u124 124),Z1005,Z1005⟩,⟨(R u107 Z1815 107),Z7073,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u62 Z2751 62),Z4060⟩⟩,⟨⟨⟨Z141,(R Z4484 u102 102),Z141,Z141⟩,⟨Z1187,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1187,Z1187⟩,⟨Z2176,(R Z7511 u88 88),Z2176,Z2176⟩,(R u45 Z3121 45)⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1469,(R Z6458 u88 88),Z1469,Z1469⟩,⟨(R u109 Z2324 109),(R Z7657 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3465⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R Z5289 u102 102) u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1616,(R Z6944 u70 70),Z1616,Z1616⟩,⟨(R u113 Z2556 113),Z7852,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3737⟩,⟨⟨(R Z1037 u88 88),(R (R Z5511 u26 26) u90 90),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1876,Z7140,Z1876,Z1876⟩,(R u120 Z2822 120),(R (R Z4202 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,Z4586,Z194,Z194⟩,⟨(R Z1223 u56 56),Z5746,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2225 43),Z7538,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3234⟩,⟨⟨Z565,Z5042,Z565,Z565⟩,⟨Z1516,Z6779,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7691,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3545⟩,⟨⟨Z932,(R (R (R Z5344 u26 26) u90 90) u102 102),Z932,Z932⟩,⟨Z1643,(R Z6970 u70 70),Z1643,Z1643⟩,Z2626,Z3799⟩,⟨⟨Z1094,(R Z5569 u124 124),Z1094,Z1094⟩,⟨Z1946,Z7407,Z1946,Z1946⟩,(R u120 (R Z2888 u88 88) 120),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4412 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5603 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2044,Z7445,Z2044,Z2044⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u72 Z330 72),Z4922,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1408,Z5810,Z1408,Z1408⟩,⟨(R u43 Z2248 43),Z7599,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u62 Z3280 62)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5230,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1582,Z6839,Z1582,Z1582⟩,⟨(R u113 Z2508 113),Z7774,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩,⟨⟨Z993,(R (R Z5431 u26 26) u90 90),Z993,Z993⟩,⟨Z1744,(R Z7006 u70 70),Z1744,Z1744⟩,(R u113 Z2708 113),Z3875⟩⟩,⟨⟨⟨Z88,(R (R Z4445 u26 26) u90 90),Z88,Z88⟩,⟨Z1155,(R (R (R Z5625 u26 26) u90 90) u102 102),Z1155,Z1155⟩,⟨(R u120 Z2092 120),Z7485,(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z3067⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),(R Z4963 u124 124),(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88)⟩,⟨(R Z1434 u26 26),Z6012,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2307 45),(R Z7644 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3378⟩,⟨⟨Z764,Z5262,Z764,Z764⟩,⟨Z1603,(R Z6909 u70 70),Z1603,Z1603⟩,⟨(R u49 Z2525 49),Z7799,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3708⟩,⟨⟨Z1009,Z5459,Z1009,Z1009⟩,⟨Z1838,Z7094,Z1838,Z1838⟩,(R u120 Z2764 120),(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4516,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1191,Z5667,Z1191,Z1191⟩,⟨Z2201,Z7523,Z2201,Z2201⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z522 43),Z5001,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,Z6572,Z1477,Z1477⟩,⟨(R u109 Z2328 109),(R Z7666 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3473⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5300 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1620,(R Z6950 u70 70),Z1620,Z1620⟩,Z2575,Z3759⟩,⟨⟨Z1042,(R (R Z5515 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1885,(R Z7215 u88 88),Z1885,Z1885⟩,Z2833,Z4220⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4600,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5760,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u107 Z2229 107),Z7563,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3241⟩,⟨⟨(R u16 Z582 16),Z5050,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u62 Z1528 62),Z6792,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7733,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3550⟩,⟨⟨Z941,(R (R (R Z5349 u26 26) u90 90) u124 124),Z941,Z941⟩,⟨Z1652,(R (R Z6975 u70 70) u88 88),Z1652,Z1652⟩,(R Z2650 u56 56),Z3817⟩,⟨⟨Z1098,Z5580,Z1098,Z1098⟩,⟨Z1955,Z7414,Z1955,Z1955⟩,(R u120 (R Z2892 u88 88) 120),Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4366,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,(R (R (R Z5590 u26 26) u90 90) u102 102),Z1103,Z1103⟩,⟨Z2002,Z7421,Z2002,Z2002⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z244 u70 70),(R Z4628 u102 102),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1305 u90 90),(R Z5771 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2237 107),(R Z7571 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3262⟩,⟨⟨Z607,Z5203,Z607,Z607⟩,⟨(R u78 Z1553 78),Z6805,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2456,Z7739,Z2456,Z2456⟩,Z3582⟩,⟨⟨Z971,Z5362,Z971,Z971⟩,⟨(R Z1673 u88 88),(R (R Z6981 u70 70) u88 88),(R Z1673 u88 88),(R Z1673 u88 88)⟩,(R u120 Z2661 120),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4424 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5610 u26 26) u90 90),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2050,Z7454,Z2050,Z2050⟩,(R u43 Z3009 43)⟩,⟨⟨(R u72 Z335 72),(R (R Z4939 u26 26) u90 90),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1413,(R Z5831 u102 102),Z1413,Z1413⟩,⟨(R u107 Z2270 107),Z7604,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u120 Z3310 120)⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5239 u26 26) u90 90) u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1587,Z6853,Z1587,Z1587⟩,⟨(R u113 Z2513 113),Z7781,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩,⟨⟨Z998,(R (R Z5436 u26 26) u90 90),Z998,Z998⟩,⟨Z1772,(R Z7029 u70 70),Z1772,Z1772⟩,(R u113 Z2719 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4452 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,(R (R Z5632 u26 26) u90 90),Z1161,Z1161⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7493,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3076⟩,⟨⟨Z474,(R (R Z4980 u26 26) u90 90),Z474,Z474⟩,⟨(R Z1460 u90 90),(R Z6304 u88 88),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2315 109),(R Z7650 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3433⟩,⟨⟨(R Z775 u80 80),(R Z5269 u102 102),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1608,(R Z6936 u70 70),Z1608,Z1608⟩,⟨(R u113 Z2549 113),Z7817,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3716⟩,⟨⟨Z1024,(R Z5478 u124 124),Z1024,Z1024⟩,⟨Z1849,(R Z7114 u88 88),Z1849,Z1849⟩,Z2804,Z4100⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4552,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1197 u88 88),Z5701,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2206,Z7531,Z2206,Z2206⟩,(R u62 Z3180 62)⟩,⟨⟨(R u107 Z548 107),Z5016,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1500,Z6649,Z1500,Z1500⟩,⟨(R u45 Z2334 45),(R Z7680 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3496⟩,⟨⟨Z906,Z5328,Z906,Z906⟩,⟨(R u16 Z1628 16),(R Z6961 u70 70),(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u113 Z2602 113),Z3764⟩,⟨⟨Z1071,Z5537,Z1071,Z1071⟩,⟨Z1890,Z7270,Z1890,Z1890⟩,(R u120 Z2871 120),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1107,Z1107⟩,⟨Z2018,(R Z7426 u88 88),Z2018,Z2018⟩,(R u62 Z2957 62)⟩,⟨⟨(R Z272 u14 14),Z4676,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1371,(R Z5780 u124 124),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R Z7577 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 Z3267 62)⟩,⟨⟨(R Z614 u80 80),Z5211,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1573,Z6815,Z1573,Z1573⟩,⟨(R Z2485 u80 80),Z7747,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3595⟩,⟨⟨Z985,(R Z5392 u102 102),Z985,Z985⟩,⟨(R (R Z1677 u80 80) u88 88),(R Z6997 u70 70),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,(R Z2678 u124 124),Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4432 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5616 u26 26) u90 90),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R (R Z2072 u8 8) u56 56),Z7459,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,(R u107 Z3042 107)⟩,⟨⟨Z346,Z4952,Z346,Z346⟩,⟨Z1421,(R Z5851 u124 124),Z1421,Z1421⟩,⟨(R u107 Z2277 107),Z7619,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3339⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z5244 u26 26) u90 90) u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1591,Z6862,Z1591,Z1591⟩,⟨(R u113 Z2518 113),Z7789,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3671⟩,⟨⟨Z1002,(R (R Z5442 u26 26) u90 90),Z1002,Z1002⟩,⟨(R Z1782 u102 102),(R Z7035 u70 70),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2731,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4468 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,(R (R Z5638 u26 26) u90 90),Z1172,Z1172⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7506 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u78 Z496 78),(R (R Z4984 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1464 u124 124),(R Z6356 u88 88),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2321 109),(R Z7654 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3460⟩,⟨⟨(R u16 Z796 16),(R Z5282 u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1613,(R Z6941 u70 70),Z1613,Z1613⟩,⟨(R u113 Z2553 113),Z7844,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3722⟩,⟨⟨Z1031,Z5489,Z1031,Z1031⟩,⟨Z1859,Z7133,Z1859,Z1859⟩,(R u120 Z2815 120),Z4120⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4570,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1203,(R Z5727 u102 102),Z1203,Z1203⟩,⟨(R u43 Z2216 43),Z7535,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u62 Z3184 62)⟩,⟨⟨(R u107 Z557 107),(R Z5031 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1513,(R Z6722 u70 70),Z1513,Z1513⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7685 u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3517⟩,⟨⟨Z925,(R (R Z5340 u26 26) u90 90),Z925,Z925⟩,⟨(R u16 Z1639 16),(R Z6965 u70 70),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u113 Z2614 113),Z3793⟩,⟨⟨Z1090,(R Z5556 u124 124),Z1090,Z1090⟩,⟨(R u109 Z1936 109),Z7402,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u120 Z2878 120),Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4400,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,(R (R (R Z5600 u26 26) u90 90) u102 102),Z1111,Z1111⟩,⟨Z2032,(R Z7431 u88 88),Z2032,Z2032⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z321 u8 8),Z4708,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1393,(R (R Z5793 u102 102) u124 124),Z1393,Z1393⟩,⟨(R u43 Z2245 43),Z7593,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3274⟩,⟨⟨(R u45 Z634 45),(R Z5219 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1579,(R Z6824 u88 88),Z1579,Z1579⟩,⟨(R u49 Z2505 49),Z7767,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3608⟩,⟨⟨Z990,(R (R Z5418 u26 26) u90 90),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7003 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2688 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4440 u26 26) u90 90) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,(R (R Z5620 u26 26) u90 90),Z1151,Z1151⟩,⟨(R u120 Z2083 120),Z7474,(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z3056⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),(R Z4958 u102 102),(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨Z1431,(R Z5867 u124 124),Z1431,Z1431⟩,⟨(R u45 Z2299 45),Z7631,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3372⟩,⟨⟨Z724,Z5259,Z724,Z724⟩,⟨Z1600,(R Z6892 u70 70),Z1600,Z1600⟩,⟨Z2522,Z7794,Z2522,Z2522⟩,Z3684⟩,⟨⟨Z1006,Z5455,Z1006,Z1006⟩,⟨(R u107 Z1819 107),Z7078,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u62 Z2752 62),Z4062⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4492,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1188,(R (R Z5646 u26 26) u90 90),Z1188,Z1188⟩,⟨Z2177,Z7514,Z2177,Z2177⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z509 u90 90),(R (R Z4990 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1471,(R Z6464 u88 88),Z1471,Z1471⟩,⟨(R u109 Z2325 109),(R Z7658 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5295 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,(R Z6945 u70 70),Z1617,Z1617⟩,(R u113 Z2557 113),Z3739⟩,⟨⟨(R Z1038 u88 88),(R (R Z5512 u26 26) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1879,Z7142,Z1879,Z1879⟩,(R u120 Z2823 120),(R (R Z4203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4588,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5751 u124 124),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u107 Z2226 107),Z7545,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3235⟩,⟨⟨(R u16 Z566 16),(R Z5044 u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1518,(R Z6781 u88 88),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7704,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3546⟩,⟨⟨(R Z933 u90 90),(R (R Z5345 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u16 Z1644 16),(R (R Z6972 u70 70) u88 88),(R u16 Z1644 16),(R u16 Z1644 16)⟩,Z2628,Z3800⟩,⟨⟨Z1095,Z5572,Z1095,Z1095⟩,⟨Z1949,Z7410,Z1949,Z1949⟩,(R u120 (R Z2889 u88 88) 120),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4420,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1115,Z1115⟩,⟨Z2046,Z7448,Z2046,Z2046⟩,Z2999⟩,⟨⟨(R u72 Z331 72),(R (R Z4924 u26 26) u90 90),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1409,(R Z5815 u124 124),Z1409,Z1409⟩,⟨(R u43 Z2249 43),Z7600,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3283⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5235 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1583,Z6843,Z1583,Z1583⟩,⟨(R u113 Z2509 113),Z7775,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩,⟨⟨Z994,(R (R Z5432 u26 26) u90 90),Z994,Z994⟩,⟨Z1754,(R Z7007 u70 70),Z1754,Z1754⟩,(R u113 Z2712 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4446 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1157,(R (R (R Z5626 u26 26) u90 90) u102 102),Z1157,Z1157⟩,⟨(R u72 Z2093 72),Z7487,(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z3070⟩,⟨⟨(R u65 Z434 65),Z4965,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1444,Z6025,Z1444,Z1444⟩,⟨(R u45 Z2309 45),(R Z7645 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3380⟩,⟨⟨Z767,Z5263,Z767,Z767⟩,⟨Z1604,(R Z6914 u70 70),Z1604,Z1604⟩,⟨(R u49 Z2526 49),Z7801,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3710⟩,⟨⟨Z1017,Z5463,Z1017,Z1017⟩,⟨Z1840,Z7097,Z1840,Z1840⟩,(R u120 Z2773 120),Z4076⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4520,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1192,Z5671,Z1192,Z1192⟩,⟨Z2202,Z7525,Z2202,Z2202⟩,(R u109 Z3151 109)⟩,⟨⟨(R u43 Z531 43),Z5005,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1480,Z6597,Z1480,Z1480⟩,⟨Z2329,(R Z7669 u88 88),Z2329,Z2329⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5304 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1622,(R Z6954 u70 70),Z1622,Z1622⟩,(R u49 Z2576 49),Z3760⟩,⟨⟨Z1044,(R (R Z5516 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1886,Z7219,Z1886,Z1886⟩,Z2839,(R Z4224 u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4604,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1292,(R Z5763 u102 102),Z1292,Z1292⟩,⟨(R u107 Z2230 107),Z7566,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3252⟩,⟨⟨Z589,(R Z5055 u124 124),Z589,Z589⟩,⟨(R u62 Z1534 62),(R Z6794 u88 88),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7734,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3572⟩,⟨⟨Z945,(R (R Z5351 u26 26) u90 90),Z945,Z945⟩,⟨Z1655,(R (R Z6977 u70 70) u88 88),Z1655,Z1655⟩,(R Z2651 u56 56),Z3818⟩,⟨⟨Z1099,(R Z5585 u124 124),Z1099,Z1099⟩,⟨Z1956,Z7415,Z1956,Z1956⟩,(R u49 Z2902 49),(R (R Z4318 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4370 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,(R (R Z5591 u26 26) u90 90),Z1104,Z1104⟩,⟨Z2003,Z7422,Z2003,Z2003⟩,Z2942⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4632 u102 102),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1306,Z5774,Z1306,Z1306⟩,⟨(R u107 Z2238 107),(R Z7573 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3263⟩,⟨⟨Z611,Z5207,Z611,Z611⟩,⟨(R u78 Z1559 78),(R Z6806 u88 88),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2482,Z7740,Z2482,Z2482⟩,Z3589⟩,⟨⟨Z979,Z5372,Z979,Z979⟩,⟨(R Z1674 u80 80),(R Z6989 u70 70),(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R u120 Z2666 120),Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4426 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1143 u88 88),(R (R Z5611 u26 26) u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2051,Z7455,Z2051,Z2051⟩,(R u43 Z3018 43)⟩,⟨⟨(R u72 Z336 72),Z4941,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1418,(R (R Z5836 u102 102) u124 124),Z1418,Z1418⟩,⟨(R u107 Z2272 107),Z7610,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u78 Z716 78),(R (R Z5240 u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1588,Z6855,Z1588,Z1588⟩,⟨(R u113 Z2515 113),Z7783,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3652⟩,⟨⟨Z999,(R (R Z5437 u26 26) u90 90),Z999,Z999⟩,⟨(R Z1778 u102 102),(R Z7031 u70 70),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u113 Z2720 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1163,(R (R Z5633 u26 26) u90 90),Z1163,Z1163⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7500,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3077⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4981 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1461 u90 90) u124 124),Z6312,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2316 109),(R Z7651 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3434⟩,⟨⟨(R u16 Z783 16),Z5271,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1610,(R Z6937 u70 70),Z1610,Z1610⟩,⟨(R u113 Z2550 113),Z7819,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3718⟩,⟨⟨Z1025,(R Z5481 u102 102),Z1025,Z1025⟩,⟨Z1850,(R Z7117 u88 88),Z1850,Z1850⟩,Z2807,Z4104⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4556,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1198 u88 88),(R Z5706 u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u43 Z2211 43),Z7532,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u107 Z551 107),Z5023,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,Z6709,Z1503,Z1503⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7682 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3498⟩,⟨⟨(R Z907 u26 26),Z5329,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u16 Z1631 16),(R Z6962 u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u113 Z2603 113),Z3765⟩,⟨⟨Z1072,Z5546,Z1072,Z1072⟩,⟨(R u45 Z1892 45),Z7292,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2872 120),(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4388,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,(R (R Z5597 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2020,(R Z7428 u88 88),Z2020,Z2020⟩,(R u62 Z2958 62)⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4692,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1385,Z5782,Z1385,Z1385⟩,⟨Z2242,Z7588,Z2242,Z2242⟩,(R u62 Z3268 62)⟩,⟨⟨(R Z616 u80 80),Z5213,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1574,(R Z6819 u88 88),Z1574,Z1574⟩,⟨(R u49 Z2490 49),Z7757,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3596⟩,⟨⟨Z986,(R Z5405 u124 124),Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6998 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2681,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4434 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R (R (R Z5617 u26 26) u90 90) u102 102),Z1148,Z1148⟩,⟨Z2080,Z7460,Z2080,Z2080⟩,(R u107 Z3044 107)⟩,⟨⟨Z352,(R (R Z4953 u26 26) u90 90),Z352,Z352⟩,⟨Z1422,(R Z5854 u124 124),Z1422,Z1422⟩,⟨(R Z2294 u124 124),Z7628,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3351⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z5246 u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1592,Z6883,Z1592,Z1592⟩,⟨(R u113 Z2519 113),Z7790,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩,⟨⟨Z1003,Z5443,Z1003,Z1003⟩,⟨Z1784,(R Z7036 u70 70),Z1784,Z1784⟩,Z2734,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4472,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1185,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1185,Z1185⟩,⟨Z2155,(R Z7507 u88 88),Z2155,Z2155⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u78 Z498 78),(R (R Z4985 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1465 u90 90) u124 124),Z6364,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2322 109),(R Z7655 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3462⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z5284,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1614,(R Z6942 u70 70),Z1614,Z1614⟩,⟨(R u113 Z2554 113),Z7848,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩,⟨⟨Z1035,(R Z5491 u124 124),Z1035,Z1035⟩,⟨Z1870,Z7138,Z1870,Z1870⟩,(R u120 Z2818 120),Z4200⟩⟩,⟨⟨⟨Z187,Z4572,Z187,Z187⟩,⟨Z1206,Z5738,Z1206,Z1206⟩,⟨(R u43 Z2222 43),Z7536,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3211⟩,⟨⟨(R u107 Z558 107),(R (R Z5033 u102 102) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1514,(R Z6723 u70 70),Z1514,Z1514⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7686 u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3519⟩,⟨⟨(R Z930 u90 90),(R (R Z5341 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u16 Z1641 16),(R Z6967 u70 70),(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u113 Z2616 113),Z3794⟩,⟨⟨Z1091,(R Z5561 u102 102),Z1091,Z1091⟩,⟨(R Z1939 u102 102),Z7405,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u120 Z2880 120),(R (R Z4262 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4402,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,(R (R Z5601 u26 26) u90 90),Z1112,Z1112⟩,⟨Z2038,(R Z7432 u88 88),Z2038,Z2038⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u72 Z328 72),(R Z4726 u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1394,Z5802,Z1394,Z1394⟩,⟨(R u43 Z2246 43),Z7596,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u62 Z3276 62)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5221,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1580,(R Z6826 u88 88),Z1580,Z1580⟩,⟨(R u113 Z2506 113),Z7768,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨Z991,Z5426,Z991,Z991⟩,⟨Z1731,(R Z7004 u70 70),Z1731,Z1731⟩,(R u49 Z2694 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4442 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1152,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1152,Z1152⟩,⟨(R u72 Z2084 72),Z7481,(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z3063⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),Z4959,(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88)⟩,⟨Z1432,Z5972,Z1432,Z1432⟩,⟨(R u45 Z2300 45),Z7632,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3373⟩,⟨⟨(R u16 Z730 16),(R Z5260 u102 102),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1601,(R Z6904 u70 70),Z1601,Z1601⟩,⟨(R u49 Z2523 49),Z7795,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3690⟩,⟨⟨Z1007,(R Z5456 u102 102),Z1007,Z1007⟩,⟨Z1833,Z7085,Z1833,Z1833⟩,(R u62 Z2754 62),Z4068⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4496,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1189,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1189,Z1189⟩,⟨Z2178,Z7521,Z2178,Z2178⟩,(R u109 Z3145 109)⟩,⟨⟨Z512,Z4996,Z512,Z512⟩,⟨Z1472,(R Z6476 u88 88),Z1472,Z1472⟩,⟨(R u109 Z2326 109),(R Z7659 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3471⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5297,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1618,(R (R Z6947 u70 70) u88 88),Z1618,Z1618⟩,(R u113 Z2558 113),Z3756⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z5513 u26 26) u90 90) u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1882,Z7144,Z1882,Z1882⟩,Z2828,(R (R Z4204 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4592 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5756,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u107 Z2227 107),Z7552,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3236⟩,⟨⟨(R u16 Z576 16),Z5046,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1519,Z6784,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7728,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3547⟩,⟨⟨(R Z934 u90 90),(R (R Z5346 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u16 Z1645 16),(R (R Z6973 u70 70) u88 88),(R u16 Z1645 16),(R u16 Z1645 16)⟩,Z2636,Z3810⟩,⟨⟨Z1096,(R Z5574 u124 124),Z1096,Z1096⟩,⟨Z1950,(R Z7411 u88 88),Z1950,Z1950⟩,(R u120 (R Z2890 u88 88) 120),(R Z4304 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4421 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R (R Z5607 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2047,Z7449,Z2047,Z2047⟩,(R u43 Z3002 43)⟩,⟨⟨(R u72 Z332 72),Z4926,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1410,(R Z5823 u102 102),Z1410,Z1410⟩,⟨(R u43 Z2250 43),Z7601,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u109 Z657 109),(R (R Z5236 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1584,Z6846,Z1584,Z1584⟩,⟨(R u113 Z2510 113),Z7776,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨Z995,(R (R Z5433 u26 26) u90 90),Z995,Z995⟩,⟨Z1755,(R Z7008 u70 70),Z1755,Z1755⟩,(R u113 Z2713 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4447 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1158,(R (R (R Z5627 u26 26) u90 90) u102 102),Z1158,Z1158⟩,⟨(R u120 (R u72 Z2094 72) 120),Z7488,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,Z3073⟩,⟨⟨(R u65 Z440 65),(R (R Z4966 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1445,Z6205,Z1445,Z1445⟩,⟨(R u45 Z2312 45),(R Z7647 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3382⟩,⟨⟨(R Z772 u80 80),(R Z5265 u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1605,(R Z6932 u70 70),Z1605,Z1605⟩,⟨(R u49 Z2528 49),Z7811,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3712⟩,⟨⟨Z1018,(R Z5473 u102 102),Z1018,Z1018⟩,⟨Z1841,Z7098,Z1841,Z1841⟩,(R (R Z2785 u102 102) u126 126),Z4080⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4524 u102 102),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1193,(R Z5682 u102 102),Z1193,Z1193⟩,⟨Z2203,Z7526,Z2203,Z2203⟩,(R Z3153 u126 126)⟩,⟨⟨(R u107 Z542 107),Z5006,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1490,Z6598,Z1490,Z1490⟩,⟨(R u45 Z2330 45),(R Z7672 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5306,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1623,(R Z6955 u70 70),Z1623,Z1623⟩,(R u49 Z2579 49),Z3761⟩,⟨⟨Z1063,(R (R (R Z5518 u26 26) u90 90) u124 124),Z1063,Z1063⟩,⟨Z1887,(R Z7230 u88 88),Z1887,Z1887⟩,(R u120 Z2867 120),Z4232⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4612 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1301 u90 90),(R (R Z5765 u102 102) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2233 107),(R Z7568 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3258⟩,⟨⟨Z594,Z5194,Z594,Z594⟩,⟨(R (R Z1540 u14 14) u26 26),Z6796,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7736,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3574⟩,⟨⟨Z959,Z5352,Z959,Z959⟩,⟨Z1658,(R (R Z6978 u70 70) u88 88),Z1658,Z1658⟩,(R Z2653 u56 56),Z3823⟩,⟨⟨Z1100,(R (R Z5587 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1959,Z7417,Z1959,Z1959⟩,(R u113 Z2921 113),(R (R Z4320 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22834 ok22834)
