import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s27619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 136347495694382) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 8707800029585975410702) (lf 59928551661581) (lf 59928551661581)) (lf 15906726059)) (node (node (lf 900812293645844612) (lf 107214866432046) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3825508373) (lf 139646433230912) (lf 3825508373) (lf 3825508373)) (node (lf 7583965261) (lf 9002947946860493013028) (lf 7583965261) (lf 7583965261)) (lf 132507192107241)) (node (node (lf 3825377289) (lf 1144024264971190307) (lf 3825377289) (lf 3825377289)) (node (lf 67624193450027) (lf 12617146428) (lf 67624193450027) (lf 67624193450027)) (node (lf 991321) (lf 9002857885863061717048) (lf 991321) (lf 991321)) (lf 136905775456441)) (node (node (lf 57727112241161) (lf 819749693805674540) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 8707529812508821061644) (lf 117111747289221) (lf 117111747289221)) (lf 16443580645) (lf 3522841))) (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 9371846809433940754486) (lf 7449600047) (lf 7449600047)) (node (lf 130306960662733) (lf 7674611227969055965204) (lf 130306960662733) (lf 130306960662733)) (lf 132507057873069)) (node (node (lf 13624500363) (lf 107214598045750) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 1117004865827766348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 103365233573926) (lf 1745107) (lf 1745107)) (lf 16846348531)) (node (node (lf 14832279693) (lf 1144030864524427348) (lf 14832279693) (lf 14832279693)) (node (lf 4362575931) (lf 6936606350433440595976) (lf 4362575931) (lf 4362575931)) (node (lf 137453719142602) (lf 7674728343549600366652) (lf 137453719142602) (lf 137453719142602)) (lf 8523833459)) (node (node (lf 128104447402121) (lf 1080958476085624876) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 6567806579146423091212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 6912794663) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 368681) (lf 7822347331036307374138) (lf 368681) (lf 368681)) (node (lf 100949364644900102929432590) (lf 114359142055956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826438324303)) (node (node (lf 113259295359110) (lf 918841538850160698) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651925142) (lf 950357387305697292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 8781496949281563050026) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136355885498580)) (node (node (lf 1351717) (lf 900812289283047464) (lf 1351717) (lf 1351717)) (node (lf 69823350956079) (lf 93467615510536) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457348696) (lf 114362363281476) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089087)) (node (node (lf 1053936882281627786) (lf 900822184887795758) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 101164465455116) (lf 128106595147913) (lf 128106595147913)) (lf 108807751456828358694338600) (lf 3547567))) (node (node (node (lf 11208351879) (lf 94561087356963) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 954875276826345536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1712209) (lf 6789203550022498926628) (lf 1712209) (lf 1712209)) (lf 1144046262788374758)) (node (node (lf 945853788350218387) (lf 116559171977280) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 991289) (lf 1062965521542905892) (lf 991289) (lf 991289)) (node (lf 2023635) (lf 9002839868166017318962) (lf 2023635) (lf 2023635)) (lf 16712130743)) (node (node (lf 127005875314855) (lf 954855485616947240) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702584) (lf 8707908112678497615880) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 129757942218856) (lf 1990851) (lf 1990851)) (lf 3252619)) (node (node (lf 7315234853) (lf 954873077803057198) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443753096) (lf 130851279847436) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132506789159081) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 837769592691966006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 129751902421006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846250155)) (node (node (lf 1006739467) (lf 109964249595950) (lf 1006739467) (lf 1006739467)) (node (lf 7852236837) (lf 7600977402648716738632) (lf 7852236837) (lf 7852236837)) (node (lf 7584096337) (lf 129753378816036) (lf 7584096337) (lf 7584096337)) (lf 1085498367919587536)) (node (node (lf 10330573028832359645192) (lf 112163273048140) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 103916399648939) (lf 1098994320709419076) (lf 103916399648939) (lf 103916399648939)) (node (lf 136354006204616) (lf 8560226100085774745656) (lf 136354006204616) (lf 136354006204616)) (lf 136904835801273)) (node (node (lf 31338833158153) (lf 94564442816556) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 6567779557548658819084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676933) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 1144014369366736950) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 8707664924895688933396) (lf 130305886822541) (lf 130305886822541)) (lf 132507057627309)) (node (node (lf 5167751181) (lf 918841538581725238) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669491) (lf 9371900865823608832078) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 127554489745446) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 1237135) (lf 136352529055840) (lf 1237135) (lf 1237135)) (node (lf 4362575917) (lf 6936615357632695353352) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 8707800054874742849596) (lf 794717) (lf 794717)) (lf 17114816699)) (node (node (lf 128105521160329) (lf 9371846803936382615596) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 7231889365801174908940) (lf 44535120437257) (lf 44535120437257)) (lf 15638257831) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 7583834153) (lf 954865382027067450) (lf 7583834153) (lf 7583834153)) (node (lf 114912858300559) (lf 129752305074196) (lf 114912858300559) (lf 114912858300559)) (lf 110621361578709332567834670)) (node (node (lf 122889) (lf 107214866743354) (lf 122889) (lf 122889)) (node (lf 1515577) (lf 14161117196) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 8781532978078582079530) (lf 974937) (lf 974937)) (lf 2023543)) (node (node (lf 774711505958748292) (lf 1080956277062221864) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672815) (lf 8707664918298619166728) (lf 69823216672815) (lf 69823216672815)) (node (lf 876647) (lf 9003074065242245660740) (lf 876647) (lf 876647)) (lf 14093884496544365527102)) (node (node (lf 3020251173) (lf 1080966172666970158) (lf 3020251173) (lf 3020251173)) (node (lf 128107668906181) (lf 8707718963693170966540) (lf 128107668906181) (lf 128107668906181)) (lf 132506789404873) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 878304193461829676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825623077) (lf 1144026463994478656) (lf 3825623077) (lf 3825623077)) (node (lf 5436465229) (lf 97867541135396) (lf 5436465229) (lf 5436465229)) (lf 1144045712696983758)) (node (node (lf 14295408787) (lf 6442999872) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297257) (lf 14161330214) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023575) (lf 8707718984583891894322) (lf 2023575) (lf 2023575)) (lf 17114783927)) (node (node (lf 1035927981128999074) (lf 1144006672785080360) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630403) (lf 130851011411976) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 134156257230956) (lf 1876069) (lf 1876069)) (lf 3178765)) (node (node (lf 33538124849165) (lf 1144024264971190318) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 90169483231246) (lf 13893214411) (lf 13893214411)) (lf 8855486620552901755048) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 918834384642506806) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323595) (lf 6936714443421567451156) (lf 130306155323595) (lf 130306155323595)) (lf 7315742797)) (node (node (lf 2885804043) (lf 10939531310) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 8855365006862502707272) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 9002776811174164250662) (lf 132505178579145) (lf 132505178579145)) (lf 132507124957392)) (node (node (lf 1270046982567772170) (lf 954876383787122766) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 138001528610987) (lf 15570985064) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007691) (lf 8707908139066776682552) (lf 1007691) (lf 1007691)) (lf 9187586568371679461560)) (node (node (lf 7046897705) (lf 819749694476828716) (lf 7046897705) (lf 7046897705)) (node (lf 6912811079) (lf 8560027917512914272268) (lf 6912811079) (lf 6912811079)) (lf 15369543845) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 385069) (lf 954865381221597242) (lf 385069) (lf 385069)) (node (lf 8707800064226900869260) (lf 9002839851673342902292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8855504637150434525356)) (node (node (lf 11610988677) (lf 107214598307894) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 1144030862041153620) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 134151559610406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131093)) (node (node (lf 303139) (lf 1144046259834699888) (lf 303139) (lf 303139)) (node (lf 12685107373) (lf 8707529810309797806088) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 129754989428796) (lf 14832804045) (lf 14832804045)) (lf 8255348845)) (node (node (lf 1044936279962452104) (lf 837769590141796398) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135164195684672269221896) (lf 93467883945996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577781927) (lf 3244351))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 9372026955618059157562) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 8560036937906308562980) (lf 113813078204559) (lf 113813078204559)) (lf 140203907735787)) (node (node (lf 5435924489) (lf 1144016570873266234) (lf 5435924489) (lf 5435924489)) (node (lf 4362543159) (lf 950350790772703252) (lf 4362543159) (lf 4362543159)) (node (lf 581655) (lf 8707908131370195288106) (lf 581655) (lf 581655)) (lf 8121147447)) (node (node (lf 1026915284114751620) (lf 7379535391378320605224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551866551) (lf 7010609499510527197192) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 8781695128555888640080) (lf 1990885) (lf 1990885)) (lf 140204578824383)) (node (node (lf 33538124898341) (lf 112155286831150) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013001) (lf 8560226075896518934540) (lf 119311039013001) (lf 119311039013001)) (lf 128108608430249) (lf 3424585))) (node (node (node (lf 335881) (lf 107213926957100) (lf 335881) (lf 335881)) (node (lf 4094058517) (lf 1117005965339246656) (lf 4094058517) (lf 4094058517)) (node (lf 62128917192783) (lf 101166076067876) (lf 62128917192783) (lf 62128917192783)) (lf 7584211053)) (node (node (lf 450583) (lf 136350381572160) (lf 450583) (lf 450583)) (node (lf 136351858475176) (lf 1062965522482430002) (lf 136351858475176) (lf 136351858475176)) (node (lf 5973385289) (lf 114361155321906) (lf 5973385289) (lf 5973385289)) (lf 66528306077753)) (node (node (lf 1384489) (lf 8855337967672552390696) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 6936615359831718608908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258149) (lf 3326221)) (node (node (lf 103915460059301) (lf 1144026463994478638) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 97866064740366) (lf 13893197963) (lf 13893197963)) (lf 7449976939) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 1080963973643763766) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 90169885884436) (lf 130305886871693) (lf 130305886871693)) (lf 7315693645)) (node (node (lf 11476770955) (lf 139651063988270) (lf 11476770955) (lf 11476770955)) (node (lf 34638307680295) (lf 1144024264971386952) (lf 34638307680295) (lf 34638307680295)) (node (lf 131955422773448) (lf 97867675353126) (lf 131955422773448) (lf 131955422773448)) (lf 111830139851395719213236274)) (node (node (lf 1548429) (lf 116559172075604) (lf 1548429) (lf 1548429)) (node (lf 1126004373065261226) (lf 5239505895649074839560) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 2056413) (lf 129754720993336) (lf 2056413) (lf 2056413)) (lf 1040507)) (node (node (lf 92919941079177) (lf 918828887084367916) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 6272640659568023879692) (lf 13490512007) (lf 13490512007)) (lf 7986815079) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 532527) (lf 1144016568389730362) (lf 532527) (lf 532527)) (node (lf 1695823) (lf 103364025614356) (lf 1695823) (lf 1695823)) (lf 1957999)) (node (node (lf 1171471) (lf 102265520652346) (lf 1171471) (lf 1171471)) (node (lf 135802505322675) (lf 1098994316682887176) (lf 135802505322675) (lf 135802505322675)) (node (lf 134705007206549) (lf 8707691958588081111082) (lf 134705007206549) (lf 134705007206549)) (lf 136905641320661)) (node (node (lf 1351843) (lf 774711499179786280) (lf 1351843) (lf 1351843)) (node (lf 35738356244527) (lf 91268592222216) (lf 35738356244527) (lf 35738356244527)) (node (lf 778319) (lf 127556100358206) (lf 778319) (lf 778319)) (lf 1711434936395464764)) (node (node (lf 129205167038635) (lf 100062001020974) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147973) (lf 8707664920497642422284) (lf 128106595147973) (lf 128106595147973)) (lf 66528037642313) (lf 3408193))) (node (node (node (lf 10134560903) (lf 92369916002344) (lf 10134560903) (lf 10134560903)) (node (lf 133602945163411) (lf 1080973869248479296) (lf 133602945163411) (lf 133602945163411)) (node (lf 936862535504150670) (lf 7674611236765148987428) (lf 936862535504150670) (lf 936862535504150670)) (lf 140203907735759)) (node (node (lf 1812127763) (lf 109964249595968) (lf 1812127763) (lf 1812127763)) (node (lf 4362543145) (lf 14161182740) (lf 4362543145) (lf 4362543145)) (node (lf 1777863) (lf 9003083058147849257002) (lf 1777863) (lf 1777863)) (lf 8523800631)) (node (node (lf 88859811120685952419553314) (lf 9371783751342576058408) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356260921) (lf 103363220307976) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990887) (lf 130855843250256) (lf 1990887) (lf 1990887)) (lf 140204511707326)) (node (node (lf 59927477723179) (lf 131948912050222) (lf 59927477723179) (lf 59927477723179)) (node (lf 7969930299079227113608) (lf 8707908114877520871436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136904835899561) (lf 3490125))) (node (node (node (lf 110512261111941) (lf 1144021519279570988) (lf 110512261111941) (lf 110512261111941)) (node (lf 7852154901) (lf 1117009263874179136) (lf 7852154901) (lf 7852154901)) (node (lf 62127843418185) (lf 103365099356196) (lf 62127843418185) (lf 62127843418185)) (lf 7584194665)) (node (node (lf 1499287) (lf 954873085252239432) (lf 1499287) (lf 1499287)) (node (lf 34638710399019) (lf 1098994319904112696) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120967257) (lf 129754318340146) (lf 8120967257) (lf 8120967257)) (lf 13872496543862660726840)) (node (node (lf 3825541159) (lf 8855392010868080934952) (lf 3825541159) (lf 3825541159)) (node (lf 125908377215173) (lf 6272559594774731063308) (lf 125908377215173) (lf 125908377215173)) (lf 7852564549) (lf 3375385)) (node (node (lf 130304812884139) (lf 1080980466318344238) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162629) (lf 8781496933888400261134) (lf 59928820162629) (lf 59928820162629)) (lf 7181262891) (lf 3375457))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 130304812884109) (lf 139646433230894) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 8781587005880947834894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846282987)) (node (node (lf 109962438189190) (lf 4295344163) (lf 109962438189190) (lf 109962438189190)) (node (lf 7852204069) (lf 1117024657037197376) (lf 7852204069) (lf 7852204069)) (node (lf 62128917192777) (lf 114360215797796) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107217)) (node (node (lf 1261038683465875464) (lf 1144024264971190339) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 94905178124558541550665754) (lf 14161510460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 103366441533496) (lf 14564368585) (lf 14564368585)) (lf 136905641238745)) (node (node (lf 3825541157) (lf 837764092583591980) (lf 3825541157) (lf 3825541157)) (node (lf 8412670172896167502018) (lf 81373255860236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241477) (lf 3244315))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468943) (lf 7822347328837284118582) (lf 7449468943) (lf 7449468943)) (node (lf 121510062301325) (lf 8560054943508725055508) (lf 121510062301325) (lf 121510062301325)) (lf 130307900154029)) (node (node (lf 909820592747806859) (lf 900819985864507427) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015777091763) (lf 1144026463994642508) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 104464745218086) (lf 1728707) (lf 1728707)) (lf 16577880243)) (node (node (lf 14832607381) (lf 1144030866671910996) (lf 14832607381) (lf 14832607381)) (node (lf 4362575931) (lf 8707493781512778776584) (lf 4362575931) (lf 4362575931)) (node (lf 1810525) (lf 8560172059089269456956) (lf 1810525) (lf 1810525)) (lf 8523833403)) (node (node (lf 101716168319113) (lf 1116987273641459756) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 6789167508031340363788) (lf 1646665) (lf 1646665)) (lf 16040927463) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 532525) (lf 927843784262795322) (lf 532525) (lf 532525)) (node (lf 100949364644899552838074382) (lf 8707908119275567382548) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826438324271)) (node (node (lf 1006739465) (lf 927848738104918074) (lf 1006739465) (lf 1006739465)) (node (lf 9076626847213796245654) (lf 950360685840629772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 103365502009386) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1117027414004498644)) (node (node (lf 88255274378863047984037892) (lf 918826688060964904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148527) (lf 6789203534629336137736) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457315920) (lf 8707908145663846449220) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 69827243663423)) (node (node (lf 8633913990596238000266) (lf 918836583665713198) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013061) (lf 7674692288364302270476) (lf 119311039013061) (lf 119311039013061)) (lf 108807751488355205487591464) (lf 3178821))) (node (node (node (lf 13355835527) (lf 94562496659500) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376418857106) (lf 112156629106752) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 44535523156041) (lf 6936777502612443775012) (lf 44535523156041) (lf 44535523156041)) (lf 1080995317913796814)) (node (node (lf 1220629) (lf 116561319460928) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 1098994318561935396) (lf 4362543145) (lf 4362543145)) (node (lf 1728663) (lf 101167015591986) (lf 1728663) (lf 1728663)) (lf 17114783987)) (node (node (lf 127004935774343) (lf 92365419708456) (lf 127004935774343) (lf 127004935774343)) (node (lf 1597507) (lf 127552476479496) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 130857453863016) (lf 1990819) (lf 1990819)) (lf 3326211)) (node (node (lf 4094009357) (lf 109957605818414) (lf 4094009357) (lf 4094009357)) (node (lf 1663051) (lf 134149814779916) (lf 1663051) (lf 1663051)) (lf 136904835670185) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674252) (lf 9150422830154240180278) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 134149948997646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15772246187)) (node (node (lf 1812045835) (lf 112163272884270) (lf 1812045835) (lf 1812045835)) (node (lf 7852236821) (lf 918844281589432392) (lf 7852236821) (lf 7852236821)) (node (lf 114912858317001) (lf 130852890460196) (lf 114912858317001) (lf 114912858317001)) (lf 132507124990184)) (node (node (lf 1261056277933637640) (lf 1080976073842098252) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 138001394393267) (lf 14161576004) (lf 138001394393267) (lf 138001394393267)) (node (lf 761931) (lf 8707800052675719594040) (lf 761931) (lf 761931)) (lf 1121531563521933528)) (node (node (lf 57728185999397) (lf 1080958476085477420) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 6936714439023520940044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676901) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810447) (lf 900822184887844922) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629901) (lf 97866467393556) (lf 130306960629901) (lf 130306960629901)) (lf 130307497500845)) (node (node (lf 9887797121270128132100) (lf 927848737836482614) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 1080977167783559246) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 9003074048749571244070) (lf 64327135043605) (lf 64327135043605)) (lf 8121131123)) (node (node (lf 1564823) (lf 139648916504672) (lf 1564823) (lf 1564823)) (node (lf 532541) (lf 7010402333927667777544) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 9002947960054632546364) (lf 6241820749) (lf 6241820749)) (lf 16846315707)) (node (node (lf 1044936279962468516) (lf 8855355984270085161004) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745221) (lf 8560054939110678544396) (lf 57730333745221) (lf 57730333745221)) (lf 16577847527) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 925737) (lf 8855392020763685584954) (lf 925737) (lf 925737)) (node (lf 131405666967751) (lf 130851816718356) (lf 131405666967751) (lf 131405666967751)) (lf 110620845065368920025317422)) (node (node (lf 5435940873) (lf 1080971125435793466) (lf 5435940873) (lf 5435940873)) (node (lf 4362543159) (lf 9396019212) (lf 4362543159) (lf 4362543159)) (node (lf 729111) (lf 107763548586026) (lf 729111) (lf 729111)) (lf 8121147507)) (node (node (lf 1026915284316102818) (lf 1144006672784932904) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 11732417495893935570990) (lf 8781451894593591590920) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 106994141370981130044981282) (lf 129755526299716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884494345342271550)) (node (node (lf 4094009387) (lf 1116994970222805038) (lf 4094009387) (lf 4094009387)) (node (lf 119310502109321) (lf 104463000387596) (lf 119310502109321) (lf 119310502109321)) (lf 132506789404841) (lf 3342661))) (node (node (node (lf 1122313) (lf 94562295316515) (lf 1122313) (lf 1122313)) (node (lf 3825623061) (lf 954876376337989696) (lf 3825623061) (lf 3825623061)) (node (lf 53331750412361) (lf 6936804524210208047140) (lf 53331750412361) (lf 53331750412361)) (lf 1974385)) (node (node (lf 14295408773) (lf 13087014976) (lf 14295408773) (lf 14295408773)) (node (lf 12416630952) (lf 14161362986) (lf 12416630952) (lf 12416630952)) (node (lf 1108004269683425430) (lf 104465550524466) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16577781943)) (node (node (lf 1035920284480454790) (lf 7527172394363048755240) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 134149546344456) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 134156391448686) (lf 7315726437) (lf 7315726437)) (lf 3195149)) (node (node (lf 59927477723173) (lf 927853678659469358) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 91268994875406) (lf 15772262603) (lf 15772262603)) (lf 9150634525732254580904) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 4228243499) (lf 927841584031465526) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 7231862348601457147924) (lf 114912724082829) (lf 114912724082829)) (lf 7584194637)) (node (node (lf 2885902347) (lf 13087014958) (lf 2885902347) (lf 2885902347)) (node (lf 34638441930791) (lf 954873078608461896) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360118984) (lf 93469628776486) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132506990739664)) (node (node (lf 1220749) (lf 113262784675918) (lf 1220749) (lf 1220749)) (node (lf 138001260109995) (lf 1099008065611399276) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 127555697705016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121531562716496056)) (node (node (lf 7046766601) (lf 9371765739143089799212) (lf 7046766601) (lf 7046766601)) (node (lf 6912860231) (lf 8707601870102859120652) (lf 6912860231) (lf 6912860231)) (lf 9003074085041038983332) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 7583686701) (lf 102261024358458) (lf 7583686701) (lf 7583686701)) (node (lf 8707854109071898132620) (lf 101165002326036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1080994218401956012)) (node (node (lf 13758472325) (lf 1116999922186387510) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669479) (lf 9150666041026793046100) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 8707664936990316838954) (lf 134704738771141) (lf 134704738771141)) (lf 991349)) (node (node (lf 319523) (lf 1144050655733727352) (lf 319523) (lf 319523)) (node (lf 12685099180) (lf 81372987424776) (lf 12685099180) (lf 12685099180)) (node (lf 1810645) (lf 130854501072956) (lf 1810645) (lf 1810645)) (lf 7852630077)) (node (node (lf 90068884532267570048622626) (lf 100059853537326) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485877768) (lf 7231925394598193938444) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15503777959) (lf 3326271))) (node (node (node (lf 2617434119) (lf 13086605347) (lf 2617434119) (lf 2617434119)) (node (lf 3959873587) (lf 927851479636181056) (lf 3959873587) (lf 3959873587)) (node (lf 131405532717199) (lf 91270471270436) (lf 131405532717199) (lf 131405532717199)) (lf 132507192090831)) (node (node (lf 663565) (lf 1144016568389754938) (lf 663565) (lf 663565)) (node (lf 66524816023607) (lf 950360686377500692) (lf 66524816023607) (lf 66524816023607)) (node (lf 974871) (lf 127554758180906) (lf 974871) (lf 974871)) (lf 8523800691)) (node (node (lf 30239724216359) (lf 7600896320263237877800) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325179) (lf 7231970428395444469768) (lf 17114325179) (lf 17114325179)) (node (lf 1876163) (lf 127557308317776) (lf 1876163) (lf 1876163)) (lf 140204310388927)) (node (node (lf 24741897609229) (lf 113254932676654) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 8707800028486463782924) (lf 128107132035209) (lf 128107132035209)) (lf 136905372803301) (lf 3457353))) (node (node (node (lf 598025) (lf 927848737165393964) (lf 598025) (lf 598025)) (node (lf 7852236851) (lf 1144027563506122816) (lf 7852236851) (lf 7852236851)) (node (lf 6510223439) (lf 7674692301558441803812) (lf 6510223439) (lf 6510223439)) (lf 62129856913489)) (node (node (lf 1237139) (lf 136352529055808) (lf 1237139) (lf 1237139)) (node (lf 16644513960) (lf 14161428530) (lf 16644513960) (lf 16644513960)) (node (lf 8120901717) (lf 8707908135768241799218) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164312)) (node (node (lf 2751782949) (lf 9371846801737359360040) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115941660810297348) (lf 7674485122781442850828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852630117) (lf 3408145)) (node (node (lf 95119232770189) (lf 954876376337989678) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 7674674275065304383502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742763) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 1204363) (lf 1204363)) (node (lf 3154436111) (lf 1116992771199598646) (lf 3154436111) (lf 3154436111)) (node (lf 121510062301381) (lf 7674593213570546450452) (lf 121510062301381) (lf 121510062301381)) (lf 7315497005)) (node (node (lf 13624254603) (lf 837769597188259894) (lf 13624254603) (lf 13624254603)) (node (lf 30239992635415) (lf 927853679867445324) (lf 30239992635415) (lf 30239992635415)) (node (lf 131955422757064) (lf 8560118003799113007142) (lf 131955422757064) (lf 131955422757064)) (lf 16577896691)) (node (node (lf 1810573) (lf 116561319559252) (lf 1810573) (lf 1810573)) (node (lf 1126003273486450858) (lf 5460866824533992112136) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1728715) (lf 130854232637496) (lf 1728715) (lf 1728715)) (lf 1007731)) (node (node (lf 128104447402149) (lf 927836086473326636) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 7231871351402665394188) (lf 15503843527) (lf 15503843527)) (lf 7047274535) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 7583834159) (lf 900822186498523194) (lf 7583834159) (lf 7583834159)) (node (lf 100949364644900102929465414) (lf 104463537258516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826572574799)) (node (node (lf 5301985295) (lf 102259078201402) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 14161084424) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 101166478721066) (lf 134704470204565) (lf 134704470204565)) (lf 136905641205973)) (node (node (lf 1368227) (lf 819747494782418984) (lf 1368227) (lf 1368227)) (node (lf 69823350956091) (lf 6567806576947399835656) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 9003074061943710777406) (lf 1040479) (lf 1040479)) (lf 1711434935858593852)) (node (node (lf 129204227498123) (lf 1080963973643681838) (lf 129204227498123) (lf 129204227498123)) (node (lf 110514274869385) (lf 97865930522636) (lf 110514274869385) (lf 110514274869385)) (lf 108807751488355205487820872) (lf 3440961))) (node (node (node (lf 11208302727) (lf 107213658521640) (lf 11208302727) (lf 11208302727)) (node (lf 133603213598867) (lf 1117002666804314176) (lf 133603213598867) (lf 133603213598867)) (node (lf 1071971074416656526) (lf 8707628904894762926116) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 140203773485263)) (node (node (lf 10134659219) (lf 112161125400640) (lf 10134659219) (lf 10134659219)) (node (lf 532537) (lf 950350791846445092) (lf 532537) (lf 532537)) (node (lf 2023641) (lf 134151828045866) (lf 2023641) (lf 2023641)) (lf 16712130803)) (node (node (lf 88859811084653856798556166) (lf 900812289283194920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592317) (lf 104462731952136) (lf 4362592317) (lf 4362592317)) (node (lf 1892547) (lf 134154378182736) (lf 1892547) (lf 1892547)) (lf 140204243271870)) (node (node (lf 59926403964941) (lf 136347495432238) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 127552744914956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108474212521) (lf 3359055))) (node (node (node (lf 92368171745412) (lf 100066497314862) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094107685) (lf 1144030862041055296) (lf 4094107685) (lf 4094107685)) (node (lf 5436448841) (lf 104464611000356) (lf 5436448841) (lf 5436448841)) (lf 7584194641)) (node (node (lf 12282159239) (lf 109964249792584) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399003) (lf 14161477688) (lf 34638710399003) (lf 34638710399003)) (node (lf 794713) (lf 130853829984306) (lf 794713) (lf 794713)) (lf 13872496542763149099064)) (node (node (lf 2751782921) (lf 9371900844932887904296) (lf 2751782921) (lf 2751782921)) (node (lf 117111478853765) (lf 7231790286609372577804) (lf 117111478853765) (lf 117111478853765)) (lf 7852564517) (lf 3408153)) (node (node (lf 130303739125901) (lf 1117009263874179118) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 103363622961166) (lf 44535388872717) (lf 44535388872717)) (lf 16040960235) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 90119) (lf 90119)) (node (lf 846771849111306380) (lf 1117024657037197358) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 114358739402766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943819)) (node (node (lf 109962438189188) (lf 4496818222) (lf 109962438189188) (lf 109962438189188)) (node (lf 7852204053) (lf 1144046255204073536) (lf 7852204053) (lf 7852204053)) (node (lf 6510223433) (lf 127554355527716) (lf 6510223433) (lf 6510223433)) (lf 132507192074449)) (node (node (lf 1261056275651919880) (lf 1144024269602144328) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105016045559987) (lf 12617244732) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885013) (lf 104465953177656) (lf 16711885013) (lf 16711885013)) (lf 136905641238713)) (node (node (lf 2751766537) (lf 94562295332908) (lf 2751766537) (lf 2751766537)) (node (lf 7822338331541218279556) (lf 6125057699778824273932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241445) (lf 3178789))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 34637770743847) (lf 954863183003811894) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323533) (lf 8707628896098669903892) (lf 130306155323533) (lf 130306155323533)) (lf 132507057823949)) (node (node (lf 1155085) (lf 900819985864613942) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 954876377143345230) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 107763280150566) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 14832607373) (lf 131954482479200) (lf 14832607373) (lf 14832607373)) (node (lf 499771) (lf 76974940848136) (lf 499771) (lf 499771)) (node (lf 6510321749) (lf 107764756545596) (lf 6510321749) (lf 6510321749)) (lf 17114816755)) (node (node (lf 128105521160357) (lf 1144008871808335916) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 6936741460621285212172) (lf 57729259987013) (lf 57729259987013)) (lf 16577798375) (lf 3326257))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 925741) (lf 8855364999165921312826) (lf 925741) (lf 925741)) (node (lf 114912858300615) (lf 127553281785876) (lf 114912858300615) (lf 114912858300615)) (lf 69826438291535)) (node (node (lf 122893) (lf 954870335869190202) (lf 122893) (lf 122893)) (node (lf 9076653869361651826838) (lf 1098994316951322636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 104465013653546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134706416615636)) (node (node (lf 95119098552453) (lf 954855485616799784) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216705591) (lf 7231925392399170682888) (lf 69823216705591) (lf 69823216705591)) (node (lf 843877) (lf 9003056050843736145988) (lf 843877) (lf 843877)) (lf 14093884496544902529118)) (node (node (lf 1053944578863022218) (lf 954865381221548078) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035269) (lf 8707709956493916209164) (lf 128107132035269) (lf 128107132035269)) (lf 108807751488355205353373736) (lf 3195205))) (node (node (node (lf 11208417415) (lf 107213926809644) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 1080976068271767616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 8707664933691781955620) (lf 53331750412365) (lf 53331750412365)) (lf 1144046262788374734)) (node (node (lf 172051) (lf 6442975267) (lf 172051) (lf 172051)) (node (lf 8120705081) (lf 14161313828) (lf 8120705081) (lf 8120705081)) (node (lf 2023623) (lf 9002857882564526833714) (lf 2023623) (lf 2023623)) (lf 16577880247)) (node (node (lf 127005875298439) (lf 1080956277062369320) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 9003074032256896827400) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 134155988795496) (lf 1597603) (lf 1597603)) (lf 3350935)) (node (node (lf 7315365933) (lf 1080973869248479278) (lf 7315365933) (lf 7315365933)) (node (lf 5302231115) (lf 81373390077966) (lf 5302231115) (lf 5302231115)) (lf 9150666052579048063176) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 8707709974640019669132) (lf 9371783759039157452854) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 6272631656766815633428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9224444023324234301610)) (node (node (lf 2885787659) (lf 113262784528430) (lf 2885787659) (lf 2885787659)) (node (lf 7852040213) (lf 8855355999663247949896) (lf 7852040213) (lf 7852040213)) (node (lf 132505178595533) (lf 134151425392676) (lf 132505178595533) (lf 132505178595533)) (lf 1085498367919587536)) (node (node (lf 1261056277933621256) (lf 1117004870861127756) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 138001394393259) (lf 13959323728) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007709) (lf 8781587028970692018232) (lf 1007709) (lf 1007709)) (lf 1121531563521933496)) (node (node (lf 57727112224777) (lf 1116987273641312300) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 7231862344203410636812) (lf 1630279) (lf 1630279)) (lf 16443547845) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 34637770711055) (lf 918836583665762362) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 6936804515414115024916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080994218402152652)) (node (node (lf 11610988683) (lf 954870335600754742) (lf 11610988683) (lf 11610988683)) (node (lf 105015777091735) (lf 1144027563506270286) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 129753513033766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528306159701)) (node (node (lf 1564815) (lf 139651063988320) (lf 1564815) (lf 1564815)) (node (lf 4362575917) (lf 78074452492296) (lf 4362575917) (lf 4362575917)) (node (lf 761941) (lf 114361826410556) (lf 761941) (lf 761941)) (lf 16846250171)) (node (node (lf 1044928033423917192) (lf 9371864818334892130348) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 8707628891700623392780) (lf 57729259970569) (lf 57729259970569)) (lf 16040911047) (lf 3424567))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 925761) (lf 9150539925943575281722) (lf 925761) (lf 925761)) (node (lf 114912858267791) (lf 134150351650836) (lf 114912858267791) (lf 114912858267791)) (lf 110621361578709332567638062)) (node (node (lf 663567) (lf 1116999922454822970) (lf 663567) (lf 663567)) (node (lf 466999) (lf 14161133582) (lf 466999) (lf 466999)) (node (lf 680007) (lf 8707800044979138199594) (lf 680007) (lf 680007)) (lf 8523817079)) (node (node (lf 8412490009117514285188) (lf 819747495453573160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11732696719070832541742) (lf 97865662087176) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1892581) (lf 134153572876356) (lf 1892581) (lf 1892581)) (lf 140204578889967)) (node (node (lf 3020251149) (lf 1144016568389681198) (lf 3020251149) (lf 3020251149)) (node (lf 128106595131529) (lf 8707745985290935238668) (lf 128106595131529) (lf 128106595131529)) (lf 136904835915977) (lf 3375433))) (node (node (node (lf 73735) (lf 94568939257900) (lf 73735) (lf 73735)) (node (lf 7852204083) (lf 113256140750912) (lf 7852204083) (lf 7852204083)) (node (lf 62127843434569) (lf 8560118002699601379364) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946281)) (node (node (lf 116558232961156) (lf 131952334995520) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475176) (lf 950360688390766642) (lf 136351858475176) (lf 136351858475176)) (node (lf 1777753) (lf 8707746006181656166450) (lf 1777753) (lf 1777753)) (lf 2039929)) (node (node (lf 8486322021408760414342) (lf 7822320299542938452008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 6051171644292049518604) (lf 1613893) (lf 1613893)) (lf 7852597349) (lf 3244301)) (node (node (lf 59926403915789) (lf 954875276826345518) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 6936741461720796839950) (lf 13758980235) (lf 13758980235)) (lf 9150666052579047833768) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 3154468879) (lf 954863182198341686) (lf 3154468879) (lf 3154468879)) (node (lf 130305886871749) (lf 8707601874500905631764) (lf 130305886871749) (lf 130305886871749)) (lf 7584194605)) (node (node (lf 5033517067) (lf 131954482479150) (lf 5033517067) (lf 5033517067)) (node (lf 31339772698647) (lf 9371900862525073948744) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912791199944) (lf 7674647266661679644710) (lf 114912791199944) (lf 114912791199944)) (lf 1990771)) (node (node (lf 1548437) (lf 1117005970372755534) (lf 1548437) (lf 1548437)) (node (lf 855787295844221098) (lf 15839420524) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810643) (lf 8781713129760258621496) (lf 1810643) (lf 1810643)) (lf 1121530463204868280)) (node (node (lf 57728185999369) (lf 837764092986343468) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 9002749775282748817420) (lf 13893181639) (lf 13893181639)) (lf 1892455) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 4362461225) (lf 1080966172667019322) (lf 4362461225) (lf 4362461225)) (node (lf 8707854107422429315212) (lf 7674692292762348781588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1067481769849749676)) (node (node (lf 13758734477) (lf 1144021519950659638) (lf 13758734477) (lf 13758734477)) (node (lf 105015642841255) (lf 9372026969911710318676) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 97867943788586) (lf 119311307415701) (lf 119311307415701)) (lf 8121131093)) (node (node (lf 352291) (lf 1144050657881211000) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 6789140484234552836104) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 134153036005436) (lf 1810637) (lf 1810637)) (lf 1711434936395595868)) (node (node (lf 90068884478223274941366282) (lf 900819985864507438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485861384) (lf 7674647252368028483596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9076870068535266164902) (lf 3350935))) (node (node (node (lf 4765048839) (lf 107214597963811) (lf 4765048839) (lf 4765048839)) (node (lf 102816619585683) (lf 954873077803057216) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 6567806592340562624548) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735783)) (node (node (lf 663561) (lf 1144021520219095098) (lf 663561) (lf 663561)) (node (lf 3825655849) (lf 950367283447365652) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038938879508502) (lf 9003074050948594499626) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 7986896951)) (node (node (lf 56628540203047) (lf 7822257249148155150376) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325175) (lf 7674692286165279014920) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 8781713142954398154832) (lf 1876131) (lf 1876131)) (lf 140204511772910)) (node (node (lf 59926403964965) (lf 116553870213166) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906121) (lf 8781587004781436207116) (lf 128107668906121) (lf 128107668906121)) (lf 132506789388489) (lf 3391821))) (node (node (node (lf 4899282953) (lf 1080971124496269356) (lf 4899282953) (lf 4899282953)) (node (lf 3422855189) (lf 116554675683392) (lf 3422855189) (lf 3422855189)) (node (lf 7583965263) (lf 8707709969688055742500) (lf 7583965263) (lf 7583965263)) (lf 7584211049)) (node (node (lf 12282159251) (lf 139648916504640) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1062965522885083192) (lf 1531963) (lf 1531963)) (node (lf 729173) (lf 127555295051826) (lf 729173) (lf 729173)) (lf 13872496543863466164280)) (node (node (lf 22542605918217) (lf 918826689403387944) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 78074720927756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693637) (lf 3440913)) (node (node (lf 130303739125925) (lf 113256140750894) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 101164599672846) (lf 1679437) (lf 1679437)) (lf 8255299691) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 1144014369366474806) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323589) (lf 91269397528596) (lf 130306155323589) (lf 130306155323589)) (lf 110016382146554406048989228)) (node (node (lf 11476787339) (lf 878304194132918326) (lf 11476787339) (lf 11476787339)) (node (lf 34638307581975) (lf 8855365009061525962828) (lf 34638307581975) (lf 34638307581975)) (node (lf 696403) (lf 101166210285606) (lf 696403) (lf 696403)) (lf 16846332147)) (node (node (lf 1810621) (lf 1080980471888609364) (lf 1810621) (lf 1810621)) (node (lf 1126004372998078634) (lf 6272523563778688778248) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 134152767569976) (lf 2056403) (lf 2056403)) (lf 1007723)) (node (node (lf 101716168335497) (lf 954857684640202796) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893165191) (lf 8707610877302113878028) (lf 13893165191) (lf 13893165191)) (lf 7449927719) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 925743) (lf 7600977394952135344186) (lf 925743) (lf 925743)) (node (lf 100948774286038799349235726) (lf 8707745989688981749780) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826572574767)) (node (node (lf 13892706443) (lf 107214866481210) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 950340894631034892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 7674692304856976687146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1117027414004498644)) (node (node (lf 1400995) (lf 837761893560336424) (lf 1400995) (lf 1400995)) (node (lf 35738356211759) (lf 7010528434717234380808) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738600517712) (lf 129755123646526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020074998952721350716)) (node (node (lf 837764100167843978) (lf 1116992771199516718) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035271) (lf 7674674273965792755724) (lf 128107132035271) (lf 128107132035271)) (lf 108807751488355205487820840) (lf 3506497))) (node (node (node (lf 13355786375) (lf 92369916264488) (lf 13355786375) (lf 13355786375)) (node (lf 837769598262853778) (lf 1144024264971190336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1071971074416623758) (lf 9002776810074652622884) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 140203773452495)) (node (node (lf 12013707411) (lf 112163272884288) (lf 12013707411) (lf 12013707411)) (node (lf 8120705081) (lf 950357388916310052) (lf 8120705081) (lf 8120705081)) (node (lf 1777815) (lf 6936804531906789441586) (lf 1777815) (lf 1777815)) (lf 17114800375)) (node (node (lf 88859811120682653817520134) (lf 918826688061112360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592313) (lf 107761266884616) (lf 4362592313) (lf 4362592313)) (node (lf 1990891) (lf 8781713156148537688168) (lf 1990891) (lf 1990891)) (lf 1148555360443678910)) (node (node (lf 4094009381) (lf 139646432968750) (lf 4094009381) (lf 4094009381)) (node (lf 8560262138234951729288) (lf 9003074034455920082956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136905372803273) (lf 3457359))) (node (node (node (lf 109960357789828) (lf 107214597963822) (lf 109960357789828) (lf 109960357789828)) (node (lf 4094107669) (lf 131948912312384) (lf 4094107669) (lf 4094107669)) (node (lf 62128917192781) (lf 107763145932836) (lf 62128917192781) (lf 62128917192781)) (lf 7584161873)) (node (node (lf 3825393685) (lf 1080973874818842696) (lf 3825393685) (lf 3825393685)) (node (lf 33539064487979) (lf 936852082156765244) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 134152364916786) (lf 8120901705) (lf 8120901705)) (lf 136905775554793)) (node (node (lf 7046766631) (lf 1080956277062631464) (lf 7046766631) (lf 7046766631)) (node (lf 125907571875973) (lf 7674512144379207122956) (lf 125907571875973) (lf 125907571875973)) (lf 6778560549) (lf 3424537)) (node (node (lf 103915460010125) (lf 1144030862041055278) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 104463134605326) (lf 59928820162573) (lf 59928820162573)) (lf 16846266603) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674276) (lf 837769590544482358) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827885064449117683724) (lf 127552879132686) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040943787)) (node (node (lf 1138699) (lf 13086752814) (lf 1138699) (lf 1138699)) (node (lf 4093943829) (lf 1144050653250650176) (lf 4093943829) (lf 4093943829)) (node (lf 7583965257) (lf 9003074047650059616292) (lf 7583965257) (lf 7583965257)) (lf 132507057856721)) (node (node (lf 1261056277933637652) (lf 954875284275494988) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 105016045559979) (lf 14161526846) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885001) (lf 107764488110136) (lf 16711885001) (lf 16711885001)) (lf 136905641107641)) (node (node (lf 7046766629) (lf 954857684640055340) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 6272631652368769122316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443613413) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 1116992771199860790) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 93468420816916) (lf 130306960629957) (lf 130306960629957)) (lf 132507057823917)) (node (node (lf 5167489035) (lf 900827140072210486) (lf 5167489035) (lf 5167489035)) (node (lf 101717107957911) (lf 8855392031758801862734) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 114360350015526) (lf 1728659) (lf 1728659)) (lf 9224480056519836713138)) (node (node (lf 120958896734348) (lf 136350381572192) (lf 120958896734348) (lf 120958896734348)) (node (lf 4094124077) (lf 6272532570977943535624) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 8560226102284798001212) (lf 6510321741) (lf 6510321741)) (lf 17114816747)) (node (node (lf 128104447385737) (lf 7527172396562072010796) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 7010528436916257636364) (lf 57729796874309) (lf 57729796874309)) (lf 15638257863) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 532521) (lf 9150512904345811009594) (lf 532521) (lf 532521)) (node (lf 131405666967755) (lf 9003074038853966594068) (lf 131405666967755) (lf 131405666967755)) (lf 69826438094895)) (node (node (lf 5435940877) (lf 102265520914490) (lf 5435940877) (lf 5435940877)) (node (lf 9076653868811560468630) (lf 9395920908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 8707746001783609655338) (lf 729159) (lf 729159)) (lf 136355885383892)) (node (node (lf 125905692598437) (lf 92365419561000) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705583) (lf 8560090965708674318344) (lf 69823216705583) (lf 69823216705583)) (node (lf 876645) (lf 127556503011396) (lf 876645) (lf 876645)) (lf 14093884496544902398014)) (node (node (lf 1417261) (lf 102261024309294) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 103363488743436) (lf 114912455598217) (lf 114912455598217)) (lf 136905372803303) (lf 3227973))) (node (node (node (lf 13356032135) (lf 878301994438541356) (lf 13356032135) (lf 13356032135)) (node (lf 4094107699) (lf 1117004865827602496) (lf 4094107699) (lf 4094107699)) (node (lf 62127843434573) (lf 9002812838871671652388) (lf 62127843434573) (lf 62127843434573)) (lf 1144046262788341966)) (node (node (lf 696341) (lf 10939531328) (lf 696341) (lf 696341)) (node (lf 8120639529) (lf 1098994318696153126) (lf 8120639529) (lf 8120639529)) (node (lf 1630359) (lf 103366038880306) (lf 1630359) (lf 1630359)) (lf 17114783975)) (node (node (lf 819747502366670982) (lf 1116985074618204200) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 129751499767816) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 130857722298476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 7315234829) (lf 1117002666804314158) (lf 7315234829) (lf 7315234829)) (node (lf 5167996939) (lf 7674584203072756809742) (lf 5167996939) (lf 5167996939)) (lf 9150666052579048063144) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 1062952877763625100) (lf 900819985864589366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082885) (lf 6789140490831622602772) (lf 114912724082885) (lf 114912724082885)) (lf 1941613)) (node (node (lf 5033271307) (lf 116561319460910) (lf 5033271307) (lf 5033271307)) (node (lf 11363716799950966112276) (lf 927851480844189768) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132505178595529) (lf 8707628905994274553894) (lf 132505178595529) (lf 132505178595529)) (lf 132507124990160)) (node (node (lf 3959644171) (lf 1144026468625399884) (lf 3959644171) (lf 3959644171)) (node (lf 105015911276715) (lf 14161674320) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 114361557975096) (lf 761883) (lf 761883)) (lf 1121531563521802424)) (node (node (lf 3825541129) (lf 1144008871808188460) (lf 3825541129) (lf 3825541129)) (node (lf 5302198343) (lf 7674584201973245181964) (lf 5302198343) (lf 5302198343)) (lf 16443547813) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 927843783054721082) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 8707691946493453205524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1080994218402152620)) (node (node (lf 13758472331) (lf 100066497658934) (lf 13758472331) (lf 13758472331)) (node (lf 135802505339063) (lf 1117009263874277460) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 9003083055948826001446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8121131109)) (node (node (lf 12751913102) (lf 1117024662070427760) (lf 12751913102) (lf 12751913102)) (node (lf 499757) (lf 6272559592575707807752) (lf 499757) (lf 499757)) (node (lf 761933) (lf 127555966140476) (lf 761933) (lf 761933)) (lf 1144052310303654074)) (node (node (lf 1044936279962468488) (lf 9372062976718496792620) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874249) (lf 9002776796880513089548) (lf 57729796874249) (lf 57729796874249)) (lf 16040911015) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 11216124835161132335144) (lf 1144016568389992506) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 131405666967695) (lf 6789149506826970382372) (lf 131405666967695) (lf 131405666967695)) (lf 110621361578709332299202606)) (node (node (lf 106505) (lf 1144016568389681187) (lf 106505) (lf 106505)) (node (lf 8120639543) (lf 950349691261059092) (lf 8120639543) (lf 8120639543)) (node (lf 974919) (lf 114360618450986) (lf 974919) (lf 974919)) (lf 8121147495)) (node (node (lf 1026913085091496068) (lf 837761893963087912) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12819325111) (lf 101164197019656) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 8707908152260916215888) (lf 1925349) (lf 1925349)) (lf 140204578889919)) (node (node (lf 7315234859) (lf 109955995140142) (lf 7315234859) (lf 7315234859)) (node (lf 128107668971721) (lf 107761535320076) (lf 128107668971721) (lf 128107668971721)) (lf 136904835915945) (lf 3408201))) (node (node (node (lf 73733) (lf 94562496806956) (lf 73733) (lf 73733)) (node (lf 4094058533) (lf 1080977167783411776) (lf 4094058533) (lf 4094058533)) (node (lf 5436465225) (lf 9002839860469435924516) (lf 5436465225) (lf 5436465225)) (lf 62129856946257)) (node (node (lf 1237015) (lf 131954482479168) (lf 1237015) (lf 1237015)) (node (lf 16644513974) (lf 950367285460631602) (lf 16644513974) (lf 16644513974)) (node (lf 6510288981) (lf 8560226096787239862322) (lf 6510288981) (lf 6510288981)) (lf 66528440295481)) (node (node (lf 1035927981061849222) (lf 900812290893873192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 6789041407241773760524) (lf 46734412161093) (lf 46734412161093)) (lf 7047258181) (lf 3293453)) (node (node (lf 59927477723149) (lf 112156629106734) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772278987) (lf 93468018163726) (lf 15772278987) (lf 15772278987)) (lf 9150666052578913616040) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 7449468971) (lf 100062001102902) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 9002749779680795328532) (lf 112713566560397) (lf 112713566560397)) (lf 62129722466349)) (node (node (lf 9597722763) (lf 136352529055790) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 1080973869248675912) (lf 65424767508519) (lf 65424767508519)) (node (lf 131955422773452) (lf 8707664934791293583398) (lf 131955422773452) (lf 131955422773452)) (lf 7852679219)) (node (node (lf 1810581) (lf 1144027568137027662) (lf 1810581) (lf 1810581)) (node (lf 1126004373065261234) (lf 16376291444) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1810635) (lf 9003074058645175894072) (lf 1810635) (lf 1810635)) (lf 2056315)) (node (node (lf 101716168335525) (lf 900814488306450476) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 90169349013516) (lf 15503794375) (lf 15503794375)) (lf 7449944167) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 385065) (lf 1116994970222854202) (lf 385065) (lf 385065)) (node (lf 8707854109071898083468) (lf 9002857866071852417044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1080994217999302828)) (node (node (lf 918828891447050372) (lf 102258876825635) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642841239) (lf 1144050653250650208) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771093) (lf 7674674290458467172394) (lf 134704738771093) (lf 134704738771093)) (lf 958549)) (node (node (lf 417827) (lf 774711497971826728) (lf 417827) (lf 417827)) (node (lf 35738356244535) (lf 90169080578056) (lf 35738356244535) (lf 35738356244535)) (node (lf 794719) (lf 114361960628286) (lf 794719) (lf 794719)) (lf 1711434936395595836)) (node (node (lf 102815948431499) (lf 954863182198259758) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614661) (lf 8560090967907697573900) (lf 114912455614661) (lf 114912455614661)) (lf 1908841) (lf 3375425))) (node (node (node (lf 9597689991) (lf 878304193193394216) (lf 9597689991) (lf 9597689991)) (node (lf 133603213631667) (lf 109957605818432) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416656582) (lf 6936741473815424745508) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 132507192058063)) (node (node (lf 1225023080049508360) (lf 109962102112320) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8120639543) (lf 1062965520469164052) (lf 8120639543) (lf 8120639543)) (node (lf 1777875) (lf 129753781469226) (lf 1777875) (lf 1777875)) (lf 8523800679)) (node (node (lf 88858040197222780681601030) (lf 9150422822457658785832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139650796044470) (lf 8560136001704948105224) (lf 139650796044470) (lf 139650796044470)) (node (lf 1925351) (lf 129756331606096) (lf 1925351) (lf 1925351)) (lf 140204511772862)) (node (node (lf 33538124898317) (lf 6442975278) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769540) (lf 114358605185036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789388457) (lf 3440973))) (node (node (node (lf 110512261111943) (lf 1144008874291871788) (lf 110512261111943) (lf 110512261111943)) (node (lf 7852154917) (lf 1080980466318344256) (lf 7852154917) (lf 7852154917)) (node (lf 53331750395977) (lf 9002857874867945439268) (lf 53331750395977) (lf 53331750395977)) (lf 7584211025)) (node (node (lf 1237127) (lf 139651063988288) (lf 1237127) (lf 1237127)) (node (lf 34638710399027) (lf 1098979471933464632) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 9003074055346641010738) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466033208)) (node (node (lf 57727112241189) (lf 8855355982071061905448) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 6051198665889813790732) (lf 117111747322053) (lf 117111747322053)) (lf 7315693605) (lf 3522833)) (node (node (lf 103915460059277) (lf 116554675683374) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 7674692289463813898254) (lf 42336231399437) (lf 42336231399437)) (lf 7449960491) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 4228243471) (lf 900819987475267638) (lf 4228243471) (lf 4228243471)) (node (lf 114912724033677) (lf 7231889370199221420052) (lf 114912724033677) (lf 114912724033677)) (lf 132507057873101)) (node (node (lf 13624270987) (lf 100066497396790) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 1080976068271931468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 7674692302657953431590) (lf 942163) (lf 942163)) (lf 16443662515)) (node (node (lf 12684796045) (lf 1117009268907638868) (lf 12684796045) (lf 12684796045)) (node (lf 1548349) (lf 6567671468958578475016) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 104466221613116) (lf 2056395) (lf 2056395)) (lf 1007675)) (node (node (lf 128105521160359) (lf 94564442964012) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503777927) (lf 91268860657676) (lf 15503777927) (lf 15503777927)) (lf 7986798631) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 4362444841) (lf 918836585008037946) (lf 4362444841) (lf 4362444841)) (node (lf 100949364644900102929465358) (lf 8560226080294565445652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856700463)) (node (node (lf 13892706439) (lf 900827140340645946) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 950349690724188172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 8707709972986590625834) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136355885498596)) (node (node (lf 1466531) (lf 92363272077352) (lf 1466531) (lf 1466531)) (node (lf 69823350956087) (lf 8707628889501600137224) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 134153170223166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711431637323710524)) (node (node (lf 1053944578930204834) (lf 102258876825646) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455614601) (lf 8707691942095406694412) (lf 114912455614601) (lf 114912455614601)) (lf 108807456308923179341512744) (lf 3522881))) (node (node (node (lf 10134610055) (lf 1144021519011135528) (lf 10134610055) (lf 10134610055)) (node (lf 1089973376620322978) (lf 927853678659469376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1071970524325265550) (lf 93469494558756) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9372026984762366017742)) (node (node (lf 12013723795) (lf 113262784528448) (lf 12013723795) (lf 12013723795)) (node (lf 466985) (lf 950362886474530852) (lf 466985) (lf 466985)) (node (lf 1728711) (lf 8707691962986127622194) (lf 1728711) (lf 1728711)) (lf 16712130791)) (node (node (lf 100616656707719) (lf 927833887450071080) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362575929) (lf 114358336749576) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 9003074085033454960744) (lf 1925315) (lf 1925315)) (lf 3227907)) (node (node (lf 3020201997) (lf 927851479636181038) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443769480) (lf 129751768203276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905372803241) (lf 3375445))) (node (node (node (lf 900812293645844612) (lf 102265520603182) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852236857) (lf 136347495694400) (lf 7852236857) (lf 7852236857)) (node (lf 6510223437) (lf 8707800041680603316260) (lf 6510223437) (lf 6510223437)) (lf 13577312605488510992464)) (node (node (lf 3825393673) (lf 1117002671837872200) (lf 3825393673) (lf 3825393673)) (node (lf 34638576115755) (lf 1062965523153518652) (lf 34638576115755) (lf 34638576115755)) (node (lf 729161) (lf 7674692312553558081592) (lf 729161) (lf 729161)) (lf 136905775554745)) (node (node (lf 57728185999399) (lf 1144006672785342504) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 8559955859918876213260) (lf 125908377247941) (lf 125908377247941)) (lf 15906709733) (lf 3490073)) (node (node (lf 130304812884133) (lf 131948912312366) (lf 130304812884133) (lf 130304812884133)) (node (lf 59929625468997) (lf 8560226076996030562318) (lf 59929625468997) (lf 59929625468997)) (lf 15906726091) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p27619 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b1e391853b068a1b643a34ec58da21be270ac3551c2912be24e84ae9d870e3c1d94ec18e26169c2754db7827a36da74cc071021506560ca8b369baf1184239847f13363a644cc47e7872a3a023e0c8030fcd1dde3e087768fb721243ed410d827a375a081c10d0996040a73ec70b1cfa38e275fc49108613af674287ba9d7712847164db98dbe171c3854d938dd236e473d483f891e364a15fc6f7057e20fa3dcce4b0f7136e639483511b723ae2753cea70ded394629d8e509d7303e40974eb787d2148275ac3230e3e1acc71d4eb38d9a13e474a4eb18166049a757c6cd1d2b14dc29487191d290afe4208830857b0af427482be9d5b1c7c3598e689d57146418b4e2586a23892754c6cd06763942753c5c5106138ee29b84f90a5238ea6e4c4a11b913a9641886f69d47397441747eb90921fac26a4ea18dc61b9c2b34dc78942371a3dfc7c10f7d3a7e35a86f6904f213c3eec8270fb93a76039810a9d371acc37b4e998cb20e5474bc3e908ad3a563a38e5f0a8136e66dc83189d270a140824e91894a1482747c4a7094203b2746c07302093a2e1448c688f5b20d43d64e89820e3a1e3fe8e85906a1df2741c6131ad1394e36f86db0acd393e2948e591cbe394a49cc33f1c9e396249bc93712713a0632c84569cff1c9c39285669cfb129439286a69cf71ca41a9875c9cf31adc72044c189421302729c5371ca539de2bf862e897b128425e4e7590062002739c0dd04b9021607b839909d5020e0418009010938e62e98e38926f08e449b4e71893a039c2584e6f8e3e0c8c39c4e6d8ca219542b34e4586563912735c2cd053d39a619287389c7b13d424e8e3c9ccf35ec732c3611002200c3de4e63865638ca730c5070bba1c4a72fc7f91cbb21244234e5b8d52390272cc53b0db20cfc3a34e57821609f40824e558a1e1ce2729c4fb0a8139463a38e4f908e21243db83609c9b367439c4e4b908220fa720c4f5093a14940738e409c93094c1474e478fce200c42287388f9f21043e74e458e7236746bd47e3906a1f8a721c49d09de39062588d9f1af538fe29d87191c661d1c41f8841109538f625881070fc31f84420877a9c771ce42a08d9d9b3a20fa71cc6dd0b8e159c39386510ea938de25086bb0c06159a71ac801100620da719c7190e7138c6282870e828700d40a14e2f8a0614cc25f4e2d8a620ddc25f4e2b85ca14040854e29813236da2d8c5b30b6213aa713c6070cc138963948e158dd21d5a6d1c13b1b460acc27585b31c29368e09d816905da1b7c6d14e23906e1dfe401877e9c4315fc2f34dfd8b5237f270fc5870c6938762fe8e0a9c371574317422b8bee08ac04881b49c33017c27542278122089c0da4e178dc2141c2f187109c2b019c0b54e13813a0702708c13f0d3e09823fbc13f0d4a09823e4c7f70f91383e3c787849c1b04fc2a882609c17106421585208b83166c2e04e09811a02aa703c36509560dca702c66b0c59380e38282f29c0319ac2f343c9879217a26d1c5b309d51c560238da28e1b1c3426d8714902720b44094dff8bf618ba6fec06102dd37ee1d183f51ba91dae41d876a9bf3162c3174df78c1214821c5c36708520e2a6b8c3650af212ac1ba4781827235c2213c427082a14823b3c7670f0137d628f8432829f04e42c2814e9be7162c6f8c139029d37be1b3838a9bdb019c2754149827201040fe81488c6f17cc09a808d080218da6f5c06102d5372e2c7814b8272052a31bc63703692086017808d0802372c30e47658eca20823c7c8390f1d1e4e09c80490b22053a3b0c7610f2520362a58765101937a61b4806308aa16b41d04de78be606ca6f2c62d1bc717f42ff85209bc31e3c41c879e9bbf159c01181650ace008c37580fb0589377600d81b704c5376e34f86be9bb31e443ccc83b0f31375e30081c082a304e40a847698f2e1da26eac367009216441c34dd386ce01242c883889ba304e42c2814a8f2f20e43cb443789ba0b12218c4370a2e10c26e7c3670716008c29a83ed0865373600a80ec9b9702ac40f876f8fee1dba6e4c5031b8f14cc2604dc58eda1f1e41687c69b871a7c1314dc1827205226dfc81d0f1320b43c44dbd8c1602840e14dbb8ed202aa405c7611016152a6dcc09d1b6f181c0e046378c3a1e5c41c88188c6718cc2a786369b6b04d4028822702b52cf659e8d649b67013c2cd815a967b35a43368d6a965702842904b27964e2cf410a8b2a964f087c1098b269b63135c6d7c09f0a411f4e04e8601038917be41387d28bdb17bc2a685ec9b5b08f411889a087930f241dc84ea9b57181c3314da98c120702688c67d0cf634426d3c6030cbd369618d83e18e5a1cac2b343db87c213641ed4da386ce12ec2c6838a8c0b04e42c881508c07181430185209b430fbc290860308bd367e3fd85c590821f822e1c5c50a8a170a6cec8410ff5366e1f284049b330fc422f4d9789d61d3c2904d95872a0fa424584589b270e5422e4d918e521d626c7c3e90859199e30381c48ccb199c2ab86649b1b07043048d8b8c1614826c4c5970bee192a6c3c0f3025d36162c085e49b070c841b04d8181e2039c0844d7f8a0235f616b86f69af714dc27785250a8135e616d82cd143535de29b848909f6150a6bac5270a6e11fc29ec4fb0a7935ce04d85209ae301140a84d6f81ba09826b6c1310285) (q (ReplayFast.packedGroup 6 0x1cc5af80d700ae029403e8039007a049c2628431063e1aa47974dad8a6a17841bb85031b5a0f6a777c3ed085d36564d1899f0a5213ec29f87fd1d0a36544cb8073025e3abc4c88edd81e20b5c0854ddd81f21acc76e4849901226844ce899f0a5213ec29f87fd1d0a14d403a817110da21c46ee8085932e01cc5af8f25025a0212321c07505920ba477740858dda14a429f87fd1d9a1fe472e866b010a269438c884907660ec42b78642810b0d4c0424ddd8a0a14d41bb8ddd1b5b3aec03c8077022636b24d0c99f0a5213ec29f88050eee1ff43fa87fb1c9614d473889a30d623bdc7838f191322038c1b680f91342265c0398eaf025e02e406b80a5024e10c418f8f2f8c1e1cfa757c33506aa3abc4d249a1933e13ec73889a31e320db478380e30a5214fc35888050eee1fec725853500ea17841ed806b1b2a02e406b80a51342049c18f873e9dfb0e3c21e4e719dfa01d42ef852909f614fc3fd85c51ce21c32321c71910de21ac19a8e950e92261436b86d30c863cb62de87ef8fde2042795c4eb1dc60e34794cf0913353c9e01e83849e4b265c03985051e4604bc02b884100f93c8e07780f902163c861668990901320244c24f1f8b0e18ba6cacd95180a3c764cd80bb13093c6e35483d706da12b2738c6a91ce120d607d88349e3314943588d7b1b3f367c25644af895e17143fd8ed49e2f110441387489e2b12bc2e287fb0a7d3c4e07980229e231b34787c7190a753c3627d85429e1716341c346c781720e3c22046c18d8e15443604ea589ea1ac429684b11c7a17142698ea49e130f9421e4f078a4a1ac4782c53f1b3e12c2781c0f301c13c062d7816e9dff180c3314efd89f61494073853f1d0e390a77dc583070d3be63f081049def1ac46bf4ef59dea042a302c0490c093bd67428ef49dd314cc2508ead0dee265436484cf0d9a3ba44d24ef58ffa150a776c7f90a853ba639483510a421d741f186390cb210ec4cd4ee187ca10ea76ecd7f132139162db81b09c8701d416482e91db938de288873a9bcf011c1c34ddd86ee36ca6e7c4110a4136ce2f183da9b5b10bc07483ed0045363637087109b030b547764849871a133c1c78745133618e422e4841807200f425f483b80ba13aa41cc37f097920d607a80229067011c6e7482d8d7238da415c5291c89209609e8d8c90471494721463783b618da40dc4f51b01205e1458ee08fcf123c3f341438afa050a113c133044d007600e8ddc901308e46d64803830236ca3a3c1351bcd055e09981568a8714dc2a1415b8266056a0acc13302b106d609a81b4836704d40d9437186ca0dc21b9c36506e50dd61b28374887b14e421e44b1893a12c2256c49d095914ee29d87468e9314ec3a447458a761d12221c5390885110629c8440887714e421d443f8a7210fa3f6c8030fd91d8e40187628ebf20b43af47ef90761fba3e2c83b0f891e1e41d8786900f20ec40d4699906a1a6226ac83509a91fd641a88328f5320d43d447d590821f523c1c8490f051ebe42487ae8f6b1ed441247f38f6a205a3e5c7b50f95152e41c854a8fe320e4411469990561a622a5c8070a951fbe404854a8a271fcc28947ed8fea144a3c1c7f10a2513563f684d48ec71fbc26a41118f060442003c763000d1d7e3af80069dcf166c0aec13302b93afe27d853f8a6e14fa3a5c53b0e9535fe3688d7e9ce704fc7394e2f894238ba6b8c0331ae137f609d8dfc845704d41154e13827a384a70bc2e91c2d37ae09d8dea9c5304f471447d3827a1f4a6e1c13f1b8536f62d78daa9b5304f46d44667827a199a1c1c36707050e261b383888d4f129435340e1894e03820a6c139029905b609d816c82df04ec0b741bd827a06f20b5c13b02d505a609d816882cf04ec0b344c58942131225fc4a1097d130e25084c287e70dac1f9438586ce0e121c3c367070d0e861b483a0838b04f40e241bf827a06fa0e1c13d0385070609e81c084c704fc1314265827e0992130c13f04c1097609f825c84bf04fc12f4d6f827e35ba3bec34f1d71150609e8dbc85cf1df4389407580ea0b9c49b82df0a812686307836d014a100475f89988a8324dc038899f09f614dc4d08b4f0106141c2ee87130dc2264407885410215268649b824b13411df637089908a831df441a87fd0a52150276ecedd020d38b61cb84ea8fa30dbc1d84085932a0ccc1928d2c80eb267c1738ee90a520b2427d8537126e15043fe88350fa21df417586e11dce26742508533010a265c03a81030216038c26884bf06da12141d840858942267c27d85290a6e15043fe88350efa3ba4164893700e2040c08580e301de38b4717899906f6021423f84eb00f60edc5af4ef387ca100a778c0391b9a0202777c9911ddb03c429ec4fb0a6e042c743853c9dd70fa42194ee98a0a267449b82c91dcf35ec07387fd106a1df4772c07102053a6675186f6900300dc03d42e79346267c29486b3126e0b9c27d85370a8220043fe8803106a20dc3be86f709a63a62771c39509d53b86142828d18d53b7e1e084ea85830d3c07c82c09dbb03c44c847d990061f6276dc6a90e191f3e1c78d9b07621f3c3ea4ed98b0a17a276bc15319413b5629b85409da711ac7614ed19d0a042a767c0e309813b3641a87d09d973a1c0814ec98efa20d43dd83609d5314ec3918ea8908f212429d88470e8d) (ReplayFast.packedGroup 6 0x3e867448d749f3f03c40834e9981ba03b229dc6b30e323a6429d4f9d8dee38d429f46f98a021fd474286f909a6041a7afc5011ebd3e6e3518d6e9f330c5c6d483149f2f002c0e04f818a5a3e027cac1fb02193e4e1378cfc9f2306e42b34f8f89e62666358852d13311eae3e087aa9c930c9472442bf857e3ab27afc5290d663d7c76a4f8d86f603ac7174f8b8eca1872423c8470ff13e2674287fd1af53e1e28385dd07ad3e0607886b71f013e1604e80229f07113c24c4df98c0237e27c0c2cd1c793dfe39183470a753df616681069ef7016c4004f7986d614824cdc6b313353dde77b8e351af53dd61b6842e9ee7149429f4f718d6e39a27b7c5a31cfd3db6274812e9e6b0d1c79a4f6b9cfe1d527b4c60b014207027b3c04102a13d9636686f69ec717442ed85669ec3161c2fd85669ebf38d46bf4e698e3e39a27aec729062d3d6e38c86cd0e6a1bcc33687449eb3178c3894f578a6a148270ec42f1c3a10b26c0c0711b013d563e5878c9ea7177c386465b8cba196c2b34f518b120e1a41bc275176d1d8e3b188369e9f13544264f4d86da10d27a5c5811b0a3d262ac86be9e8b16341c14f3987da10d2795ce751da93c8634e86be9e3b1ca43ae4f15932e049a77cc39508ad3ba62888408810b184c04284029db70f943c14ea78a4a13bc23b836f1e2939c61c485890865390e030816e9b1f12346c74ddd8dba1c4a6cdc6dd0ea9269606484409347095c35349a18db23c3a2ecc5d90acd267e2c88dee8fff1f743ff499d8bf618c24cdc2e10ded266675384b0932f010c1c349958d4a35ba4c8cf1d109d261642081b090df025c05b486b9df212c2404c0e71df201d23afcecd0761190e20480858a221cd203ac52d1e89001e003899e80df0db407184be800f01bc4ce8007132e13fc0398809010a1184294853f0ffa3a1403a89a30c86038c17081028c8713fc294853f0ffa3a1476e89911d9a1fd43fd8e4b0ff21f6c29983b505c23ba21dac4ff0d5213141b683b51ce20ec2173c4d1021501d6003899709fe0214230853f0ffa3a14039880900ea177c28282e680df190c03789a28c87267c40480750bbe14b4003899709fe0214230853f1db61ff2266c51f086903960b086eb0b69001e4048085133e13ec23084911332149c29f87fd0fea1fe472e87db091e266c1f280070a3214cc4ce84cd13463bdc4c889951c2a02e44d280e5087d13364048085000e14cc7a4899c800f2024042899f09f6118424889990a4e14fc3fe87f50ff239743ed848f13360f9400389a31bba01bc4ce84a10a061acc6bf8991132a268405c84eb087e1ba44d280e58c8e2612037c0851e72267a003c809010a267c27d846109222664293853f0ffa3a143fd87d50ff214dc247899b00ea1784437886b0a0e3d2c4ce84cd00d6001c7218f2b0e1a1c4c38a86e11e4230ca003c06f07ca038c0728e2f06da366c20180a5014e18643088127000e0bd419944cd8a0e2024042899f09f6118424889990a4e14fc3fe8e8500ea1784173cdd70c860b9a1c9c6e10e25001e3ed806d01861d7c003843d022213341c987830e3620327a5c809010a3d264cf84fb08c212444cc85270a7e1ff403a85e11db7039c76d4f478a061aec1bc84bc9e8b039c35b84b09e871ba41aa875c9db713d474287e31c863b6c2584f4180ae01f279fc3531e7b1ca43ab4f3b81ce38f279cc46109f6039c7834f378512322279ac63d0e913cce38c87449e630b840838f2f89a61bda795c0750bc6390c1ee84e50e253ca601e803708613c963f081029e4714443a243ef8ace0fbc3298456900f17c42b585bf0c3a201c4084f1d8fba10fa78dc7191e331b343a24eef86261482767c0af1ddd3b1604e8db69d5f3b747118d7e9ce31344378810a9b6713441d84dad806e02dc009807c932b03e4097877d066a0d544ca89a51b2b1c8c6c9c6cd0a7526861ca8f1d1b2921c63548ece88a7180c22983f290db0b5c76248498c7e02ec6014085933e13ec29488091092266423f853f0ff61ff44028e4b0fea3b347428777010a268c6ee886d132e01cc76e89911d5e04bc05c80d7014a21c44ce8b5f0a66015c03e8039007a049c25f84c5063e136c35487390e7e1c5c38c8401134a0ec43ae838f0cb2266a438c36f1e3121b64cf852909f611fc29f87fd0fea268c6ee87f90fb601d443688710bc226844ce84a10a66140c3598d7f13223abc09780b91b2a13ac1eb86e50dd60de42b386030d21268629484fb08fe14fc40287770ffa1fd43fd8e4b10da1ac477b8f1913220db475783db025e01ac05c80d708021cfc39a831f0e321c7c4d28d93132902164cf852909f621244cc847f0a7e1ff4742880900ea05c46d6899d094214cc282808500ea177c29484fb08fe14fc3fe8e850ff61f543fc87db1b66190c79189a1025e02e46eb89910dc23caa6ebc0f1059a042a4d0c3350e261b2436e89a09b6701d40358db307be0db41c6839513360f946cd80c3087936b64cc847f1ce136561c683951e51268674a89a4909320244cf852909f601d44368871109212142398997133617846d68dd707d20e544ce89a508ae1c6431c8ed50ff21fec72e85c50e8a1b3436c89a31322141c78d8e16909314d4404899f0a5213ec03a886d10e214fc3fd87fd100a392c3fa87771342267442489a31bba365405c8dad132e))) (q (q (ReplayFast.packedGroup 6 0xf8c20250cb94fa35d43fe87f50ff6392c27c85271ebe286435982e11d5a1bdc51a86cd1c4a2a12864c6d11af9367e23b836f1b3e14fa863c58f0d7d43163948b2b0631430e1b684c492e301cc4b850c180b605ba7ecce4b0faa14bc30d8fd8a17f3c8435f8257062d42f66ea84c4a17711fc8024ea986423aa285cce4b216f0cac35987388f731ee439b50b5848e090c49b4ee98a1a3ba2859c0e901d6008a858c6b30c261cda857c5cb0bae39fa856c1c30a9e0542855c369094613aa854c01b094e3f02853c1a5078a012a852cd071a3210045e04c87990e07840e48cd4a147079c0e68cc6a143138425282630585427e02b909d806e01fa74fcccf19e20bf469646fb89e63a7a37ac6f509921bea84dc74b2133209c7e24dbf8dd21b8c1304d1183da36fa684cd111a1138f635b8e3c9f8714bc7e1480989ea2022757c5011d5d114e28b845290571adc4155037839a40da548ca891521119e2388466a08700e403d4f058a4a3c1281fc601207d3b76142904290db140443646998a023b7224fc49f0d31206e166881a8e7f163439f502d8e323962710c5a31c413b3e1f8902c837b02740de41438a6a3b3a03ac4f500e904c609881429fcf1c8c19d8d9288b7117422d839d1fcd425e37386e31cfe39b43ac5095894214cc849c52108a7027c229508b86ce15842a98533211540ce1f29032a1230c8c7e1508f89f613d448d4e478d6e391a846c5051fe921d63588d6490e721cc43c863b10e9422e35f84bc9aa31cbc2904d4f9a9e19c46a8501da03a2492844c0710a79421e0a081d303d6075a5dfd029040d2e8e5df81cf174542161b583691d013e1e1b383691f0d420e28290818a6612fa83fc505097d41f6487890506de248a818d0310c5a17f43aa473f89760e222ecc5cf0bb11cde39b850d0e7d3c1e27c8f068717010c2c4838aa0f704fc09e831a9f2b02647ca50798c1a159a401c1331005406e020901aa0ef1614020814ca0eb16140d3803b029905b60d0816c88770f9438c843aa0e70f4c03f46378aea18da0b6c5a900b605b2838c5f3036941be2d78168a0db01840b3506b8be21872834c05b02d5419e02d8166a0cb016c2d4816aa0c7013c82b506180b616bc0b5415d809e057282fc4251f9141762fb81b4a0b719d482cc5970b7d08be028822f20af16740ad50558cd640c2829c6230acd4136303904ca0a302743334f7389de3dca827c4730a8541362d78668a09716fc824c7f30f29411e3358664a08b16bc6f5504384fa0a0463b40818a0e0202820c0271ad940fe2c581f50c6936fe2bb903d1b7e187281ec02d1ad940ee1e38dd4a07315142a4861ca06f023410881b4a06b191c3a45033871e11ac21e4a9195222a342358a9c951311f4544446788ce11b45454a8988e2120c5444a9188ca11dc54850318bf618b2817c6570736115a816c0bd014540ae2bf85870e153cd627b846b0a7d213e27b85428fff1c8c79a47dd8a6a02d4093443b88e218ec26387450992133c29f87ff0875131e42788510fba39d421d84c70a7d40a60df81c50132083a813c03d0b060f341c34d099a1619e468450258c02162c0fa8630a0470e8c2f25021a04231e40ef8bc6a04307740f18b96a03f196424a8692a02b0e8c1b84c57a02a31e20e9c1d318ae2e940ea8b8a98af076c62b41d3978a31d40e98cbe83af407c0eb81e918b5407e5d681d1172538863408e20a03b24a42dc88faa037162c0a65019806200d40168b7aa02f0bf46624f0589de3c1280acbc703a6330a809cc7303be2f0a62bc1ed18ad321e62e81cf190d404613b8c4ca01f2e5c0f38c8898cb181c0df4c5598aa073c0e48c6498ab32cc0f08c54a01b162c3c04b89839a07245c4500b9742077c62a50098b16052a721c5af1c85401e3ac875b0dce39fa802c5270a7d400e05f80bd00453a1e27d848500e6150c7438edca00312547ffc693089e1a2a3f7c7ef0b7d3ff602284c49ff7011402484be9ff3156c2af86629fef153c3314ff58a6612f2438c7f51d0a14046bf8871020d3fce34f8ff18b0e1afa7f7c6bf0b1a12fa7f6c5b102dd3fae24c8ebb092d3fa66c3812f09ce03dc22c8fe787e2008a7f2c4e7025d3aee2818eba9fc717fc1f94fe18382181c300868e807f00fc02184be932b0c644ca83149fbf3a843ad4fa380823e8a7eec71f0e713f6e04b80c09fb31cd40548ee89faf033c5eb4fd58fe61e327e9c723108d3f4628f842c9f9f15c46b68e0f02b50a7e138829e9f9b1b6474a4fcb9eaa0dc27e4c44f092d3f1e2328fc587ca10fa71ec0e71c793c4e07b8f1295532aa431f89fc9f87184c38f873a8ec70e3c3b14f8181ce3e027e0c3f30a413efe29782be9f7b1acc38f83251c7538f62968e3c9c8f391c25847ab8e4e1d72147c4b10f560a3a7ddc7890ed91f8e27a852d0d6e01d43f188431cd13ee630d873a9f6f13d425847d3840a1f4c1074fb58f56392215fc6b3057d3ec67d881c903be07745d24fb19f622e1c0f18c569f6707240f081dd197d3ec60e681cb17153ebe0e481df175d37360048dcc9f5b01147d5c58f02a13ea6005801b01d93e267c481069f4f397c29f43cf8a5612c21dec3cf077a13aa2d3c5a70b4a13aa7d2c48b085d3e4e09a81c902853a2e7c98fa51d16339a7d2c27304ee31e27c9cc8d1f2634d2423c8470a7d3e8e2c5820102a1) (ReplayFast.packedGroup 6 0x6c856521d8076053a90dc18720794066028821b02b5304e80c8c1316ee00cc5c64c13805600bc6094c6d98da05f46274c7583c207740ef8bc4971731d40f28b8a98eb2e4c0f18c74a43318240df4edb8a72149c76d5217989a34741408c8c9e47128425286c4887f110421f84cf1e45485671286e9038a18243aa5213801a002c18481f1038615741314dbb880236ea723c3ad06e130c61878666985b07d487c4c0f985a30c41448c0e9b070cdc6c14e3f8a5a1adc72384c91c7d484616d8360a2531804709498b849a262a751cea320593c1635b8f0490731aec282883893471b944d14a9389f22a4a893c415224d182e305912890e30b5c43849a588ea2692798c5011e6136ee0178dba90d713d443547cf88c61f3a848c52f212110de21b8712a41f0e6c22f520d8d22107434550df8a52437c8bf520b8bc60f72904c69f0d89481e5eb81cd199d25460388950a09f13ec82752058c5210d2901c485109d480619887dca3ff039c78251fd8b1e1b128fdc719065624e61658938a3f30ba438851f7841637cc1024b8b83ce2e2a8fac0dd224125b6039896ca3e70a0461c51f1860a0b128f7c5870d8925ce0398972a3db0dac1b38434881b095c20651eb8e321cea749ce9302152dce0678b72a3d3129c2528260a1c3438469651b18e523de4219842f0b123a428d4ce7522fd43a61f490e88907120c8d48a588907120c8d851e780e20b540854e978e5a194c74b518589f645fa74bc3e9091a461474b515b88ca456a8f2c26719e1478e68383ad1a2547860209170a3bf0fb405151dd8c5210cc1f591290415476e126823913913de62518f78a3b30b7472851d7865634b28eac0e322dd474e2398a52a3a316b433151cf886a10c41f48498a39b14a471951cb88e610f28e4c58d0869471e38f91c58a5245fc8e1cd9d0e75458e8b187fca3831ff43fa8e9b85ba3a6a8dfc6cd09f245fc3fe87f513350e061c084be9deb12140398ef4a37b34b43998d56a3771f1440846f38d621bca8dcc5291d5946de8178e90a347147c21984910a3e468c0934e918ace0f8474851b58fb646ce3fc8ebe9e6b0954070475f88d61d7c79a51a9890646a28d8c47114a546be32389d8a35b0e6c27550ff8a4e43fa84bd0970ead46ae29280e70d6a433a8d4c46b14dd469e23b89cea34b16246f751a3886a1cfe023873ea3431ed43ca519f897e3c2c2604f2b9e561ef28cec0451b81466e09f813b058d418e0bd9062a33342cc6e45197827e04f418a5195808a43c28c9c5890b0e12f27bace750f8214fc25684611ee9464630781e71745453e296914e9c33018c70c40858a5e0212738ce71085d463e296918d8d6239ba37cc0e30df145668ac87faa31735cc1f9518986f6210401f8ffb0095461e27c917ea30b137c29051838a5a39ba3afc75f0ff9460631480b5086545fe2948ed4a2fb1ed43c64f9d89f23e727dcc5210c060fca752c0e71d493cbe2658f2e9dd3186c0548ee91f713c262328f08a2f7196478e44f386de13ca858c32b216145e611c89e289e713cc29584aca2d345a429049ff93fe19644fa51778dd638b28bac24d13fd45ce37284eaa2e307cc87b49478472091c4a3516f8662049a78ec6e906a23c727dcc52f065a3ee28b6c52f1cdd45ae6758c3b04ea31ea754c2dd1d5145a639490c522cf0c648b2c60b07e5458e3fa916185ba1bda8afc32b0e6d457615384eaa2b7133c77051599c961cda8abc243131d190e3ea8e4b0c85455608a8dc6a2a702b441a5151a17220c28a7c0e71c8d45360e48c78a2971c6438f8a38a2932cac41250d78da20b4c37b497d8a5e435a124c97d13fe09244a3497d846a08ec4be51478a32049a8a2d1290a41450e2aa85630d7d45066468c4d04ea33f207dc01502be03ec6e182c6a27f189c2c78208a27b01048784f498a9a3d2289dc5530ac21afa89cc5af035d448e2a691229aa315842af836b1aa144de2a9855b0bc944d61388cf4a2670b1415e86e504c5267e024899ea2631a0c3aa451389aa144a897c0451be13c5606e826282d314cc2628dc922063c520b3c16702d201942d8512d878e21041c3512b84de31c2686c6711a1944a605081c49bbf18040e14c6f827204f4102450b84de31ba206c13f04aa377a203c4070a16103277dc3c51df5345639483189a17345433b8d0aa24f16242ff862ca24b180431651238aae18b2890c04501d9447e38f8e46a23b1ccc6b0511b8d3a1cba88cc39900ee0f7288bc54f0aba1afa88ad1011fe1444e34e872f0a9e3c82888c05700f5256638f871912b1443e680828718dd44362ac816aa21706ac86081b0a1db440487642b785720adc27551098dd21d6a883cd1b0cea344a882c69f218d440e2c38589098944062a8855d0c592a4e27984fd152543fe1f284650c8e131c3a550fd8c8e02ec7e250fb88ca401287cc58b02a143de04c80b6a1eb186c1978736a1e705840d750f18b1e37c229dc6cd0a753efe28086d11f7d43be29990bd9b9242f2876c5870d7943ae66181dd18bd43a61ce845ea1cf14cc29050e58a663fbe7f78dc69afb1b4427c8d7ca1c714cc26250e1850e320a86fcd9d1cd143763fa8f64a1b719a434850d78e3e435a86cc6210acd407e80f868aa1af0c9c7dc50d580d614f2869c61b01521022868c0f11f41433e27c8ed50ffa1fd47428f30a19b)) (q (ReplayFast.packedGroup 6 0x18e423586c68f5308ec44747a78dba141485580ef25e22444071836706d6128c84685330a421aa438b87a7116213ec16d8e8922fd1e9e19182d1066e392412987a70f521ebc4218e55060524461b3908091bf13d4195914e91870b9493948ab8a0a1b84855488d911a245c46f891309f645fc3fc8e5d205a22ac3fd8e4b0b8a1c642948075216e244448a850525e5223646f92fb122a0b9448984fb22fe20143df9267111a230a933c7291ef214cc8d58910911b499c44652fd8e66100a97dc91325f64a6446152fb91be007c00c9245115603e41aa92f9818204ba8c1ce4b23054bde38c882aa43b069c90e4f8981ce03c41668f88a5eb0d247e652f38dc24bc607c90aaa5df14742754ed389ee3b4a327ca030672293a326ca730c7e27722a4c64d0a92193a976cffb029d436631390d89cef378c73b40338ada0eb401952eb8b1e4822974c1a321e140de2f99036a45303145fd4f718a5248a47b84f7d81c63b0e0788f7c934b269476152e7a1e21c2a63ac00918e92506038807312814b96099859d101943fe1a490fe9cd73b1c42687ad068a1b6473552e38dc2177c1748712a5c301f40d64e6b81e2094c73552df80d6375a96ec5051b8d1d2e36c874a9d1b13fc74652db86aa44221f7c4e50db60fba96cc3d30935362e6c5831ca5af0fac21a506583424192258c52d09614b5636f85c70e253d8636f86db0d263d8434852d38a0a0e4a723c0291c8d3ed635b80e700ea0b347da52d18a0a1c4a64dc18719353c9616d8f24896313c42584f6f8dba494c7b787568f9f0dbc3e752cf808e0e128f3c4fb01e2479a966c48f1df1360623f8d808fc31f8408452cb8afe1a0431752c9860a097a339c56f074e19cc1b891bb0b753bee20f8efaa093160c4cb4db58b3616fc8248db4a58f1fc432546178302185a8c4c01504c5185e2cd83ad005215d48c488030c2e412a962c0411c0f071c6e040338066381a961c1c70c094b062c28f66a57f071c01d8dc0a57b016403d52bb878e01f26e4c043070e37246f752b98b364a2a95bc03d1ea14ad62ae85870d8a14cc6f152b389ca1c2a958c55d0d894abe2c781c70a0a05442998ffaa55b46ec2e152ab8aba18d2954c7811f561b1490f84b31ff54a9e1d1807ca54b0c2c951c6a504c527c64f88a68a54313d48a7487181e221c24f8c23913e13d6628386e105d23d6294fc57d06e63d567aa8130a53b01840604ffd80923ff294dcf1309d5101e054861b080d11061c7846f08813c5e3238f16a1a70f948694e7d8dba39f26c1c2d31b05200602b88009d7b3af408152998dba3cfa378c46f1df90ed61da80e30206041437880fea52f134c7875295868243fa50cc7f50df526ee4dd8a18a52715342d186c50e15447688e87faa523141c771528f889e1992723c56f1c8d4a3639483530631491e2ce85f70452491a113c78f0f2e36d42a48226a517056c82485bca51315fc3164689a4c21a22943cd33198608a465051a3816a468a765cecb1da93cc63598f30a50b0fb406052838be60234055876903694a062528262a4ff2a0c11e89da940b08e450249bb847226ea93bc6b324ed49f604f80c0a4f714bc8694dc59b8a02aa8c5d18b0a4149e635986b714f149de35b891e95671acc35b8ab2a3a313ac30191d0a4eb180c22383f2a4e71b3437d511d8b8a01d2887ce25243231943aa4cdda23a3592607cd350de234ba40bcc0f102e443a630c28918c131ae139850a98c731ac136828318c531ae635827719b934069198d00a4e31a149304e0f804e05747078d6ca4df0c348a44da39b46059a936c21d0c95264632380bb13221d12770c7db1cba3b842678744a4d713ec74a51a9a35221124bec4f708ee25f46cecd9d200949a6294921189f63b5440287bf2421499e191833906c14996033816aa4c7068403f52619c721c946cd52458a5213ec7959244a3b31b348ec525f9a6231e40ea8cc2a4bb036c076525b9eda1d7292cc6250acd1d7e27b838f0ebd495e420919ea4ab15fc3864edb88ca401476d87f8a4a71b743ad52518b5237aa83cc4a3094a146c28e907892db01c44b64edf8b060e226d1c2b11b4507be1ea8ede83af004c005807a83a7074c0eb81ef03b22e1a927c67120d54936337906aa4970acc0b652498f2a1e74923c15b000a06d2922c2d11b053e7e1688f9ea48719647508f6a9d3b13fc74e511f8a5a447a7edc0571fb53c960738f2500e94906151825ca47f48fc140827519c548fe6198269185548f691e8271a47e30641388c68a47f0a1c1378c2aa47b31e461c827519cd48ee5ac83ad1a4948e62c68996a46f141c24d52358b021bf435f5233848e092c4ec5231802a006c060522f8cea19e46b351f7801602748fb522d8f2637c42c283dca45737cc1058dc0a453211473a8f72a44f19dc33a8d52a44b1a7c12f51818a6a0fa42469180a31315bc40183710f8a1e428b4c09d038934064a4824d127d31d600580c0937709344dd4b8b98ea2e2a672c3530e5245a2670d0931ed9132e26584d1076503fe27f84d101fe0eca63bc5032311319e30481c28a17142c6338ce504f63382285c50b18ee09a4680450b84ce142a911d1e915e53f9e9108e5f1fcd488627c8542887f1f6c72e843e9c7b0b6c71e51618a0245828adce5d0fb6191c8ad8744a43f1b1483f86bea15b07c4184921304c6) (ReplayFast.packedGroup 6 0x223a39cc73909d23cfa39cc353003e006497c443b8e7210ec4284739887623aa264c43f2365131e36e8e7a8947149c1f284c71dc21d143fc84c90a7d1276402877701ad10ee42d849d05c60d9c00883690032128c24b843b109222fc28383d907ae178c03d443b8e72128c44688dd11de10ec94c88f68e73157c2518497111a11cc2ad904f0ff61f5472587391dd24a6432f8d5910e60cc48eb4739a532242c421890e8947223417184a3253214a42398ebf0ff21ce446e88f70e32215239cc88d05c6128c294847325323afc3fc87a90ffa3a1472e836706d21ce427d8857116a03c41688d811d3a042c42f890500d6177c433c50707b9215e23985291d7e1fe472e871922b640b443e4739921e40b445444a3917a08e4440443b8a4e10ea24ec88d08e6216c42b83670022006427d887500fa14d42518f790e2e127428284bd10ca4bcc07185430ff21ce472e8905114e396446c473980e6008470886a90e2e1fec3fe8e4b1d0a040c294873904ce2d3224ec8570032223400f88b30ebe22341c788570a72219c24e920290cf21a442b449d894613ec484849d10ce090c450449d8ffa3a143fc80f11d3a2334168849d11c5233607882d10fd61b6447b48b388e623e488e8f7290eb216c42b850710ea4bcc434c4fb111a11cc2af855b0aa614d42518f790cbe1c5c2a187f90ffa39747428869240218bc8f68119119a22cc6b38d3110e618ec19688f6919b26ec4988e5911dd22ce46688b30c2a21e2466c61510cd21a60718869119a22cc12688a0919b26ec7cf88ee90d322d47cf88f690af0b8c446847310d2212445f8f0d0ffa3a1427d850706ce0da4979889d23ce215c2f192df07b922ce31d86d90e89212644684730746126417188cb111a007c00c888101823fe4424486985c622f4484824310d121d62488f8690cb14c483f44a38e520dac2518f5690b72234489801f00320304494888d08e60b8c46685291d7e1fe43ed8e5d10b618e47e2890d0a6a3de4394843f1269216e3be88b311e640b449a872906a6496a3d4c01f00321d7e060877c8d331ac44914471997a077462c42e3911a1a64171847110b613e423985431fce1fec72587a705ea128c6a88529231a14cc491447185c611c434c875f11620b9428086d106ce360c3dd87f521ae1bec354873b12351d7e1718eb50d311cee2818ff485c70b8c34c8929111a11c43af891f1af61fe472e873b126a1c8c19d9035112d1cee1718699125249143d388b288e30b8c4328699111a1cec49287a91252247c2388f708f5315842a982e30d32219439d86bd226e1ea480e887512351ea644682e30d32219439d892508e22a4c294853f0ff6392c73786b10f51249647e892f124a24742358f730d62460c3fd473b85c6223439d88fd125e2494235871f0a52213c48bd0b90ff51cee171888d06ce0dac48b892911fe11c4427871f064614a43fd8e4b21221cec486860f0a621264216491785c61c7c19191370d6644ec6b28e3b2039219634c886511f60b8c75a88fe90cb216c432888d05c613dc87d87f90fb640cc3fd8e4b2372244e05d889690cb216c171886524061fec72585291225219634c8909048608e443249159986073c69849139d5a243242dc69910a308e444946998d32216a3afc50321151a6634c88ef05c62144446875f0c7e221a3afc88d11e623bc23a88eb1226238c7b987fd0fea1d7a489c8f311d635dc3fc87fd0fb63b34489908b0a062362428c88d11de11d417188f311ee1c8c31d8f1910a239d491088ea922711d427e85b9071e269234cc2e3111a1a6447988f70d9a23ac23988f70e46245446e83e51225245617a855f0ac214d43978f789227264444349098a6a0d9c1b580b524091a664758529111a11cc17188f306ce0da475f86990ffa01ac03987f511b217841ee850311c61d7e77b875e8d33223423982e311e63afc3fe8e850d321d7e3d388a08d8f0d5475c42e385ea2234008855f003e006417186c70ebe11cc294885b110e0714060890912263d641aa807d164d244e48489111141242603989090a0e2362488cebf0ffa3a1427d8dd692130d9c1b4806b00e6482c46c485b90b608dc4434855a2b6221a429c4ef1b3d210e446855f0ab619ac31d865f092e3562363c88d05c60bd42af85610e5e1b1c3afc2e311d51b1e2398f790a663dc447141d3a10e074a1b1c50b06c6318463143638a1609fc63142e38ac21b1c17a855f0e5e0c8c4468f790a4614cc29a82e3125a248c4879245116a4bcc2838911120a41f47338ea702021d7a171c88d0d8e158417a855f0e5e3de4299853506461c7c171891b121224e445892f30a0e23ec1c7836f08c6224c19d871f05ea22341b3855f003e156c3238f170cd2071410a8cc885c70cec2b082f50abe1cbc7bc8533211e14d4191871f0dda0d8c8bf92451d2a1fe43fe88050d92134c26786d70da61f6c72e8ecd1d0a1efc3a4903510860d8432082c910a6215448988a91cc211941f288a7087a03241714853900a1efc1b087fd1d0a3b34376836325e6141c429888911160b8c0808ea7111d0b8e1c7846b1da6042c1d8856f05c63cb2489cec7108626ea488c3391131210e391863b0e911e9e1aa801f003203e497c46c7911a1b1c38f88de8d8f1e9c48d908f0dba49148bf88ad0ff203e497883550fb6141c88488f9025e)))) (q (q (q (ReplayFast.packedGroup 6 0x31c468c8fa317813fb60cd8dd09fbf3f5c5af4fcb984a07846064fa7839a073c5c18fa318912dce06a80c916e53e8680781e103be2f7a7c7c0bd1b311fde18a87f7063125de244847f12ed3e1e36e87569ef314c428284bc9e2f02ec78b449d893a3dca7bac72906393dc6134826d191906fe0df90c5038133862708ce09ebb424c0974f5789c2180c72942e789fe3b3474282e707613c9e1a98f5c9e33015c2278ee09deb19b48354ee98aea00bc1b848078cda201a770c09d01813b762b8818d1ad93b1e791870a9d7f14c475b4eb58a0a13aa753c2ad09d53a8e2c581ff0f013a5668f8e9519cd39b639287271cda3f7a74ac2ff19853a26638826b18d1367623e8d9d1f8537b68ca8dec9cdf141472486bb0e15397e8e1853e9cb31b0469a4e559bd60b1a724c5830b0212f242ac5b110a938ae028859b04364a2a708c0611fd937e67218ca09bdb1e4c2c7921e9bc301140a74dd9894e4a02574cae915ca05d455d4d51843a35426cfc3c71e4d360e33885f108021872627c17d189d36060f8830718c935de0cc90689aa316740ac4cc98bee326c33a85970f3a1ed43244c9b842e4172636c4a5094247f2635c03b034601ea631c7c9103e205481c85be98c3412c7734c51834a053a627c59b2031305e01e91a4982315c40bb859b0b7d2f161d1808297471a147e44b93843a418a361c4a50942160438286c2970f14540934b278bf6198a57bc4d70a412a4e2988432845f167411791a10c952a360e58bc49433071c0e7878116f126968c88ba3039a32e24d1c9a303be079c0e68c5a9347266c5c981c91759266e0e781e1170d1dae40788110f1e1dac7738001015526662c38f22932315342a78660926312142448a8c924b128487348df855a0abc97748b18902122454548ab89ca1d4c22b48998d62356a449c893179e35041fe8d4a88a3137c2288520912f343c696827f1ab5224e4498d5707f62f7a449c3f908022f5a447c5350865205e089850b902e223c76e8c11050630da1b1c36318c6142a1b1cc6b06c5223e40b8edd04f609fc60b488b812e049a444c3a31ea1221e0ab8dd90e8d2206188852090fb08e48ba484f874e1e9a279c88705c62254427848f11121234445887d112e224c27c84610a5214fc3fd85c509e6223c3fe8e851d9a1fd44408533076a0b947978e2a91032254171884f091e01cc444487d912a0b8c44988ab11321964263925311020d5443e9245110d22ae4438893112a0b8c427848f111213dc230848d111640143fc8e5d06ce004400c902d10fa01f403980f91156223c1b78b5c909f224c44a884f1162225c7c38485111122c644984f9112a22c444c82e306d20dac22b86391249213e44a88b11132224c44382e306d20dac22b86390e3224b444b8f871112213c3fc8e5d205a21f407c88ab11be223a496c52909f23e9c78d4925a2fe246e72f8f1a89e71ac42794895912a23bc11e8886912b093411c8894922f0eb41b94913812e113c94e490b812e47da484c4ff1de91e9e01a87a68a4714bc2914907806a4a7a47dc6e9221d23e60ef921a90a7149c4294857894e215a413c57d104d1cee0e7873a91ab07d46fc48cd8bf64b2a464c2a32591230e34d923488a7146c22948bd80764ba245ac201203522ce0509164907314c441c48b1a10a0b8a44ec2390462001a446c4ef1ee921d6303914490e713ec7d0486989f6434242fc1a9214d216e280899a90af138c8504827806a0dd2220c827088121560b780651bd921460d09068909315342ac86df0b9e4b4436248438e56268a3d4c5350a6637ba3d3c57d1f9604c23b1c5771ad91cee10a809120e11ce613a827919190e0629883808df31be40b9817918d91be637c818319351be6627819118a11b462a792b08a87404460c45398aee4102291c46921a5130e1278de102b111ae1d183a08877354c6ab866d1ab10b8e171843b08d6232221dc46b0876140444688eb05ca1ea445886d10986148c48d80e71331148e1b38533098a3de4354872921ae3a8c49644c3916203c436888eb05ca1bb4280853906ce15842a980e30d7e3e3c48d873b05de1acc47d8e9b15ee1d8a235c43b09f20b8c446836706d2148c45e82e508d6150c03585291daa1ff439c86a90f4e231428183dd098616dc37c47a78a460b8c45e843b0d621ce621d84f905c614a476a87fd0fea435c8b0889d0d9a1e9c46a45438a520b9427c83671d96038c71791ab118911ae45e82e5117e11ac42787fd1d0a3b343fa838f09f201cc77a83b102063cbc25588c50a660ed2291c5230a663de438b843b0dda422c28184dd0e7213e4446801f003211cc06085430efa04bc3fc83351cba364c4828e871169148e2918849108610ec3668f790e2e13e4446852910a2223c1a08473108d21467bc871710a1210e21d88490ac21bb42a986bd0e72238c3588843110d214621d86b10a521b3427c8ed51d6638ec3fe835914312126291843b0e7223dc49186991ef21c5c21d888d109227c42398f071c76038c196920110f121262928f790e2e10ec27c888d122e43ea421c88d0abe156c32386691ad5148e39c85350a4623dc487888d087613e487d87fd0fea007c00c869921ae1d7c45a45238a6a10ec27c888d0a46237487d871910aa1fe2291c43b0d9a2234421843b0a4613e476a87fd0fea230a421c907252a) (ReplayFast.packedGroup 6 0x41b476b896288f348ec697446788ce2a3c23c8a9a845b2ac414c822d10fa298c51989d715021ffc4258e4b1f8511561ab8d1f0c8a293c8d089d6845b08b414cc87d14f908b658182990dba08b4696863f01f20d5496d812f08aa13ac2408507151518fe581863f14c627bc54587b10a0e347c0958ee28c7f1204696422d85321b74581849b246e3b8c07c812b025208b214cc2991a5a18fc1aa8d1f0902298c51f833913dd18fe2408a630c7e2a8214cc29925bd3db6531823b13dd0a6607c92db06aa443a116cd1f025e3db45fd8d8709d203dc32e875702de1c946508265045a0a6467352df90fa2ab650b8a7f05ae4bea31fc2e525f518ee31f863d0c7518fe556863f14052ac624b8d2d15622a7c2348aaa9563125c696848125bd293e5278a290686280a54ccab106de2a6297fc07312dd4bee1778d02a5f3039c27a83ce8e3b084410a82170e394bc63058520a5d3126c69652df892e2a6c23a8d2c9517126c54584871a594b4629791eaa597033c5ac52c9840e2efc6fbc60b1bed1da63b48c9a9f9719e42b592b89c37154470d46098c121cba60acc1503923f2a6d9c07309fe3b347428db2a567464c90552b18e324a824fac17b18a50a6614c89b88c7718ec4fa52ab8aa24aaa954c3491341185630a861b14c93d361f18f4ca53f01cc038895aa35f46bc94ec63d0c76274a8d7d1af14dd4a561a389b2a4fb0f8493e51a1868e0d245044db39b663a3284dc6e504ae0b026fcc64708d202ec84d49c981763bf23d8c71b0672282239bc9c913751c766998df917f508a62fb804f0b3a08a40ad91a10c911c6e19b833d138d0d3638e871b069a1b3c37a87370f6215ac405528b847226e2940c3bd0bc9252611c8948a4ff43ac21647ed8e3e1fb211ac235246549f67c883188947119425151a38c52468a502ca0524fd49b62ce926c9c1f05d4707464f8a36193a22dcfb308b53bd62b58ef49337079c4cd49178ade245a8b2c72922c93b760138edc9dd3100477448f98ae223e277dc0431df513f632a86510cb20b8c2b343b589fa0ed293ac0ad0c652236292888c87df1b7c1f746899f661a228d1c519234549be198926e8c9f145c93a46458c8a193a939c58f2551201e2cb8806965b031459652678e521df48498f1c97fb03145fe51ad8dd646b27fdc03f1ff6082277ec3e51df949962cb8f2ca1730da41b590b8a4bf3adc77f4efd88c63bf292dd2311b0d496632c8d9a9ccb39946ba51b5847227da553c6e1154d3f1e23291b51f8d48fe1a089b0a46b1b841748e30a44312848c98de4a4370b1c1748da2a433116417152178b4e1c2a905cde30c5d42462399090a3ef1b7c36d90d8a2af08e48ab4f5385d23d4a322c34123ed1906320864510192a9e553877c92730b4449c520589d616c493251f78676271a7cdcf9b09d5475e62086771895463632c883ea0a718ac8294a05849a2812505d18d14160cf44e5435d9a3e0d7468151b38472090c4c651919e7e460c3738daaa31b0ce419b89bca3070d4c6c84f6d9eda1d6a8bacf3f06a63db28b2c35306393dc61038f71041544f6103913d041519ce2cb86729c9b39348bf514f8ab2453a8adce7f1b35272619b833d1391453e2ae8662a1330b447648f9e9da3189c2eb8692956b426478d42a189a63b420aac15505412aa67aa8d40954f423c27549f996ea03345eb49f3955227e4553863d13e52aa65548ab493f3191c31d89f8a29b1b7481590309dcb0b7c77250ff8db243fa759ceb304423c6a8a2c5df0d21110632380bb0881425e2d187129cdb39b484b5137a432366a72fc5290e3e0c9472f511d864649a2887c44f025d442628c851f085d248e4918921004543ee01b807c8df30d547368e1482f305e437c50eb8c3e4962221c4cf043e110a873ce3521ad434e2c2858f0e21434681090c59f2a421a85cc45f05c53cae0718e8c94c3107c1074939867e13ec1b08a611271225e44b8d2d1a1e09ec13e8c83232a3102530c50d1e5527b64f68a6099c31ca41a98f3f19c236424f6c23913d942ae73a9184a12302ec21e49859ff626123f6c7ed108a3ab2847c06309be1484228927c9eab3d54413500b84c247a435285209ee301040a74ecb85b60b344a64d7989f63b2a571c2e11af111c62388ae303a2423a571d09118e52b767b88ce318d20a0c67e4acf959e2b7413c8ae29ee33dc463882771a392e265c4900aa1432f7413c8bb89983136426d85b497db33041118bec974b2e9466181e31761063e0c78ca30426324a0c7c211043233120bcc179214205b40c18173193905e6638818f02f22cdc0b68c52a14f4284638818f166d42860c28183169d42460e58470a11f072465e5087a1d6072c8a64fb386d20dac22b82e298b7497c7d981cb03ca316a842c6070cd1070e04c81c2a0c7418c22b506b89b24aca831cec51ed2116282ec00b21e132fe34785a30d252e960e681cb178d2a365d28cbf039a2a3265fcba5197e078c5d64ba583ca079c0e78ba48d4f16142c58ffe8ac7158c372802304b21a9a827c03b21f1412e27c853ea05f0fa48174baf975e079c66a5033850a2f0280ec1cd039e2e0262ec1c903be2ec25cacb95039a317260acfcb039e3052744d23f1d12306280dcb97039a317a808d217201f403c14182851831403e619828d18e140162c78f669ff332ec0e481cf039a)) (q (ReplayFast.packedGroup 6 0xa0437d419f9a6231e40f0819f1a5a08a4349844788fe24c2114d0271a4a0fe424287a6833f36b424d84951a6200dc63c8439033e1a2c32984470cae08a41038bbf0a7234941c28f0b124a0c4c745453997f634bc6988c7903c204c43c2878f189e3284834819d0a91067e33581e1204e1a146928d33026217c43c287f124da328402d9262826b02240cf804116b2042c09a81710326053c6974135808204d40e390f7122904d65ac81350ada2d6429c83a30e3616ee6988d2f0ad619e40208097016e07cc66185f30b3a32844898d330d16416c2cb8217092e203c21c92c68b3b08442cd85bf0fe6492229cc5bb16b108a6800849a826b2d64698856d16b21c6c5ac8efb1a4a15d41b28041012e2e8c05b8d3303e6330c29c8217026a17c43388b930b3a08a43c887950f1e20343cc879f0da61d1c127833b24d514e665085a9033637aa0cfcb591a6202240858c790aee06140f085390f1a1fcc0cf83a301922fec2ed8d2f0cf2416c6088d331942244c2b645db8ada07840c283a301922fec2308efb1a4a241c2778f730ffa1fd45d18d330b6e07840c2853901922fec3c2878f16062e4c65085a924a237f42ed85e30bc203e49408a050d921bca0cfcb590ada067c2ddc49b092a3ffc38d45499a06152463c419f98f234c42b6808903c2061429c87850f1e126c3428d33172632840648bfb24a2067c6818549822647ca116c66d20b1022e10a821117f632840cc904481130224692808b178e26841e3822c845f0274412408981162f1c4d08089007603646988111011626841d18089178e0364698822f07a634bc2b78461005e0d9408584d5198604d404681ed0a4e03145fd83911a6619d410b85f70b2e326c664879b10261f1c405905b0b760dcc36981910d5a3e7226ac03b185903661d188e90aea3ba40f387c901a607b4062881f1a5a02345fd80d9198502264d08bc701160e8c63c857d011234c40698d2d07a634bc47c81870f1a1fcc06283f7a0b62fec69983918d063f220f6c02f1b8a0dc2044cc79005e0e8c4748ee903da1f243e5881f0ee202ac046808919862fec11680d987a63c646978ef51a65029e6f58bfa81172f1c4d0808b1a4a00f4053408b93422f1c06c808a8223071c87c40d98076029e062808f9e822fea045ca430cd60e445e389a1021631e4810857d0bd61e143c5878d0f0e1e243f8876f0f921fcc3d080d31a5a1a1c34184951a5e34cc21c81870b2e416c2de83a509ee03145fd8b01160a480c3fc87fd0116149c1fb80a7025a347c1108549049e3f9c366874309aa1e0c06c8110811700bc0628bfb16022c1405588270116023c2928783025a17d468f82210c9517ae63c813111f205c40c181731a5e340c650857f02da16a42f582a50e0a3a2a1c8cbc7134216846968a430722125491489a78076015c7ff81a700fd0e4652185a1178e2684035810b18f2083c698840103ce269c27b866b1a5a15d424a80c5240610e45fd87fd089e3ffc7668d330b6e17c46c183b31a2220641c88237258d290e2d092e8947f066483049e38b46069c76c49a1a5962f1a4cbc1c70c65251e6968d310d260fe44a349718b12265a4a3d0491a4918c63188601210d23a61fe84011a5a23961e38d24909734cc78c8bfa8fff2c0c698891503ce209404c8bc68e3703245fd4235846a020c38d8b588e3b033c5e3471b849a25c22d0c0d3178d15b606a8d2c845f2f1c116c0d31a59054e65085f1045d042e2d0810b02a638943be856d045a1c6c540896300e22d6488887191f1a4a8453a471b928e15b61a7856d0e3a4b8c7a98f590a0a1c6c7a28d248e3b0d3c2b689d71c4a2a0453f86cd069e347c1108f1b0c7f21343fa885a8adb347c712856d25c63d4c7ac85051e8a34943ff834113c515b6712823913de280c500852f0e321b348a8885a82ab0e8c24a41538b42042c51f8a1713ae055431f896317f6054c05d822d194229b4837883e82ab275c55692991502298c50b80f1142e0d2468f86d90bbe34bc376817111ca23a4335852f13421c74425884d1986392c3d6830f1c664b4467386a90ada184434b870d1e5a0b240aa4a3f821628fc94c928b047247ec50145a190fa168251fc2db25f5168653e823d13ad01562d0805502b527fe6278ca093c72a6455147b1889e36aa38dca6314ea0dbc52b4249849229f4125896288ab071c05b422d81062d6403892fe8217042c11684550f621154540871b13ad115622a80f917f604bc19a89e30472251c4e38a030e46032406291d916b22f1c50080370226046c7ac8f531e1641fc3ff8d2493c7275c10d80cd046e02ec06480c5194234b44b18a6d16b22f1c0af848f21f51ec632282228e3728cc1a38223825a347a085c22d0cd6042c07c83550d8e4b6c70a86e91a3e196482887252336330c27e82230e3634b43418915128e08e44c48147040d1c6e38d8339147e11a4521471b93de11a44ff42238426275a085c22d0446042c0968d1f0e361ec44dc410b84462fec52782390192271c4f189b909fe0cdc07882d11d92042a527c22317f646341718243128e2c0c11c80cd019203144e38891137226246968b59178e0cdc168807700f20f441df811b015a347c6818f1318d6365c7f192c88447275c5198a170686347c0968bfb017629b432c82231a651ffe4f789e306de27da31fca1713ae) (ReplayFast.packedGroup 6 0x21c0668d3317f6024c66180958be608447c59248812702d4762403198f2000c697818700a21a4c6988d2d004e022479481e100b600c40498207126e0674066810b025a2fea049c5af0c0e38a45df816f1c4a1982018c02700b634bc0c38d2d0cf607842bb808907ea34cc92688070b2e20741d183a700fe1e244098d25033a1d8c2de8d030062303c39f8c388007014469685a11a620144696867b011231e40f0857707ea024c6508173010e34cc0668bfb012a330c2f982110c3a206440e87970f1241c40018762812b04d4762408782e607842bb924d043a206440e878f0f12415c000876280ab166469640519a6231e40f0808907ea01445e3820f005a015465080931a5e19e40c388f91a221e2c2f885f30ede34cc66180ab010e36da02ac02d03c215dc013808907ea05cc3b187850f1a1e5c3b2903700a9024e832802680ab0314927884b198501466988c7903c215dc013808907ea107c692803500a234bc33c81870ec63d543c684a90eca1fcc81c85bd0dda1ac472c405198f200d469881e10aee2c0458285b7012a32840b987630f4e3d543c2878d09e21e3c3cb8765249e34cc0288cc3040e084449b907100aa06a400280931a050146230806b16022c1404c8f1917f6086c028901900aa055c2cf83b30f9a1fac14e829b1a3e30c4673409580b606841144027804e2d642b68089084a1c72013cb590e3a34c40138095038e24547148d330c0a34942ba8b5901120fd49608d2f032648ec72391bb045902565ac856d1a62009c5ac808907ea107c6928575012a34bc33c81932476318c72340959a62029c69981390b0a1a142d1809482170d7400340958826108c58180c917f6113c17185211cfe369a049c5750f0a1e2c3c787970f92055c838874706ea0a5c14a8093012a14b438f8512814f107c692857507ea493c40c881d0f1e1e5c3e38b931c8e328469785a9033641dc0f98cc30e76029a013cb590112009c38e8c79030a0fd421284291a5a34941d4819f0f4d009e5ac871d01120fd46988c790aee07845ac8027030a1d8c3c68765249e34cc0858d2d0cf618742f98cc3016a38a2085c08907ea34c463c857703c22d6401381850ec61e343b2924f1a661e2c3e487850f2e107c69283711c8e0e8c697810b026a3e0c5fd873b1c52330a09ac0b50111042e33586850c3a17c469940b7a2522e92048c68513c502260858089026a05b4048820120ea34bc45a8199194205c401b9171016e330c04b927504222fec3358c4f0f2a1ed40f780cd1a5907be83a8d2f0b1640ec0f78d251a6615bc6c48db508720552048c16d012234b401b82b3016e025c2cc42b382da02446968c79006e071c0fd80ad19860acc697867d030e0fdc2fd83f907460e446928367071616243d48549194214e43164549830e08442a445399606016c29c85988a9315c42cd8c11101e20443c7878702b600046b64539827616bc86c91990d3a424a1fcc187256e34941d3839087ef34bc2b881871a5a34cc34884470746416c40788110f2e1e1c64d80031ad90ace0fd8cc3038e00dc58190271a4a0acc6998681088e0f041ea83f902e2060c7108d030e020fda1fcc4470746409c1c88d24856700dc58182b307460f041ea839102e2060c0b98d031942492c1fbd2bd09d50e4623f87a6856700dc115817102e601fc02d8ca084573e4c3c2878f0f2e491c1158ca117f6068484f409198f200dc04890f719860e4469986830c6502461598d2f030e118430780a5038e07ec66183911a661a0c7e4849b17f60e8c1e38215012234947c989070f4e1e142928f730f2e1fec0da87d50bf210221c8c2b31a5e15c40c3839107460f1c82d8d2510221e1c7c94391842e0acc6978675030e125495b84391a4a36248be8f9285671a1c96c416d9f4605b20f7c683133905b65ac856d16b231e40b68d2f03de0e8c15990c51db90ace2b881850f1a1fcc06483f683df31e42b88b59030a126c3418d3312e2349491d905b10221e1c098819f8192071c843912917f505b663c857f0d0e05b40e3863082db3bec692857d0d0e126c1d18461030a183c0529041120e1e9c3c285251ee61e5c3fd80c90faa2fec204839107ce34cc64d8f951985054e15984ea826b022409a810b02da054c90e8d2f02fa06446508d0300b631aa0a9cd3102a634b433d803722e2330c48a85f3033e0e8c0f78d2f0d2615ac2ce8977033232820f7cd2d1a62409c0d38d2512ee0fe4347808b1285067e0a98d2d088e1a4c4a381a7090a25aa0a9c0371a6240ec692857522e2330c48a815307460f4c2dd8d2f17f619e439d8db50f36328440985bf0b2a35da0a9c03722e2330c698849b092a10e44d38bfb02a61cec697868b0f36195c3b08d7713fd054e33581a720ea08a434281f300b634cc943815282db04d40448b0318f2067c0b88183030e05cc6818d2f1942016c0b6924b056207bc84e4229806e41ca0cfcd3118f2078409a80890216067c1d182291a5a19ec29c8d25204e1a4c2a4847f135515266988c7903c2067c1d18d2d0a723494813869312ee01dc1b38037040e02b409e80230a9216660668bfa8a93078469685391a4a409c6978b0308fe201c69981130236414484983131e0514e61fc87a684530e8c0f0857708c20f1c1e98d251a5e04c448386790f1a3dcc3f987fd0b7e170c3fa85991e0e))) (q (q (ReplayFast.packedGroup 6 0x1b4e369873c8edb1b3442d4769818a302a3b1c0c501a630123a6cbcb01a634da3a3c073090e2d7a31fc52d0c7d1d0e07885010212388c86447218e2e0c7216aca1105aa257238ec2e114cd1c6e1668a1c8c9b46bc326470189424aca37dd14b25411bce5be827517691b5613a8cee8da721143e080748d5b155c2ac872e8cbf071c19942af855e3a9a325c52b0f9d192638c86cd22a23a6a31fc52f13d916a606680d316310e46366863f1e210ac61c885a882a70ac40a946338b16080431a457794c615dc23b846514a518c601489168c0b1364272902a8bf311a423f8a6c8bef27448d389d68beb129439281930ead118e5488a97153e118c55541938ea2064a2f5c0df04b916a66938b55075a3482233ca8908cd167e2cf85a88bb700ec6f845bb8a0a1ae4385436986d20dac90c45a996e203345e145a1889222ca2cfc0d3018a2fda2ccc535024d165622b88ab07363daa2bbca5708c629b2045cea1011515b62c39254811f00e4047453988fe25721a3c34715010ebe2d783af1c4d07060e381c08a270eb49568e4689ab0e8c24d44cd80b220ea237c14b1b82153c7cb44398a0a141c6e944238a3237d21fcc51909990fde30185ab0e9a197a1d7c5af20de0ebc0b543b38a0e020a1d7c0131c4a199a1d5c2831a550e9624388b087230e4469183af16a50e461d383a916ad0dd623d847f12dd0d76151835683ab075469442b38b3615c42de8fd520790a7626391368537128475a4297872e0e6c24a429593d611cc4f741d5997a07546394241890a11bc54d42358c06056a116c40103d908ae2cd85bc845338bc6c284c484471ae4718421b8ab216ac9494215842a08dc9194215929225920f7d0b5113a090449f41a190921c320cfca171f0229d20c9c88110e9061e789812e82db16ac334415b8236462a028c05116aa0334594414d835616bc885413586261a941324133878a0e22085c69d0622182206cc2e9072502de41a82c281571b8417540a79f0229da049c4e10a3a1d52048c24311dd023e6e6807a811716d47b54089810e2c840628b28810f03240678b7080ff2fb410b821517f1014e1d1838680a303540648bf68063046c2904027804e3eec098402d8a6a3ada013c02d1c11001629a88248007088c5fd4001800a34b40288d2f00a600c400180270112168433e83f5085222d46928171033215bc1d38ca10122166c66185bf0116203c408878f0f8a056c000837080a30144029c00321a231e403f8d2f030e0014696800301120fd4029407f98f2000c018807f038e233203fc089004e000c01880051a5a021c66185a100fe32840b983f5085200dc69281310f4e1e141d18227011d021e0028d2d00063e542d0407f8b462142018c003004e00c40e3904f21a100c60028d2d1a6619dc0018027011200c40288d2f00fe330c2fb85a1085222d4692817103320e9c2b7859d194101fe018800309aa009a018c0051a5a000c04483f518f200c4697818700a7034c5e38429109e3492018cc79000a34b42cc80051a5a34cc001802701120fd40188ca102e6034c5e384291f2a349466187a7074608aa018c053004d00160018089084a2f1c9148003000a071c0448425016d00160018005004e00ec0448425178e1074692802f07ea01fc69980311a5e15bc0438cc3011a02ac0f6876d07461d8451f8ca1189e023a043c02700fe34cc0018089084a024c5e3407f800600142c58027007602242128bc7083a3494017842108220fd45818055198607d40a681a3021622040de922880ab02343b480aa800b000c0448425178e1074692802f004e0fd463c90210afa00143b687890f8e40542f54005800a34cc0018089084a40845e3841d1a4a00bc01383f5018a02ac5fd808d1e32330a002c003011210948108c79178e1074692802f004e0fd402a8d2f030e19d447c85970f4e1e143c5878707461e3c3b787a1018a02ac5fd8005011a330c09686011a3e08840ad824f19420d74709819d0c5208d202ac003011210948108c79178e1074692802f004e0fd41e985eb0f0a1e2c3c7876f018a02ac5fd8005025a347c1108053194205cc82b405383424942001c0531a5a16840298d2d1a62021c697856b0cf2000c013808907ea015451f8ca102fa166c05380cd012a2fec66181f31d8901560448055038e14d43ff40559a6234cc2f88053010e34b46978679004e000c04483f500aa3bd440c87f100fe32840be926d08de201a03fc03b03324442029cd31010e34bc2b586790006009c04483f500a62f1c0f3807f1a6628fc650817d0b36025466180939e3248a203fcd310112009c001808700a62f1c04981e71a5e19e41fa85f10b2e3bd440c878f0f2e1fc403f8ca102fa0874627924724da056c5fd8cc308720134770407f8076016c0cc807e8127009c06c88e480a734c469783f50846107c0298093014f071c7148914812715ac33c83f5147e32840be859b012a330c048c1f31c51014e6928d311a5e2c045828d330122328402981c70ffd014e10e817d0266165c2f883650ad619e44038ef507560e9440c881d0eca1e3c3f8854b10261e946a8815b0c921b5439085bd049e0cfc0298f4f1b25024601d805b033201ea043c00300a34874013403187a60242001c0511a5a168463c80031a5e061c0288d311a5a19ec0f0857701120fd40188ca10b36) (ReplayFast.packedGroup 6 0x1ff43fa87fb1c9645b486b801910a6231478e88ac803322fc78e88a680231ebc0088021003e0064491869910a624122adc3411e2112c644a83030f5e0b8c31c865906661a6423f892c866702443d785650ac2154c35e82e306ce35341998d5b125a123c83e433388fe1eba181c565060608ec49743038f5e159448f84ef01222434171836b22fe1fe472e8303259a23fc93b88528607159417186390cb224d438c83410e91024604884f305c6460444e40918abe154c048862f0c1e1ebc2b2801106d614d405a83331ce211844308303123e23cc446884522bd0c0e2b085650aa61af42ad85e51aca1ebc29484f90a7e1fec2e28e4b060623bc48e88fd231e12c48ea88ca860716e412688d881230c0c04848618aca49da3b4c76917c51ede60a8c5504f2321a2b2c5650f5f1ebc47545658aca13ec8bf87fb0b8a1ebc27992f511424bcc282807511c515962b288f70f5f08e42794565912a15842b2855309fa42e40969252860702d4181433385c60d9c1b58535016a3e92048c091000d0c0e29a91ec84172a34105800681230914048420d8d6e214a0e9c20d03a6001a0dfc3eb1c39001e0df800706650b6619b825306c21edc3de87af1cea0c0c76a400790de001c17a889d037e0c7c4c482d92366218c430834c90df4a6400382d922ad0d3616d84fb22fe20143df83610ffa1fd43fd8e4b0a52216c35990b71ebe0d32287c0e325b90b4627c90e7230d06fe43987fd1d0a21cc168850f0efa02e40df8937130e14cc16c89890ffa20143bb887701c6049c052886f135201cc24280d690df3e3475d886e90ef0b44287800705b606fc49b89870a660b6443b8879020601cc4d48981151626ba4c0c50301f212848bb877d0dc20a6c7a383e1211d24de00382d9131214946bd87fd1d0a0b6c8d580e71af226bc4118ee500e61aa449b8e17135106fe28782d106a23c7468a8607130212840df4981931239e44c341bf8a6606fa287c0070a1e260488e89889303143c19c82d9131e0b444c0898909f645fc3fd85c506461e6485a80750d66261c8d9850505d2177c6ee49818672262a439d18513111016299882d1b8d0b4620282d1000e2624922850e85a31014168898909f61ca49468f69124a260a202c981000d0b4616c899305b22c044d7800705a203c44c484fb121226a42838b05135a149c6ba847f10e61fec07187d5131a029407389870a66371c83f86a906da0cac20285110f81263616c800705a226240788b05135a21cc07181270a662632582c2d9000e0b444c480f1121226a427d917f0ffa3a147cf80e31d762632580cf5f131126364c484fb13073e244c34977859a21a2287c89d13050b6600382d91312130627d85290c910b6600382d90472263216cc007131213ec294917f0ff6392c28789890a522c044c38505000e14cc26080e3160a48d449b82d912ed2c164c484fb22fe1fe472e902d130308e44c04b01800e4bdc4c44ab58656340a4c4c89d1311143e3548e628a1b12ec74443038a1e1434181443f88e613ec21f8eec8fff01cc90184850ffd261e0038239130d24c64988aa6922b24540e581e519ad08ae1dd83cb09d505fe0bf822a956304f47c8417596c605d4654466f8cda19bc6a94aada44e358c33e8d58954f353c33b867b1ab924c633a867d1aa9033649880c5019a2ef2498cbf301a62dba2bbc9310aed2a8e1f58432928f1c644a3417982f2419c8534aa18b9e43ca54bc6df212d08b62ba822c888f2d0c1378b34874b111c1d28a9708f62a7a54cc5330162044c8cf4a918162454a547c0e315173a143fa8f3095130d246fc47718ee203240678b7494c337dc0e24a4f86c639cc28547f784fa313212dc7f707c2008c18b825b24f9292e7f28d99030d23e628388f89487020c888904318ed06266428d1303122d8a51fc5270a4a27b250cc0e71af127fe3f18a248d57153c0a386aa810b1aa404249f5a27a071482e9028830b405c675417382e606144fa49eb96b6033c5e549e396d62d742558b3282e72cdc0b98b389357107453049a79d423cf23fbc01b0fed268603880d6933b2f7c3998be2933745fc71a876c92ef01c46bc49718c8e2ad24a4c26106c5251e27d87c0922f092c48b463d8c7a3cca4a1c34f232d132605d84c8926312148e94917847a24fa483cd3705f2333a47cc6df1c5923a626d86e31fdd23966c38262919b465c0798f130fef06dc3fb48b9890a36ca357c4a11d7d1326239864709911aae3138bbe8c831abc35586409163038c86148ab9a1e0a4c69b47898a521e22326c66b0c9921461708ea4856705dc159484b807a4aea2a4c1c90a9106862e781a080ab073402a484989c2212a36dc1e71091119e8968d9e86d30da47f4446388ce118a0f7c1c703dd16ee36d85ba84471b6c111484f81f22a9a37ec6fd1ec11cb63968d8a9097135c76348499432266a41dc6df1d81209e4cc92b4903f149c7e345638ac2158a40ecfaf172920360be8e2a901721247a448078b6e132a3ffc2e70ff91fc62398a5e8f9f317480d47cd9cce292a3e5c13f027a459445c47c7827a3e1409747c18a5239323ccc5290f310a76632829c8f6b141438547a18a6a497a3ccd1a91fb91e268e191868f0f073466b464b8d6a3472278c4f10c951e0e5858b1508022b223b8cb2d16491dbe5ae8b2508022d9a39ec1771671)) (q (ReplayFast.packedGroup 6 0x2a467688006951b071c8314a89838e401253ec1c71fd9293e0e38dde9497071c73b489d913a001a4d7c1c7233926b60e38dd09353071c89449a7838e49ca4c9c1c71c3d263e8d18006931b071c6e5498b838e3d9a47dc1c711f526260e38c66930f4604003490b9216001a4c1c1c71ed126060e38faa926f071c78f4935838e3e62499d1dd000d24be9008006925b45bc003492ba27e001a494c1c72291249e0e3900c9247071c83a47dd8fba001a490c1c71d89247e0e38db6923b071c8044919838e3f820dec1c70379243e0e38fac8f03071c3c0490d838e38a200ec01d000d15060e38540920b071c6d446238c46001a0ffc1ff000d08061008006828b05140034151838e0542101c203000d07f60fe800683e707cc00341f783ee001a0fdc1fb000d02d605a8006816302c400341f983f2001a0fac1f5000d07c60f88006837306e400341bb8376001a056c0ad000d052e0e3814a8c43188400346298c52001a31ac1c70c69083e107800684130824003462b8c56001a0a3c147000d189e3138006840b0814003462f838e18ba412c1c7104906de0db800691ff03e48bb48fd89ea039c84c48f790de371a47ac719065638fa479c4691bf2133c78b48f1914e1c42477caeb0396072456f48eb8432185a010c46f0041238e69481e118e5101630381948023004420248e180222a4246ec011156123660088a4a91a3004480148cd8022269a3e3c0110f8d022e008808a8b2b00442ca48cb8022401a05bc011016d231e008929a830f00440c348c58022456a460c01124f922fe008927e915f00448fb48ad8022414a454c01121d51be600886f8914f004472948a180223d5a44fc0111cd91bf600886fc913b004486c43ef80220fba44dc0111edd22560088f129123004473e488d8022498243fc01124e121ee008924290f300447484877802246da206c011081921ce00890ae90df00448594835802220d22ecc0110bb1218e0088f628cb7004432d482d802220b241fc0111c71205e0088ea08acf004473f43e180220f8212dc0111b490656008856680470044011418b865e47320c4c189032a062c0c68b4e832b065463841d3902e293c28583631ade1cac06e80ed124a096c0898f6903a5205e008825b149e0d8c40b81d3061e23321d5c83f075631ca41fc27b04fe3202241c2df1d95096e0088107149e142c1b180dd1ade1cac07685330906249426e8ff50aba15642a884e709c6109c7a886352202205c102830f1166096c41f848f00b21a041ef44838022138c02f8daf004511b62418a5714da11b453e43319d121ae429981070e020cc49128dc30dc203d43899221002212842d3905281470044275929b0252028a430c5872411217617082db12cd1f9e08a90108f97336c61384ab19951ef657581cd15911ede00892d521b11ebe60681cd16ed1b6e0e787af04d61b6a3d7c1e717411af64d2873904d61af23a4c55d222e420c36246998d321d2466f82791a2d1d2634c828504d633da39ccbb9039a32ca390c26b17711af680e8c248d33311c614826d185d17962829083233e0eec14d45b98bca16e42348473153d179623a848109122a6a2dccaab08fe2a721b5c8271c3d0d9e0f38b9884e3428c5d4417395a62be413c8aec820f0d9c0b984fb0a5216e44788139027e0dac8bf81070ff6039c72588e10a0a371c35490df0f9623d41388e32820f13ec8bf87f90ffa397474281071d86227a083c13b027e1b842a980f911ea0b0c8cd82c9066a4a5c08345b98dda05cc8a186b30a52433c07185b886cf0dac1b345b9827204fc8a044b1856632621b3c5b9063e05cc1b385e5066a1a6419d83410e3214a418f84fb1daa1f043fd86a91c9647ac30784b1000e0cc443f46998a5213ec76a87fb0b8a01d449086990d521acc6e3850512651a6609e813f0f321f0439088d08bcb17940b9436782e60d9c2f2c5b90abf0c7c93443678e820cd42f2855f06ce0cf443f455f866e0ce42af45e5827a04fc7ba45b986d604e409f923c8acb0cac1b090ab0f7915860e48c188abf154c43d436791a2154c44d4173827e04f40b99165118e154c4578253027632d41b38c988aa71ba409d813f06aa03e416345438e5241ea29fc6a925b913ce39c8542896304f409c813f0f6d05ce0b9836b822a044c199417392561c6447391fb06560dac09e8139027e48f408e811902e612c449387cf1d52001c8b788c689634a8496e891882e722bc09c800f0276005c8a182e910ba01ec0b9436b91ce0b6c09e813b197632741b3c21111210cce09e813918de3ec40034207840e316c00343038db22a22171c54d1fed0b4628c8fd08123004409e8f84804340246e08041041500661988006802313cc008823911d5004600885650a6600641b380210ffa44ec54784c48043461c00c401f864e1e6200cc56511e6004429983670aca44ec26280e3125214a4845850311fe0b6c0398d7880231594171836b0f5e024400888f311c62374358885311b200643f392cd0c720cca00cc0110aca23cc47186b1012223742b085530d7a157c3168e8311dd00462798895060602443d7801113da1ac427c82e322fe0b443fc87fb11523974725855b231e243c8bd88c0802322543d7830309f214a42b282e306d612c47d992cd08c214fc3fc8e5d0ab6004493b87af0a5213e47d984610a7e) (ReplayFast.packedGroup 6 0xbfe0138629000e07fc083804b115e03ec05191ef0d3a1d5434089990ab2189c44f8e8900ce0bfc0d68c170dda19ac10183010686034c5c68b850ade20340968b6c8687034c5c84301840607fc0138629000e041c02588af01f6028c8f7869d0eaa1a044cc85591d12019c17f81ad182e304c0b886ed0cd6034c180883716fd0c062b88d6d0f1a1fcc2de85c30b360e9c5cd42ff81f6028c00391ef0d3a38540ff82eb1d110ab60738b92855727b423f84691549019e08387071b460ba40b780090026019c46340fb8032028c013800723de156402586ed133219ac0fc81ff04060c7c74487050e0e03ec9718da3052a317c6428c5302fa08444a592b112890a5614a8b83188a0acc60e429584ea2eec2588cf481f70d5c07d916b052a09d45dd8cf5018a0acc5f88c990252384214acc5f18d20bfc10980e7138903ee60c8b83188a0acc60e90c1019e2cca003c019004e188431486270146266402581070d72227407d8505000e0bac0fc81ff05561a0c27e86570b5e0d5c8b58bb9031e0a542fc847f0c890aae10180270096420c29986290c4e028c4cc81070d7222742e3850503fe1a4423381ad0b6208ae094877082bf0d0c1a48a3881f7171c282810701f223fc58c91ad0b5a1254348404b8146009c31386290c4207fc101801901f63a2417982c901f21b047f8869b1e423c0c4cc86a90c1e041c70a804b058e0cd409687710a66057c840822b24ad057e18f84ed02be452c3e08a7f0a762a020afc31f0f720d82025c0f90a6606740af82ab042a04bc2598db10096008a07dc2ef1d11028e0ff84f2804f0c0408a81ff09e626642c380272202379429991ee804f009c0ff8301022a13cc07d80a322d6006417787070dfe161c4cc81f90406183c08386230a6a0854273812923be2e5455987370a59085609784eb211e446c2b385ad119503ee05181ff0602045427989990032009c10a853501f204bc07d86ff0e0e486a07dc5871fe23c8436082f30d36148435780fb250908562799101177e47ba051c1ff060204542798999004e07e4101810708421bfc3838f0301460ab4174821509d63b3c948839d0106008c02588c51772107424d40a3840607fc013811500320c0421084f30e0e1c1437f8587133207e408383570da62fb484186b91d760e0489388ad05d6028c2d9839f25c108560ff811500320c04279858713320d5410a84630c5a446c5fc446383fe045418084f30aba188c8f78a09092508561aa802708420ba40ff811500320c042798705066a0b245dc82150aba188c8f78a0908c50856279899908da19942c3860f020e065435c871f162e0852236c5570ab2448c88d91ef084e420a210c11503fe0c0427991150d823aec29a83f508422ee42c38f2113323adc2368a3d10f90c0600c8115004e07e40ff8dd9181a3fcc18082a311920d5c2ac86a30d4a44043d087548603183c18f8ad3177a084c5028c0f182226fc180878898233ef48ed4c0f90fa275a3c4c78913b530360fc80270032303417482a50546063c6804c0d9bb2097412f86a5220214d475b914f1b360d5c92d4ab3849a08f45228ab313a92c5e64591d704ea33ea57bcc85188a0a346b24ad398be309c1468cda8843009c210911495670c7c56943319bb20cc2462c2490912085238fc31f13e6489c14c8e670a590cc65798ae504ee2c5a013c02703fe04541988e88804f07fc38f802683071a6c7f84027803207e40ff82030d82404456e8dd91e2a1a945599101084e347466d8c8d1a9a2f8c1fa8183004d1c7e299811520223a248818dda8a5b29dc2968a348da71b748188107133247bc2ac869d0da514b638f852c8da71e84462452d863e1adc29686d28f4f00bc6e28d70884310741fa81f903fe080c21086c115ee2acc6a68cdb191a2f8c098808d0f4e1e141d18797193635ac7c1876895672acc93c823b0d661adc4fd4af782e20bca210c411084210743158115098a12fc7908af697f310846e74bf58d3e487a5f9c627020e482434f8ddb0a0a001a5f6d1150e0e45325dfc533094204548818de497530454279456d8dd20b1a279c4f318d22ea467e4331a02215b4904850506612ef669f8c7b051a30ea5dccc83188209d46784bb59906356c1468c4097530a346154b99978203145fa4a098a66140c91049ff93fe2822522ca33142e3ed453a4a3d8c1e0c7c2448473147a18a400c8b99148928f6239860f063e00645cc8a3c974711fc2408298973313ec8e34b95894214141c088c691230a8c4484b93863e447a161d1f105852df601d90d302a12dbe282915496af378c2c4863496a74b0c21a46f18ffa3b343fc87db00e61bc41c78f4d076103860708022870303ac1c04b438ad6166c0c085be966b162c3174b2d915a10d2553c1e3159124c64988679154d2c66453829a960b24742184b018b9644e257ccbbb170609e45f14aed98b207345c74ad39af61adc8ac41c794ca432c54141c3838e070a010c1c700412ac60e38dfe8f6f071c95540078f6e001a1b5c1c706d508be0e3822e91c3238400349f593ea001a46ec8dd000d2a6654c80068d571aac00347d38fa6001a4d5c9ab000d0a760e3829c8e03071c380446f838e11ba555c1c71c3500160e38004918323040034a9f9ff6001a457c8af000d22b64568006953b071c905410d838e043254dcf71000d))))) (q (q (q (ReplayFast.packedGroup 6 0xf741ec85850a2a01a43068127000e07c4460892d10ca05cc2e690791f921dc20b9c585094a128436284a704c621f40b948c18d0a172483c417384ae0bcc0b9487d834a066c42b8ae315f5183625084a72241165656480cf157508b6046822c80d33e8c02088650272147428d84a509be135c2ca83dd07b248b42f0858510c6066c4c581f30c1a3f2405680688b2b219426b921d0b2a04e402084a709c202b4011911925ce0bcc12b8afa8b2b478408c859490cb04e425384d7118221f402092c51316161488c886490fb230443e84910a36145421a88c591aa1ef2460c51b0a2a02d421a80070fba011474787dc90fb146c26f851509ae10b421783d907ae248c100450b95ca14821b1c50b01ba0d8a43dc1cb184121de38484eb054e17aa432c0af004521764c1880316a507ae2a7898a83ab2624290406989c6137c253806883a307540e881d903d631620e8cccd03a231fa41bd1df004520ce300858b0c69052e703814b001a383235ec6bd210d200e086800b18591f9e4d6891d0d151e1e343820e887f191c21f446588ca3bca35ec9151f462e92344c18d15c912c67758e97096118163718d6f0f0d16564778fa30d79115e92c851f0cb21a2422b86050b2905f60be8fca83071c9c0c147b985fe2df23dbc0b515311e2608388f08e93153c3a447878dba23a2114c53304511be69158204867b40a4103415f867a057a352c68320bd0c4e2a986f886031a94189413b82760c021aec13d06b91d0e0ce8f7a8e73268c1044737926e001a390c993000d08167d882048e3f04fc34f81948de7041c41942d785ae1d0a11ac11b046902560e780948b3b05f42ce45f58dc617d2114d083045116562ca88ca8db7465c46043678cae0d9a107cb8b041d1b564598eee8da72c0433446bd95d6072c0e78afe8ce705b4275425584aa0bba034c069004518b63c992c51609185e05a8629086116f634d86be86270c4c30441e183c22b840f28ade83c307740f08afe8b672d645b5873316cd16a602b80908a5b02c40a2820e89630fa4312887686cf0e6c072c5cb01c90c7652781f48603025c0308022804b243c2c78981007612c479180250b7a47f434e8367063a0c04598431d921e12c42de92eb23fa157418e82c91302002c544852d126e16a2296c5bd23fa4bac258831d1512243c2d983f50a5916ce2d9898d0bbe19ac1b386ed096205c4961890f0c2e30f42898c428c2f16f48fe869d004a163c791830086cf16f48fe855d25d612c418e898100162a241358367126e070439c4367921e12c42de92eb23fa0c7413583671512185c296c7b7019e14b230bc98d063a16cc2ef92c30b7a4bac13583670dda05c4544862c86cf0d9c2ded2af0b650d9e012858f1e4612c44c0803b25d647f45a4869d06030d9c29040258b661bb418e898d02e2260401d802500164b0c544890f0b1e145c5fa89a70b7a0c043db85df07ea104430b826b0c5a2d7c5a38b45163e19cc0e68b4b123e2cea316c26b0cd60fd40678bb70a262eca30bc98d130200ec2d9890f258616f418085df0a2e269c3db841107ea19ac376817100162a24348891f0c2e18b42898c1f039a2dea316cb2f039a2c6a30bcc23039a2dfa1b5c36b16e62d7a2dec5170b1e243c9618bf509620c741648a890b7917de16689ba8b7b260c35e45b3863a2b8c863831d0592426c32f45a983821af2296c721170112c625884219302002c21044b1863a2a242c786db121e1a7c961849289372eec1358b82863b260400592c3121e163c3a481c10639124e8fe9083218d11de40187950fe6166c2b783ad048a16fa236c617173d0c7618e8a8908c711240f3878688932ec40e78bde88434b0c487858f0e920702202cac303ce2bd21c0c6930c9e1a2a18ec11d134e1a7496183810b1e243c5fa898100160434202831d0cbd101632f834f05de3fe21c0c999023a269c34e87b71d6e15742ac890f25860c044c685df0cbe2fe434892990cd10dae5b985a886030c044cb8aab10ca47ba1b3c53506d509c60e7836704e22e9c5d588eb16390d762d184048603445c49b42ff83464afa16cc32105b1095e16f885c8407260c21941f991421a2a0c1c6031b35009e3339214800f07e400380270c4e041c00c821d025e047444f80071bb2060c01386290c42080c8498521013e3f8c2248690843b03e42f542038d4a1cba0ffcc91043a33620fcc00703fe009c18292410c42232435281f90c52041c313855910f6047485441ff804e001c5f981ff0fcd07e60ff8007060a0d5c151802717e61f9a0c1c00703060c040fc830506b907e61808027020e0bfc44e81830d0e001c31481f903fe080c307874d04ae0d0e17585df05dd095e352869f0d46129415382a504ae0c7c08a812f176a0474847818f09d613b438482f30bc217dc32291c7138611dc4e0430183fe009c003810705fe227434f87e685ff009c003862703fe15642e585c70d7e006478a82f32021060e0138681000e189c31081ff020e205c446889f03061d547f986a51e2a23248084183902e39ea07dc0f9069e0b1a051c5670eb9019e08388af0305012e38384b70d81001e08a80270c4e19ac0ff8203020e028c4cc804b0dda22bc00391ef0ab21a7407d889f22621d543408e8900ce0bfc18086f306860acc36a8c3e8687306c13a8c9486032e3c062812d17cd) (q (ReplayFast.packedGroup 6 0x4812159cc45000e3124150c679052909de5798ae504ea2b6210cc2c901f20a4434f82a31bb208941528dc3001a43c4006911102320c7c019800704323b8c9184219843209dc94f896b10ae1c8c19d8e5118f6328c69c86d70ae2383a13bcb2516d22ce459b8b6316ce19b4159424981f21b843858b6f022a197c00387bf049204bc08c82a11bb221dc2d38277060e10c41de85e9074a16145da43bd800e10c444989ed07823b8c4f185b91fad0a8607c812f0dc249441634249800e0b2407c8335054613cc0a48793049214d421a84310a360ef48e74249854209223dfc7bf0dc21c2c2ee812d0232020c3b847bf8dc236e407c812f1caa03e4370870b0bba04bc6dc865f000e376443b821904ee1a3a3dac2a309e51ebe0228c50814f029c4dd43d987b2082a3d5c01b10491e9e67f81cb196d1e6668e828b18651cde28c869d1bd91bee08a8e888def314c1468cb08d6b2f7c33c8bda8d5f352c33c8d468d33355c33c8d528a833e1c28c86dd1cde226c3da4219843213aa0eac54103a900160f080048d2f19ec33c8d2682a307042a781508c8b1ae496e4631a4de182a306c03b022117e628291f88be30f842d692ee8b2f071433387aa8af309b40e2456d9bb2238a2a5c793232a43c4249800922190e8600e81c485430c7c1d0854b054115a62fc8a628a970c7c37d42a189f629ec4b0917f24d601c415087fc88ef1e6451c443f817610fa237c42716ad11b65e98bd10cda2f52226c07513d9112651a87e314ed004628285ad0021110e27c91871c761fe43fe88050a221f6c3fa87bf0dee110c1b042d989f60b621a3c64513ae0d1c5194401946a39ac54243ff89f2458c90143c9822a0f221d3c125015a0e9a1e4d0111d1216046ed43a7816a3ee210bd11722d107fe0ff8217042232ba1d0ce651cce27b2183c583079109de03183bd089a0e82138c55d0036071210fc355043d09b66b98b2b04110576046815c844b1df4472421f81f215b210ccde9025d084e112888683cf14d4306415d88021e9a014c56b0cf2166c01483ad1686203c408878f0f8a05741b8837301e20ffc79d41379f42078c2248bdf026e07945f08bc7124236040128b7517964b0c5f182190426087c5e781510aa216148568bdb177609b45e082ff032e11b459241e383ce078c0e68d3119ae00946b48271008a484c478427183ce078c69880251ad2073466b81510aa242b467c826d1a320bfc119c0cf16cd04de7d0844917be19c42f881e5178e00949618be3179e15cc1b2821902e2084c0a885510b0a42b45ed8bbb0b2e04dc136869717823cb42a581a30d6a1f0c3188b248427011410942199c0e26bc109d21315f1073e2998874839312843579266806700cc0e4814b82323e82019c0250392197c08c811500660c2457c81e70cbe072408c8115004a4b0c0198309060e1a6417f846f0d3205c40d281970426073c5b28d5f195635240a58d3a8427033c59841cf84f233b46798c9719d22d240a5c21908ed00ce32f92c3004a00cc119901d039e42845e68bdd060a0a145e489a504260bfc591814b173a05ec23b8bd9047f06944d6414b854a065c0a54233804a00cc9618bad175e2de413c82851742269418282ff046626b40a582a504e108ce0d2819704e100ce0e681e7006507260e48119023a077e59a88c51bc507264cb83f50cbe046408a811d046615e440e8a0514962a742b48589220609dc1858bf9022a046411f81df03920a345bc423f823204546098aed01a62ddc5c68b9109560e9c1b8867d0f9229dc3598815047e170a13bc81d171209dc13c87ae8af3197c08c811d046604541848579159e077c46045798cbe047418689288467265c4cc8587153906064138736806733540198115184900ce9618cc70af20a1413c8cb919660bfc59f8233135a052c6688291054a00cc64787c30b3606043c7815c846705c40d2819719a2323c1d6859b08ee23ac11985be9333146c79189992391281657581c9039a2afa4d3c5fd0e5d15f608386b90d762c641cf81948af715ec2be8d44932704e409e82069313459c29048e3860214820eec8e303ca077463f498189fa1a2a3ccc32509f61e648bf86a90ffa4b747428f7c92f34b540ca49739b221d5c2fd881692df14d4758496b80e225ca4a8c96f08fe25aa0f4cc8303d22f5a176c2ed12930d8c4a4494b8a4a286249bcc8518a6060459b48ff8a0a02ae38580ab0e1914e629c896291e333e413c8c4891df32d4613827919b523ae40887c50152391a474c55121c921f65188f81140d219690e88bd0e25217e19e86070bf6081a42bc07312a1183605a84348b9b0cac94f440580ae008a1ecc6070d150b0e55c80cf158901a603484a1133e0b0c96181fd0a3614540038433078e1652161c069258601a402484a1133e129c07687dc845b02b4011417382e6091c1258a7682e72584126897880d301a43068173007608b44c0811105fe101447481e7157a0a14562422d8c1a01a41d184a5094e14541618c6d000e07c4575892d04c61734460822d10f90b0e3068069170d05ce26b84df07ba16141ec860d00d2219427084e30a2a049c0b98151135a29f442f85e10bc623ac2028ae30586215a475d0250f7923a62028ad7050a2c4a460cabd158a09e4560487d95ae2c4c13c8af08b9b2c2456a827915dd05ce09c84d709be) (ReplayFast.packedGroup 6 0xb3c409817e83270b74165876b02fd057e003921d07ea40ec3498ba31aad05360b78211039a02940d18123033205c490e814d206e1e6c3ce87970ec21d943cf824f059605642a2815f207105be0e68007011a02940d18123033248740088ca9195a19e42b585f3029a057c30e88190f2e41c439d818f025a2faa0afc5f303b60fd41fe8dd520760e8c6a9859d194d053690e81db02e206640a68d47194a15ac81b82110f361e5c409879f02fe0b74127414d83b617cc2ba88208247004465d81cd000e082468c803b243a344c33c81231be21e4c2a68d070c6e08448348c9c824734642b586790be605c40cc8c9d0b36167404a83a307ea375485240a7a0662e0a041c1a305e501f60d185da803b23bc0e68af88023078c00c801d0022489403e81e303e20bbc37d40118106004407c812f042e00760f181f106620454279811d0039022e37084368107078c0f88115023a020c6ec801c80fb045403e401183c60044045815f02de064c522814d066a029c18f84fb039e28c41298d9d244627b40918535003a01f20e7c01102be05bc7c08193948a285450384ef055905be19a801102be05bc2af89fe82df053419a801102be029c0b78193047627da0c9c335063e23f20b7c3350abd029e18f8299137617dc05382d90f99057e00881e303e204540b786d10326057c74485510741064e0f181f1022a022c15180828117078c0f880110d82022c08a816f8f6a4042045c0110d82078c0f8816f022a13cc12e8271119101f60f181f10105004629984a103c607c430581cf00fa004408a8925003a092203ec1cf03c6182c29984a103ee041c0c992db14c22494009800b037602743a7826d0a0a39bc389856705d6042c03e819d072e022a136c1e303ee0bbc115cae31731075e9178d630ce235820e7c1e30a6612840f881cf003a045404141cf83c607c41e4860b05e60bbc15182a103c607c41e4814d05de0a8c30585330942041c0c992151e8606ec39288631e962ea20a6c1e303e2001c083814d03ae128429981cf056608ac13683070ea21a2c43982f2860f075c2508533029a0c1c0e742b3839e075c29984a1029a0acc183ca6105de004c005801b01f21f1a159c1e3029a073c0eb860b03e20d5c15182a1822a2494124d11309e5073e0eb84a1029a078c0f8800707921a2c0e781e3029a07c40eb853309420074124911315b909260f18007029a07c41e4868b20a2075c29984a10c1617d40c981151fde1374097422b8cce485417742199b7e49043ab41d7829a1b040eb811d03c607c4198801d8c1615b453085210e4a00720ebc1e303e205343608ba8829b04540f181f1000e075c250853325ba191435d82191d121c140a680108433078c00e8a6083af078c0f8800703ae1a2c15085df0ba6057c38283430e1209220ebc6ed03c607c40fb90510cce004c00d81d704ba3c0474484f304321c14062822a83af199c005801320a2078c0fb877100fa3d640eb42a183c6001c083888d0d15048e0918fa914c10a5659b80cf172d078e32f81e30842260c32f830d0612249436881c11f5209dc08e892884eb104c3274223820e088c2828978843f14d442e41e3822a087c0f8880303c60c2408c8af884bf1a4c3478a9106b9087e1848ba88307181c466416f95ba40441848e7281073a2427986ff0e0e09dc00c816f05d20c1c10f808282df001c08c8209023a13cc13b801902de157434e857882df046410c80d31772001c104811d1d1213cc38282770032041c0b780110d76060c0a681951fd607141cd865b1f1d05be08c8219018a001c1048e8909e61c1437680190da21b142a681c522d2004c0b7822b800e2fa460382a1181108665dd8b9704ea2e0a10ac4e5114e1634433415f9d124824808410b82160bba0a6c1071301042e299810b0dba39bc282870b003216ec12f81070942057c0f8814d0306065408a812b025a420c781857d11f220dc1c3415f8a661b7473785bb000e041c39c81ad02be13f432d8dbc82bf06b436e850509421d6c0958854829b06940d181470216041c00c853309421dc417781830a0a1b742a081290429042e1778011803200441ab80190a0a042a008c0190a0a0044085c6e101b2020c3894011800e042c69e8d390cf2006418f8011053217dc4dd840112720b64528410b80320534008810a829b09340a68a1d252a281a0a6c15f049a05341a289be829b11dc540410b9376100419f833714a1004600385bb052a1a2c00c8533094208640088ded0e7202d4056860307021cbc4924011800e1a2c14a81070b761aec25085330032086428292e3002207f40a4882d0c062a5c58c810b045500462998505000e2a7c25081070e72053408f80ad0dfe00444634295800e1a2c34980190a6614142dd84a1020e1c2c47f860311421cbc0a38839124a09b432742198c1221d2085c0190a66001c2508107034620b430186570e5e0e9c0e787388107042c124865f000e1c1407c86e1020e1a2c0418533053605262d6882c81071c14003868b0d261b84368821b023205243b88669091e020a0a4c0f9025a411482882c712564822085c2490e0a1b8437682190cbe042c43287370b1e3c8c37080f909d6052408e908f0ee1042e00380f90232045408e8277060e0b1c39c8295021618c42854295800e0a54159827519f219e467a430781f2))) (q (q (ReplayFast.packedGroup 6 0x96e003825a8527001c57e4285800e3492141c00717ed0a060038d32840f001c1034279800e30da138c007187109b60038c3484d7001c5814127800e049a134c0070631098e003831684ab001c5a84253800e327a127c007178509260038b208477001c5aa4233800e33fa111c00716e10866003831a842f001c18a4215800e2ca2109c007178d08460038d2c8413001c69741fd800e340a0fbc00716b107c60038d3483d3001c5fd41e3800e347a0edc0070d7905be003816e839f1b940ca41cd8c760a620dac3ed0a4106ce0038205084a081a032c39f09d601942da41978ae205dc2e04193800e1f720c8c2f90526084a0c0c00721a105fe00390d10c5105f60bd817d0752072c5a0417d8396332a0bdc1cb199d05be9148bc68003001c000415f800e31e20aec007194105661a981868297001c0dc814b1e4d055e38c91c48297160438f4125800e34c2091c00703d2404a08fc00720410476083819482331a0c9078494822b0dd44a8848512e9043e003825506c5042e0038c5b121a2e2a06fc0071229029e0038fa1012a0264482898303c200c204ac00718b502060238ede8067288c5528a6b248a2902015c5c7111a20fc43f85670ca2196425286171f8100a64e289d5136e49144fb40198a0a03b2008c1070da2023c10a4007822a02040928007005208cc01480df014e0064092814b03fa00ac3c98010805707f40198011819e001c040801116822ccc59c876f042200ac9414033834a0514019858f010200440678b4116662ce45b185f3042200ac2b58679250616741fa80528053037c092814b03fa001c00c82c9014e02040088b2517622f7c5cf85f302f6042c0d286b517b615ac2cd80290b3a02546fd8bce821704940a581fd01022c9406f8b9f02f6001c5ef80a7003200cc16487931c062f3c0148bda81bf029c00c8125029600cc0cb854a806707f408e40198232048c0858033014e042c087811d1186161400c8ddb241248946e187030a664bb406f819b058a02040968770823b020408e410f8102043c08ecb6b019e2f8a087c01900664bac88292d3244900ce24d80cf010200cc599410b8102046408740a78032197c085811d0102029c5a78285022a2cca08ec1fd023e403a053c10b022a033c053410b824a052c0fe86a9022a042c08e82a502dd047608a8125029607f400386a90102004408e8b4116662c9459c8b67042200ac94183f50ede43bc4cf411d822a04940a581fd023a05c43c9817b02b90476085811d022a04940a581fd0d520064008815918a206940068ffd009205740ab88ef0f960a8c952821912aa25844bd833b1989055e027810b0522047408a8125029607f400386a9003208440ab87910f2a1f140678ac915f22e0c5ef8bcf054e0a8c95282630ae617cc1b28d710d2a4b941fa8f5d17c105760038011192632b460e8b9f02ba32920acc1fd02b2057c008818082bf013c0038211019e2f7c5ed86b302f9042e092814b03fa02041758171028a06940cb810b02bd05be57c80cf01022ccc13c8b4c82bf04540af81fd000e0204008817f16822ccc5928b67042200ac0b79283133e1dba0bfc1fd002205fc0c0c0cf176105fe0af804f03fa001c0678bdf17b61ad42b982110d664ae20b7c3f504224a0a0afc1fd01022ce40acc0cf173d052e08c8122824b006432f40258dee307200ec3a31bcd006600c8025003a047c7518136803b009400e801900223e9c6134025803a00640088123023e1584613401d8032041c0af801d0da200940a5812323de161c39081250832156443c403381022d3c1358b4c803b05bc08c80e3003200443de87cf003a05642c5830b0012002c08e8de30c6a3adc3af816f0032038c08c801d061600443de87cf0b160564006811d1bc618d45fc8eb70066041c1828973123a09842ac90db003200443e78081047e177c571810e82df046409b801882bf038c00c8011094214cc0af84c5258613cc185846f0232268a0afc11900320094091401d80220072087cbc1019e2d3a041d1751c86460a040c1190102020c0088ac715962ec45e0815f007648740ac8bdb000e2f7c35a810f173e0664878870d04ad043e2b585f3032208442cd81cf2492025483881b30fe60f9c087817f0a5e1fb20afc08301022f040088b9705060a041348be317062eec06e8dc302be268c00c415f904e161c0af818081030464040414d806e025c2024081822a020c0a681230076487417f807d117a154457c82f3015600648c4808082470044091414d8022068c091c7cf0245020e00880a5029a001c041820882bf3fcc1119208829b020c00880a50f9d048e00382088107053401d90f1243a020c1d980aa81070534052808304ae048a0a6c0a50022068c091814d018a2fbc02b8115184e0a141358cdb196a057c42580d3199d057e34f8115092505660888136829b48740e6800702de053433581d702b219e433e8d57000e02940d18123018a302408a844f18923fac142826b1ad24bac67c41598cd60734003808d1ac240dc33d87971aa60314603844f093236ec1e386ae829b05bc10881cd000e023405281a3024605c490e814d1ac203142cd8c09039e06d464d85471ace064c1fa815f1126113c24a83a30b7e203c3f9878f0f4a05620e7c79b0f2e1d843cf815982b20b2c12741938b36064c12784c30f46) (ReplayFast.packedGroup 6 0x3ee07d82eb0052120c73085cd088d0b2e1ed801e85570d640194297a3220c52110c6651ab1078e75d801e83170fa4059cef9003f02cc11089c10472007a059c01f069a14a419180b306724842059c18b0166000c1a68fbd13cd062e00f81e3031502ce00f80b305c90886059801f04420cd41a9834f14420b2c00f85650699088611080b30e520b9400f4221803e08e40f180b3003e27a44f283bd1f0e279a0f1c24d003d062e11c89e481670d3400f80b323f614a4195921106820a5c4da40b3803e08841d2401f869a007c2998e7914a9007e1a682ab14ba13ec8bf87fd1d0a1fd43fd8e4b0b8a1db403a8a5b14aa141400f8a0f1d86038c09392dd0f6e1aa40c5401f869a0aac52e84fb22fe1ff43fa876d14b61fec2e2807514aa141446b81e3024e4b7405987b70d52007c51541e3869a0aac52e84fb22fe1fec2e2807514aa1ff43fa876d14b63a1429488d701c603a40758ee512b6273c91a84c90d52078c86f88d10efa28aa155c2ab14b208f44e742ab8006296c1a682ab1c4a3d7c50742ab869a000c52d8fbd14550a7684884cf10b5088612682211d520aaa110c741069a0eac38c8221053a393c4dd4297869a110c2948719065620ac14b92108887110c1a640b38efa03e4370829b00c614cc96e8f35063e420c0938023016648e2221c4fb0e320cac3e081570d52183c84692dd246a1e4c089820e87570ef41a68221053a461c3fc8e5d075608e481689e8875728842ad89b4853b0eac07c877d017a02fc428829d0a6621bc0938f35048608b21dec34d09f2088432c8e7b230e1b248e043a58472279a1a6d17914ad08b6058822c867f0d6c69b4221844245e2172c23913d1088611084c11202240c1958fbd05a708e41a6429d952a1b34935829786822782110c1e3052e088414e832300010aae11c89c0853b0cac3598e150e2e1ca471d8a3a84431d0450f88a5114614a417291850ff6392c8dc832b0d6648441a6822108850a5e16982910dda0bbc23841e394a608e44ef41c3869e09a20afcf43212a1b1a06ac68701a9056e0b1816505e1048638f825a82330464138402b8056008208cc28d03e10366067821281ab0a140fb83a90421024e3cc827f0fed00ae144828718990086646815f05163062001d29900561964328865500061b7401085df0e26041c06a8387113e21242b38093025a036405a815a81b3081410581a30d060daa049c0030dba00842ef870b020e00ac06a838709fa1ae406c92250ca21c4c8b481c51f5202b418681a30ee100ae00186dd0042177c3858107098e494c6cd80930d161a4439287272056065401580d5853a076a015c51f062e04b409588f90231008608380030dba0084175802b0e16048406a92531b361a2c348872511be0c5c14b889c81ab000c36e810700420bac015870b1c4a194406a902b00420c4c175414b864624fa090c8fb03b50356210898d074900ae38285d31122226a010c1070006377444686dd0e1e20fc34f86b90d02174c73080211d12083c1038fa90e7e0484486802a8043041c0018ddd111a20fc2ae86810dba1c3c96a8021067e052c1d240338ad211fc3f8402989060bac0fe4003877a0cac06a80330a0a000c35b81f10e0e0b6c0fe4003865627dc94c8a490672078c1aa80290005035626c80d48067136401980d5a4b2196428f9253025a117a019c0d51f0e0cd494c83bd0a0a070c01983290ac100ce28283bd2532035470a8f87066a000c22b8029806602ec01441c3947e0cac90840d5877a141c28281c3147e0cac24a82110556039c16d80d51af1070e39385192532141426b856103b6070c29681d488af149490843bda5320ef421cc32f00010ef621c84570a6a02d41de4457820e10e422b85070aee157a21cc10710fe141c36e84390c4e18a4898889f0ace147c09681188873141c345901f084210e40f380b50c16082a2afc5050ad6157c383886104224794687455f8a0a08446ad86b70abd15ae283901f0bbe1c2419e456189ae14d405a86290a5a2984105455f864a28c21ecc62107b1152e45783d9114d151e4a682391275151619592688a872a9c135454181261d546f188168307460c1a98183062914b67d481268a171f847db449b8302029a0f5c09903d60702158c72912e5001e00382b08927001c34b4479800e1e9a002c00700090f6600383d888ef001c4b74471800e2ad2237c007132510de00389488843001c42f41e1800e0782209c00718ad1016003898885db001c1764401800e1e1a1fec0070a590f9e00385b280a3001c02841d1800e07421e4c00708f1077600381dc877b001c4994021800e00821d9c0070a85074e00381d28757001c4a143a7800e0eaa199c0070665000e0038002874b001c4fa43a1800e34521c3c0070d550e0600387d286eb001c4d54365800e167a044c007011101fe003807e86c7001c2cc4087800e021a1a2c0070db50d0e0038ba4867f001c54d433d800e225a19bc0070df10cc60038e94863f001c445420b800e082a18dc0071e4d0c660038470862f001c4c74315800e4a32186c00724790c2e0038ce48613001c485420f800e083a183c00712690c16003914685ff001c87042dd800e46f216cc007232d0b3e00390be82d3001c0b442b3800e3a7a156c00706790a9e0038994854b001c7454205800e0812150c0071d55)) (q (ReplayFast.packedGroup 6 0x1ac48b0436785a61c9c392871709c2091c2a98367032a0e1c85b895686cf0d9c11c893c8af31c5c27090b7148d15de31c8659011e207c1c389528aeb0934270ca370abe461c3fe8a8f05a613842bb8a2d0aea02941828e148aeb28dc16984e10ae2157c23f86c70172461c40287770ffa1fd445b88bb0aea035c4d086110c3201cc35982e110b61bd436786cb0fdd15de0c98231137d15d651b855f230e1fec35981d889c3157c51b8a071d0e3ddc270853314611386280917f1eee1ff42708a308ae71e4c84091951fe915a605a856885a715cc2af91850ffa1fd42ba832b0eda234c46782d28aeb15cc11c89ca8ae728dc51c85011336157a2b8c23d049a26fa184c3090a8912561f4855a8883110424a453f838e13f42ae43098abe11442b28003061248fc5064309861208e473c89c48613091c28284a101f21b84001835b066a041c0978243047238642b88959061213ec3e0886f0a7d15c691a89cd0d52251a2b6c629038d15ae2c683888acb0cac2b2456986ee0e9421845658abe11442b28f5f00060a4450585448acb157c49c82391399158e05a80528ac3000c0e3455f946608e44e3455d891e06f41eb445d837a1172270c4c110e1114612681c688930eb415cc1bd003d071e16e81c680db166c036807318c10a6615c86a304c1071e2248a77053213ec29981c7146a45fc7de90df0ffa2a0c3548e850a0a4b7425e80e306da3b9476188b912ca26ec2578512889312a422481c78532071c5428451237e2a0a228c4e1053213ec07c88ed0dc245fc3fd87fd0b8a01d453b84a10a0a14cc14d8e6f08a20f841cb883b00e61214164805488a3138407c86e1053213ec8bf87fb0b8a01d453b829b071a14cc3fc87db0efa02e4492845107c6472c53744e1838e2a144dd82990aba14d42af84e101e213ec2fb917f12121ff41bb8e8509df3df425f44e1853229dc27784e08abf13b4270455d94ca071c14c8d750ff239744dd8a8525522762270d2f513b1071e3948f3f2532460c27085ab0f42071a2adc1bd08b10766297864283830c3c0e0419183b20642002c10d000912c624684b082d704f40b541c98e520722136c87b04d914e637486048a4b267410942a185421cb224ac3490929009e712802684eb13bc13a41b58a6a06d228cc4a70f55144e37085f885630b6415844658a4e1192285c2d9119911c628a847088af010c22b4509815e477a041ce25010512662b8857a87470e8c24c4507874614221c1c3a307050e261d18388870b0e8c1c243df874617b200fc3df003d0f5e1eb801e86f70dec00f448b8916007a247c48f003d0f161e2801e878f0f1c00f437786ee007a1dfc3bf003d0eee1dd801e87730ee400f43b7876e007a281c5e1003d13f62ee801e80f301e400f44d98ba2007a26bc5c9003d0de61bc801e86fb0df400f44c78baa007a1e0c3c1003d0f561ea801e879b0f3400f43d387a6007a1e1c3c3003d0f461e8801e87970f2c00f44c18a06007a1ccc399003d0e5e1cb801e875b141c00f43a180ae290a1a8c3a104320d446b7418d875a2d7a0bac93702ea063439e40f581ea3cd2257c5e3003d1256323874a88d311a487e449389260492248c6e709d50aa6154915c850f31c41438c3283a72b740e98f9a88e3146c034842c82fb05f4000446d883a46921d6cd53075a350222bc41f1bdd0fee6b0832996ce0eb46a54259818611b20bdc329000102de0bd821080df1b9401d801b04b201f405b40559d0a0b9c0378102805f1a1c65d8bc11a0e346c687802f07f60152223c49b106604da221c9971f4110a64f68a7b14ea285453590ff13a910365408a331cd6285a08cc02100560462137c80303e903663b889a903ea0a541ee826f01b207da1eecb4d019e2eea1edca89026d0f268c1917506363cfc32c92311b7d07e628285330b761c4c44e81f887532d841d48d42877b13d4285428390ce007a13ac525095d095e603822719a5093e179825723c62d3a111c27319e1026e04d82748197032c0688222847708ec14180cb0186093a1d5c3dd003d0e96248801e872b093448b4151813a00240a843598f26083a1a6d23101d90d064b189610a7247fa19ec20f0b0e0c020bbc59b02ee3f3a06ac0d50791001e1ed8007003d0ce61aa86c71e8623442538f5c8603083c892820480ef01dc00f42e5894e231a16ec32b000106f61ca801e837706f42cb81bb22d107160408628838306e40db840c821f043c2794181834e1a4a0bcc6c10ac505ae30081c11352002c00d845a822b0b746ad40fb80061b02040c08125860602040d2c30101023e3a8889e81030204107408b89761b12040d2c30852029a034c4a100d2374a008c00301c600440458ef1010203ec047862907cd03ee4b6896b12824a7c1a088f4811f4b3c00f808f07921dbc5b58627051244bc59b408f93da1adc5b540818022022c7d485c7010237842008617020e083c1028621113a071442182eb02f2045419e408b8a0e177405540118022161c8ca86d11f520b940e28204802337343688fa9232a1ce40e282e50a9a05ac2c685810aa2023c0088d6f061e022c38381170e72000c18086ed0cd6213c5888abb15d21e0c2898b0a80233734172854d02d616342c0808f232a03ec37086ff002200a4241844723c6007a172c08f232a1b446e686c5241215640b58107114e) (ReplayFast.packedGroup 6 0x1284105809d0b52298404888b30372101403188790e562c647a48ff50982056c0aa825e82a312840a8862702ca44440ad84bd0ae61aec39c824f0122018c1d5415b8a0a093c2604151845e1f3c2c58462804f041c08b8113025e009c0ad883906fe189479c843110de0e9402b8163049e05947d0815108c505960a3820e82c71614200415b804e03a4097810701d6234425081170226227c0b2820b02b602744128a61012212d40dc8e1902da48342d283e1032a1a8c131415b8226009c097810702ca045c0ad81631e7221bc02b8525037f033c1f341658c521e044d487ce82c7009c08380eb01d2128408b8113025e12dc70c886f0f8e06d479c8317124e08120adc10709b6139425e85bd0d362c6436f88a925ad009e074812f020e03ac46884a1022e044c0ad8163004e059427281bf097a16f458c83eb1bc610d20dfc665038e0ddc24383a31ab20754108416581d2041c07588d1004e12842758e1910de027c0b284bb06ee0e8c2359217015d059625081b5020e12f40a18f390a3a3c841d18397037d009e0e381070a0a12d426084870746009c0a1902310de015c0c64163838e03a408380eb11a20dfc0b181650982121c1d18221042210c4326832d0c5505961bf8107094238648c98f3910dd058e1bf810709b613948c98e491e7210c443783a300ae0eaa0adc0e9025e041c07588d10942045c089815b1dfe232c3ad875906fe136c8c983f882b703a4097810701d6234425081170226153437388cb0b5a474414d84c1074602be01384b5038e0ddc07584a1015e1694243815b099a3f7a0add2a71fbd02be01384b5038e0ddc05784a1155a071c2d6815b05de121c6ad82110552088a0adc1c7090e356c108827f1a1d009e05780eb0a6212840328559020e10bc7bc8143221212f41f4886f09b613040e8815b1982058c0e386650eae059413792f1004e0c3c1778adc82cb0d4402a8f15090e0aca0b1c0650c5224640ed415b8ab2058c0ad81651be610da0e8c531015e12f42608f79095201942ab854d07ea07740e3862f07be07440b8921d090e2aa464141dd8b4618a40bf85cb0fcd07460e384871fbd02be07584a100ca15640838ff1096e12ec36f814310de0e7c46340658ab2153403286c50a6202bc21884bb024d02be2ac854d00ca1b147a48505015e173c65f80b5131607442d6836683a3071c0ee837707ad01960e88065086232fc0e380b5065e124a0e8c06508620b440578cbf038e153426c8535016a10b44c584870a3624a40e8406583c2019405784d9197e071c0eec20f016a121c0ee41e180ca168c2ac80af020e155c2ec84d9197e071c2a692c308e206940a28571071202d44478ae303260fb425a88350b4d019603292c3015e0514238854d0a6a02d42198eeb03260fb41b385ab0b5a025425a838901da0f2c918836a812b041c463408b85ca008a032c3590a6a32fc2ac854d020e04640458d6f1e2a1bac7128095016a10cc77585750a3619946608064812b3e840f08095082e3bba1acc5af06cd02be057835880cb011c2a685b500ca15da057c0b50c5a02bc00282068aef0e5c43783888aeb10c4009801b07da2a4c379408b8ab21534186808b05490d661ac84308ae3342c33d8d0c8ad3300c5ff866d1801159601c92a68abf071c2a9c47508c2121c22e8249849a08f44e942158492031c10a451d95561c048f74455806e4a9c00984548a27121c0c6425d9bb20054031805f04ba0aa489944ef83ae1a2c0e344e188f6121453144df8732133400f449f847a2742228c503038d0d9e49883098d1a071a133c21700a90756195864c837f1ae425d8b2c81ff0ba455040e589fa071a02ac55f04ce01544a78237137d015602a81c701fe015422840858a2e049a02ac0e5010a01540df80030abe261c13384ef1471021602a80e5093e000c04281bf86ce28b2042c49f010214d407280850bbe0ba43708309075a0e942ae8d8d07ae050c16584df072e06fc0ea911b065e1ee420986691c161a3a184c49f010214d42af92030ff6392c1848a3909c2363c277ca2f087e26fa270c55f0a52183c19791ea893f09140e34085810a090c503430984ce157a02ac55f00aa099e18480e480ab039402a85df038e03fe11e89be80ab13bc23d807309fe22dc45d817101ca1bb42af8d750ff21fec3fe8e5d0b8a392c7668e850a261aa442984e11462184c30886190a66141402a81c7000628e48a591cd04ce395c26980ff1e66127c932451381ca0214503851300ea28c2270c52f07ea1cd438b84e1229513be0728085140e0ba437083ad0e2513860428a0723fe057c51840858aca157c27d808514724bd44df4085810a000c07240858aca071c2af852909123c343fe8e850ff6392c3ea84fb0522039443e89111d8614cc28284ef00e6038c1b6837725ba021451640e589c2159427080e5047226c2169c1bd091e3a02072c4e102f6147416980e50a6a157c27d86c70172064c05a8629130e038c8bf8553148e11cc37883a50ad2185c526836d04e9154e2af84fb01ca064c071917f15161ff228ec571038d039627080e506cf08e44e140e585a6385416985530abe138427d86c70172090c85d8575038e091c3fe87f50ff6392c3fc87db0a4e03e4374851d0aee0d9c2bc8f091dfa0e3426784eb098215ec07283870acd15ee270895712aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4296879300d2223c032811d1dd6108c1f58179034e06641dd806f02da229c1e584ea82f3071c07681b5095e314410581791b562b8c2b841b5838e453c918855f16be09642b441a18f2618a41d285030d250476032843307d604720b0c16111ba096c15a8344830b123c0e3413f86a6015209bc31b00a904d630185ab032904ce12d805481ef1a84304408f827a023c356908481a304d402a809f027a044c00884e909ce138c26e80f701a2011446a88c7026e06da068c0f701a204d402a9175013e04f40898133002213a427384e309ba04fc46388d9036e26445588fa0827f0344089818481ef034404f813d022604cc00880f7027e1dc209ac0110252044c00880f905ea39cc09a413f80724a9c2478368826b05bc0b182f70399027e00880f9054e17ac04f80548267004407c80db02660a9c02a413381b6004417a821d013f027c19840db802203dc7708113012222cc00880f901b613a427384e309ba045c2908135027a05bc3b88163039a00e417b88c700aa111c0db4091802203e406d84e3012204fc0898129034206d409a85088123000400881290a6a044c09980910a12058c0e682f700aa06dc09b81df093507365fe8bca82c72fc40628bba812302440d0409f813e099a099c011012204a408980f70266058c0d0c895030b00e43b841638016058c0a14133802204a408980f7008e07140998163874a053e9538770826714d400884e909ce138c26e84310846011c0da8263118e298409c873881a304a40084063837a48c2017c4fd091e1122008c001022600bc01c8595025e044c08b802f0016011401c806301b2011c013813302c6061406885a10a423bbc3958307054a47bc36286c102ca0042068c14f051203443608825034103465f18b6b01a2356a0d0d14500210616017812f0226045c005804500c60364004802708a63d7448f8eef0e560304152844f0d821b14548801082c7058c19e82a482c7110c0dc8eef0b42071c06e9289041d053e5cb8b3701a2320a099c113005e011410240dd8a260b2a06cc05501a70c94000409f813e0612031c12f005e00240058113004e011c0228039022e0814031811f052a18ac0008601012245a406083e910f215648f780d905120b0c7774063886a0fa4060402f822e044c097814f005e150c117402f825e044c08b8027005e018c02a814f01a6058c0d080dd1dd648c414b85a90cca2f845b480d11ab103760d0816301a604bc0898117004e00bc031805500020734099923101ba122c2278cfb0ad609cc6b5413380c6015404888d1052e4a3c09941cd87f23a6413141a1825e044c0488117004e00bc031805509620d320b1c0d3025e044c08b8027005e018c02a8639026505464f98275039904ce10784ef23ea1614131842302660fe2069c12f0226045c013802f00c6015400080b90c5218ac15881c702a2058c07180d3049a08f44ea8f0513ad058e5e5835b0cee08f44ea89d70c9a2f5c24e8073091505460178629038e18ac0978113022e009c03180550562053c048800102a22f2c5f0835b047a4a3c4eb848917ad0546314862b03ea01540dc811702c60fa4468887901ba15640a84163a46219942d4815b819e2da20a7c12f0226045c013806300aa3a6410b406385ea018c135814f02c60cc2031c2f500c6056c66282fd19d6058e8fa820482b72c1c0a7c09d14c1018e17a814f013a3a640318a60829f0bdc17c8e991969024609f813d05b201541988091013f0be417b8cb4812304fc09e82d900aa0614198402f804e00bc076406395e60bdc583402f812200bc013811301c6037410b80550662018c10281990346063c04f835f04fe275441189d680c7085c02a8063066102460178113066d00be097802f017a02fc01381170122129c28c80dd14c20a8467082630e56056c4cf826f029e058c6f08df1132213ba0b1c1c704de04f40a388dd0736058c277928f0b5e16ac27582c702da06841d681a30a2505b61778ae31a11058e2ec84d90a0e169a0a7cfff0d4e053c2e588dc82b704bc0898027005e02fc08b8091017a129c53080dd04c61cac05f809101ba083c0a8d1ef0549027e68282f91975018e4f582f707b900be097923101da009e089812f017203a4075810711a2009c01784970b72018c10285a91fbd018e2dc8497038e08447ef833f049208f490e89d113ae489c40f402f804e03a4097810701d623442508117022600bc25d84b5013e227c0ad805300c61e4c28183d901aa05440b18b1909d60bbc37581ce82c70e5c1db90da82a3140c36981af0d2216c470883b722e6065206ac467077619cc3484063820e234415280630409027e2c885890e720a94031c09d0daa2982017c02701d204bc08380eb11a2045c089809f005e15342a885d30b0239242eb858509b637ac17982c505d900be08384a102b600bc04e8a61012222cc0dc840500c63bbc43c872b1632172c35f8de1054900be10586870d021d3419b82050a06069490e80d5005e0aac7ef409f81d203ac2508117022604bc0a8809f02b71e0411787ce813f04bc089811701d203ac0838151004e12840ad8de302c6015c88885a910de4a9c102809f0982068c49284bd101607e4790416381d2041c07588d102c6130425e83ab00c60e5c4378195013e1a74492416382aa063423d824082b704bc083815111a2) (ReplayFast.packedGroup 6 0xa2004c01d0006002c1bd837909420edc1e1801305e6013c0048ddb00cd0026009800b00060bcc027801d091e14cc1bb837b06f2128400480490e7201bc45981c125461482024c0130016013c00e83c3009202b400e848f020e002c1bd837909420edc1e1869f118e0adc15d86eb044a0d1412e80c0809f143456e4003801600741bc84a1076e0f0c009804f00c2000c08382ef11c20aa427586e50d7e0a92001c00b020e018402780ad002600741e183c7076e0f14004837906f60ddc29984a10122000c6d0805e8007125c0018207035a4134277409185d212840d6813b01e63842030c01d078a0f1c00981b080bf229c463404f80260024107401b80be3ae2005c01d078a004c04885510b1a002c1528af71e2a03441a78d6e80170074048837d0b1a153c00480130156002c102916900360c3c0688118803704a4279400b802600741e383c5009e002400d80910b1a0df4055854f091e0e9405683f3018201340308207055a06b4096866b01a213cc80882f302363bbc37685c3101e1e3c00582911dce2b4456d828d15cd02ae2aa854f041e02b40c3811309e6025e103830f055902460048013012d006e00e83b7078e0f0c00d8497083e106c20780ab03260244096812b015e03da00dc0090026006c04bc457041d02565f48b3701862e5a00dc1c7001200741e2801b162a19e4588401b803a0df42c685550aa200241e283b70786004c04a809713221b1c8ba80d90036099415240d9918e1d4c0c34097802600741db83c5001216341be80950aaa236422f811902261ce4305830f0549025622784ee80cf074c808400b894e47a407682768013002c20e838b003a0024247858900260c0202fc5330252049a005c01d0012123c20e85890a6612846f24009803a0f1c004846d094200741e3841d092e002423683b70786004c005805f070204b406a405f802600741e183c7076e0f142c4841d092e0024236800b0c4219ac0fd80970a6603048c5801700c2017c70c81ad16321a8444e86eb05e22b8c64e8d1318e2152465d400b8ee202b43b8811302d2019c04a40098012002c02180c10ee1033615782b715b9013e00e83c5078e004c0ba8013003a0f0c1e383b7078a013a055c013016a107439c404f82e206240278b110d122aea027c15302cd011e05582f2803b004c02380cd02aa013c29980d9003a010c03485550c4e163410381131b8e4b74279810f09ba0c3c468812e803b004c107892d0b120072027c013009e0e0c313820e81b3011c00980d900d2153c31382ac81b303340238013041e08142c4862100a600f48b4877081ab14cc068892c819b004c1ba40478746135420e841b002602d439c80d9125a011c06680d107d204b40578880819b06dc09e83e9254e015c02c90e9025e05641888991124a0e22057cac91576030c56640698086158a027c043016a0e12024c1131b8d009e55681c680271e4c024859100d204e43d48027133e014c2608013040202b402785030d2613bc1db848f022608d446390bd11423c82027c04f038e004c100802703ae023c7e480ae811f124c0478698815f013c0e380130402009c0668125015e023c81d8d56819b19e433d8d53180e40ec0648b62815f30240648b66813b19e4104404f80261644024802700a61e4c0b8819b078a409c62881c703e60804000808f16be329c6ab8ccf1a1e013c0c880c91a6e04b4602408f890212241958a628027009c009808f0026009c02485910f5201a46f2859100921ea409380270026188481f8139009216443d4899f00de014c260879300d20274050c1290ee1027602987a900ee0eec01180d11d9e04ac275881701a9023e2c8804900a61ea43c980690a063792032c065038d01be0748126802701bc013859100921ea4034820b011e004c04e80bf0ee10276459812714c22204068408f841601bc013899f0b2201243d48139024e0474437406f804e267c2c8804900a613043d4879300d204e40d3819900fa40ec03b83bb04160d9c09386070e2a21bc0748789014206dc04e8b2b25461164066808f0cca2b8c3a882bc804f009c0c940658cca075a013c06f1b9a0ddc25a814f0026164402487a900d204e444a8027025a019420783a30a420e74874813509d501960a781c700de37341bb8487096a12ec05a859100921ea43c98069027202bc1f483eb082a01940a884cd06d505460e38817114e355c6d390230cde3562057c0b50272223c311836b034e01f42668789015e02d444781b50a4104d63508134829f01bc0c98dcd025218a405a879300de12d4105859100921ea40348771034e017402c809101ee103c34940f789d614844408d9701ed01be05a859100921ea409c812700de0e2443781510c52082c04e814e82a301240378151254e1d1c0e34129825205b20a8c04900de4a9c20e8139009202d42c887a9024e01bc1c4886f0416047604e877080df02d402485910f5204e409380e300d20db41bb91f524ba06840e3806f0786107420783c5076e122c29084eb00220004350874f23fa04d459e815104e633ea037c049016a16443d4812706ee49740d0806f023a05e20dac6a1115905e602485910f52049c1bb925d06d605b60968010823b071c3c9859100d204e40d383cb0776109c27586a1026a2ab2037c049016a16443d48139024e0ddc92e81a1038e)) (q (ReplayFast.packedGroup 6 0x4e424d4007810200640028037065e001a01bc243007602040028037009201ac1218231028614d40f789d300f201dc2398023094e209490383190226068c0f1826d08f2275407e8808806f0014040814300c2121401b8431021a481a01bc243009208c44e98061090a001400c82450102050c02f8bc5015e0c640d18479033201ac90187fd1d9a3b4c27b838f076215bc05288050eee1fe401b85370462035c089826d030e0cd407e8067064e05e40ac811c80cf0a4c12987eb0dde2032030c243007708c44eb4037807600dc091405f80ae4a9c01c84768093090c11889d70a6a0914040800507d209dc10b84a50092050c2428825016d012600283e9037a2a340ed40198872006400280b500c1006600c80490ada08fc0bf4049848a15fc05a801900be019c0d4804880cf01bc3b8405f816a0ccc002805f0032050c1b180a301221dc40d48bc507aa0f0401c8067118d025611d80cb042900b61918a6c803300b400c8245012302d4037c12906c500b600c8005048a02d44fc8027800a1d8a00cc019004e00140e2817f0ada050c1248923068605f422888b4804f14d400280f3012a02d448680de80330064013800500de00b40a081c50ada062c0b5892302f900b6013806f0272006400282770b0a05b4238802c80df00640bf820f00de042c05a406f803205fc0028094804f041c06d8091004e0064002806f021e025424d8153124605f40c1842b083222d407b81b6830700144d4836a821f0064048806f000a0932037c005010201ba06dc54f0b0a16042bf8add2022081c04b80da8123006400280910b0a160c24d824c812305042d1846f03060014842866901be017a013c5350032009c00c8451000a0254037891d02fd009e1378027000a05042378183210a19a410384710c05006600c82450b46001429a80b500be024405083e9046a073200cc2450032154c09481c08033091405a8535037200140948bd7018a3012002c005016a006206ac10f038d0246335809080df01bc0e340678cd6019a02ac0d500a905860b08054852b19ac26a402f805e071a143c66b092d09de81781c684eb0b4c0e342738cd6408a137c4c7038d07160e281c684d715740e342698cd60cf2133c2f5081906ee17a81ba84cb19ac180426380aa0f240e341818302071a12fcf3f00a90486090805484bb152c0e340fb81f6071a0e1c1c300a9060e0c1805482b3056402a4083810601520bfc17f038d096e17a83468393072402a41738cd605ca12cc2f50841093e20081c681eb03d402a424d8c2e071a124c2f5063909063358996846b0ecc02a422f838e0bd41c3422b8a160152114c0550cd60a5a112c66b075d088e3358228844319ac3d8421f8cd6185210ed09b00a908669338054842f22fc0e3420b9ea6071a101d18300a907e654881c683eb0c4c0e341ed8cd626420f5c2f522d1079e94c805483c319ac6f241df8dfa071a0eec89d038d075e1f781c683ab0c5402a41d38cd64a220e8c2c100a9073e1858054839b46c402a41c1925e01520dcc92d00a906de43c8054836b19ac89141b3859e01520d6c2f52225068617a860a833719ac88041918cd644520c4c66b21d905e63be805482df389402a416d87c201520b3c72900a9058e31081c682a7187c0e341518d0a071a0a7c683038d050634081c6827b19640e3413b8ca6071a09ac5df038d047e32b81c681ef172c0e340d98cd6198a050c66b0cc1025634781c68127189c0e3408d84d20152032c2f506ad01161a78054808333741044017812607c2007c017001e4a9a00cc005032603440968135000a00641d2810700ca01040c9804501a204ac09685090a6a1dc41e883bf07a602340e3848b09d6082c315862317f201f445386a107ee441c4d3834f15c5023609a84eb0922036437188ad09dd01060328041000a064c00c80d1025a0254002800307ea0f4c63e8b9718be3214046856f03d9019600281930032122c1d2853500060344095812d0142079c305835300ca0f4c3b84041808200140c98019091614d406d812b025a050410780a188221dc41e883bf026a03da020c14103650066002819301a204b400c8055064a05ba00cc535000a000c02083a307d210d4315819301a204b40508039254e005c87480150256188c1a788790b5604ec08f82190be200e40d9807d003208aa09dc881026b2b240628acc823f00140c980d1069e0fa429a900a822301d44ea40a1800a02840c94041800a000c314819303ce1234105860b0c52083c10580d1079204b4187877102de058c5e280410346421440582730ed10106314820f178a069c2774005800a0444002804106860014020821e800b0014212811e800b06cc10780990009044608881eb043d044608880de823b0cb44eb89dd1f9a26ca002c0050365043e314806081e7082c101806081db45d402a40c183720152048c2e3229e168c1ae8b27012210c2057cf95123e0d9a055c2090cfa0842051c5150a3610ba030c06108610246009873880df18a43474067914e16942f340618026083a02fc535016a188c551404f899a4a9a024cbc50799009e26b81c6803b1a44013400b902e028a004cdc9024d000e0018009072a071a004c003001600741db800900920bac37080f9053501260048003003a002c1bd83c5076e0f0c00983930942120c03384bb050e) (ReplayFast.packedGroup 6 0x11fc93d85c500ea009c036843f000a1b841d6851f0a36002c07c84eb037a22cc5358065038501b608391bf09f6002c2948ed50ff6171403a806d25ea10fc5098a1b142a0fc401783ad25ba23dc03b807a80db001400589d113b626cc4ea850f12ed009e002801907c6146c27d800b0a523b543fd85c50faa29a423f927b004e068406180658982371c7fa809f0006004c0968065019a0c9408983bb0129009e27d800b0a523b543fe8e851cf229ec2608dc701c63b0c094817914390066002800b00321c5c013806d00de249438c89f114f62a1c23f889880df1c5c003836d124a1c64002851109f6002c2948ed50ff617143ea8a6914f611fc2018731095901b601380190a5201bc38c80a2804f00640c28719018e002c294851109f63b543fe87f50ff21f6c4ee8a73053a2a1a00cc019030a009c05b8529030a01bc1d680e5018e118427d800b0a523b543fc8e5d0196274c97a8a131b1a05e41748f7f00da257a065c4fb001614a476a87fb0b8a1f5426485230006423408840c7801614a40c2806f09f63b543fd85c50faa031a013c00b0a52061403784fb1daa1fec2e287d5016e009c063ca730a46000c84680c380ea29ea013c005004e1b843648185001614a423084fb1daa1fec2e28847066a034496e8075085102de29484fb1daa1ff43fa80b70eda00b205bc00b0a5201bc27d8ed50ffa1fd43fc87db13ba29cc54383e50539009e0058529030a01bc23084fb1daa1fec3ea87f90fb60eb407287110592009c4ee8a7307ca4244291838d09a2000c86a83aa804f0b2407283ad030a02e4294806f08c213ec0138847066a034496e80e5030a02e423084fb1daa1fec2e287d50ff21f6c05b85231e12000c1c684d121aa0a0a05bc00b00ea29aa013c4fb001614a476a87f90fb6133c36c806d1e12284c174895e8033001427d800b0a523b543fc8e5d0032236c534806f0ab602cc05e80bf0c72009c3a28a670d9200f200cc47f0032156c0948d5b04220a2c62040b5842207ac48340198016028c00c89d3015f002c27d92f5142614a476a87f91cba3acc11b8a710416257a00cc0a308fe13ec00585291daa1ff43fa87f91cba13242518885110618e400c802d1ab60844586801d1b26190476d85b705f61ecc436834a803313ec00585291daa1fec3ea852307ca11fc3fe8e851c960eb407283670032183c0b180930e6a1194204878906da030c164908d020612ac4ea40a388fe04540058a7309f614a476a87f90fb611fc4ee80bb1f8a18e41f287fb0faa183c20480a5180a00747ef8c7508a24442037c005001629a452f84c913a101b629486c909a61c44164908880a3001400589d714c62a044798a6c805b002c4ed843f14e100a60fb8209050a05742b7806c8023061422e400b86560b6c037800b002201440fe802905e60a8c016830c80a3041c16d800b002207f4014802305e5002e0058051022604a4195836480a3002c083817b002214cc0938087014601447d18ff30619014600280110a6605ec0058127020e02c404380a3222e3d2425080af028e07cc8828f2102423c0c8c5832111a2060402840af861a07e46ed40a3800a43bc08c4069815a02c408384a1096616348728ddb00d21a6c070845109bd021e2998127015a02c42508505026a420c96e864503be1aec4638069072e05240ee8366801705ec001801100161304840806f81a20cd4094811301c60b6c1958361010e3af2005c00502f6000c23082db002214cc27f807302aa01bc071812720fe12fc26280a50d523d2488b82390016480c484880509a603c43bb83ff01ae26f405c8079a1be05e2005c005020e05ec4f78a010a5e19247578a03137201e409e8355045e002a037c07305b6040c74287bb05b60cac1b0833501a209c2008c0a300de004411c8f8113f5028e00880a3230a1fe472e902d047215847c089fc814700447c091b48023001431f806f014602bc0088561236a1b8419582db09ea3c943f192b101ce1adc038897f051e0ba412881d0802302bc195806f0d822abc9588e3d0d6e039c55b80ef04f20d5400840af80de46143fd82390b8a01d44fd8005230a1fec2e2807513da11fc7258239048e090c2a2833509f60cac16d81070c7e15844fe8e630676055c354860f01a205e407a8945000a1b84174813507fa08cc38888d102aa0eb2051c32b0146289c5128561256228a2051d1850ff608e42e28075136d01be37686c10d6601ba048cbc50d8e2004888808504ea31d2045c005093618cc06f407b978a0eb4068803900f64af400a805d1b9a15cc14d86e10532120c1758ce3225600a2027c333094214cc282908d1082013c35d825c80c70114011403d837a0eb40178007007a022a011c0050dc203e414d85050a661284068812f20fe4b74093831f1c321634021805300c6008a040c00506aa057c068872521c901e626d825e80df0cac0f84067836206ac02d92a680c3001422a405f800a111c1a14049800a222201bc005089900b62828572804f246c8c340198ff61f543fc87db103e3c2431c838d06120f5c307836d08c9001e1d6853e800b00dc003800501aa009c00c80050039009e01b8007000a00b45eb8091004d00b601b8019005a19f45ed403b84f62f02016c005018e12242438475000e064c04880d1092a07a4823802d027d00de05a8007800e))) (q (q (ReplayFast.packedGroup 6 0x6c014800b003e2a0438c88e714c601cc0178a6d13ae014418183350046285a014c0050016006c53a80750fbe1f6c00f8a8114c6275c2348a6d005e1384039836f16be000c5ae401f8ac2006e002800b14c600243548a7f002e29d4297801b142e35fc4188e4b003e001429984a11d5a073c09b8167027e04f429c875c803f0024354800b14fe35fc4178e5d15024aa44eb401b8872007c0058a7f00360d541c88a808037006c00f800b002e29d40148081098201cc19282548053002c0688a7f0a0200243548a811e222d6c61d884d0202437200dc005003e002c00b8a750a661284473804502f20864068801b150203d4058871911a2014200fc005001603e400b8a750a66128453f88e714c60cd4068801b025e02c405c801f043203d454088d1006629b44b889d6803f00140058a630a5e29fc28082e11d5a0afc42284d30d9a1dfc74e8a8100331304040401789520046360800980160044004819f001600440048a750d6e1f8c073817902523132004c00b0022239c2998017001201ac03980710982258c6e384bd08a203a421c8003003e0e64116812916e5005e008800b059a0b7c1708a1712c648d453f40098016004400480e3002e3fd484684ed14fe1acc06882d7066a285c29d83551501005e002800901d6038c005801114c614bc1b6801702061dec3ea8e4b0032186c19780a91c6e102a00cc013000612d407484a101a204ac152800500160a6427581bd077600cc5af4017800a014c0248005001613841b6801114c60b9c3eb840700062d7c08981651789002600285330016004453188e721de13cc2628dc706da13042708169024e002405280430a9e0b9c3ba87d701ae101c05c80ad012e061a008c529002201cc02d8533002e35e445887fe802f001402d80290022005c00c8073001613845af8003211a2b8a02dc00500b600a4008801700e6002c27084fb0a523b543fe8e851d9a0174164901101c6041402f8e450995017600280730016138429e87ff01e20174508405f800a01cc74284fb001622e4082810301e20b5402ec36f1429016e0028011002e0064009807309f6002c2948ed50ffa3a1402d4029800a004400b801900e613ec00585291daa1ff474280290026016e6eb8a11041a2854877908d01c62b8c0814029800a00a400b801100e6002c27084fb0a523b543fe8e851bae0e9c4a58d790ffe2854071836d21c500a60088bc500b601cc294802900ba093c0d582c91af2038c08c405d80222f140d3805c8053001400881550032000c00780290136047c09d814f02a2017412c8593023606da02ec011178a005c039852903461c345718d791a3a0a2c0fe4029800a004400c80b1254e017400584e109f614a476a88050eee01cc05280d70172055422f851707c6147c014800500222f140078017003201cc00584e109f614a476a87fd1d0a3b3402f85b70352132c795901080bf001427d800b0a523b5405287fb0faa13bc30780930a821024534803794224bd44e84029800a13ec00585291daa00440528057002e00645e2805b00e613843fe8e850ff61f540f98dd7142226cc204807f0e6607fa00cc01900c2017a00cc00500e600040f281cb09362d9c81f8b40802f004400c803700e614a400b8bc5005100de00280730016138427d85291daa20143bb80a901ae02e44be8178802f00440398529002e00a65b581f704fe0a2c6bc4017802e001400880730016138427d85291daa1ff47428ecd054a046407180d100720414151880700cd005e0088029041603e40a2814703464a9c0fa80bf02f204bc19a8037002e044c3b44037800a01cc00584e109f614a476a87fd1d0a3b3493c8e930a66134c1da8fd3150d00a60028019002201cc00584e102aa2d7c01b8029194e016e02d8199033a4a9c01c9010806f0014039800b09c22d7c054806117ad00a6002801102aa05c400c8291001613ec2948ed50ffa3b343fc87db03f207d401489c9015e29ca014c0730016274c261859b1da50066002800b09f614a476a87fb0b8a1fe472e89d1003229a47598a67000a002c4e8823712ba48d42264019800a002c008807309c213ec2948ed5100a1ddc3fd85c506aa1b1c06880b901ae02940938533006d0046002800b00320044019847f04ea04f428f80651e862842008c0650032002c01480b90d8e26cc05d8a13027a0042014c4fb0a523b5400c8065100a1ddc036816f0dd20d543638e1525b607d409481bb0e4e0c1409e826f011602d40528fdb122608bc00189a10052063c0a5406d8032098c0058065003201b47de8a1a80cb0064032806d8dba0eb4072870a80cb13ec2948ed50ffa3a147be8005003201bc877806500ee01b40a3813f03aa03041154077800a01bc87784fb001614a476a87fb1c96171493c90f5006d01be14882ef202101b600284fb001643bc93c90de80cb13ec00585291daa1ff474291e70fea259c77b8960804f0614059401989f614a476a87fd0fea009c3b680050032009c1f184fb001614a476a87fb0b8a1f5403a806514ce00b453c847f030a13047fa8d5b04220db497e4065800a13ec00585291daa1fec2e280750032009c03681070a360eb40728d8d05d201bc21f806514be11340de82af004501be27d800b0a523b543fe8e8513aa24fc96e80e31dc9019600c83e309f614a476a87fb0faa) (ReplayFast.packedGroup 6 0x1bfc3838705005e081c04c84ef0896231a017cb11006e2c52011c3db00261c14017870721024bac011809d006e44d462240238e0a35840168d5700464b0c00140238e0a22f401784ef0e0e42043a483fb04360eac0de8022805f22f4382804f121e028403b82cb005a00bc1d440a1813e028203bc18d059500ee03f8003017201fc0fd803d018a1dc45e781310f0a1e3c6278b9f00ee067401d40a18136000c0de8282800f02ac003408f8876001a002c005011e001a04ec09d000d014e0028052813f001414a80068137001c0028286812f001c002849e812b0374003409384e6001a048c007000a09a2045c007000a0992044c395000d021e0b9800680ff0014120800680f718f400340798452001a03bc225000d01d6111800680e30884003406f800e001410f406da53a001a034c1ed000d019e003800503c1019600281d3000d018e00380050369017e858800680bb00140cd800680b7001c002819080b300140c4800680ab001c002905480a33d6c003404f800a1c52024d047000d010e33a8006807b092c00340378cf2001a019c613000d00c60028e05000d00be33d8006805b19f4003402988fa001a013c481000d008e06c8006803f19fc003401b9c02001a00cc23d000d005e19781248023001c002848909023db2005c0a1000d00262609080800f00140118019000e13ec0058009002200da004c0090d52001c27d800b0046390400c801a8023005c00880090d52001c27d800b0a523b543fd8e4b004647341978719003204d43fe8e850ff239742998505003e12fc07180d112ee0cd44d98f0f206a134c5098e8d04d5007e0028107002e00440048715003d008e002800700121aa472080110ac2041c00c801709f6002c2948ed50ff61c6c50e8a6914f621a423f8fd90a661ae435d80e3243e007e00180868037285497a89d4803300440838561000e13ec00486a90016390400d801914f5006e002800700121aa47208011020e005c17486e1026a13ec00585291daa1fec00d89ed13aa11fc7ec90df099205e410e8a6b017e02f48f791fd007a0ff4033401b8022041c00384fb00121aa400cc02321be011200bc005000e13ec00580110a523b543fd8e4b00121aa400b88590032151c2b08969239a0c9403183408033004400b800709f6002c2b0896925ea24fa00bc00709f6002c2948ed50ffa3a148f38017046e26ca00bc011020e002c00b8019046e275409680228033001c27d80090d5201e200bc0071cb60022008c0050016001c00b847f14ce004427084c100121aa429490cf1f7a3d7c0718a1111d201140d94017800a004400384fb00121aa40058f0d0ffa1fd400b871d14ce3d947978d7d14d2242400c8a10802f001c78687fd0fea1fec3ea80110a66128400486a90a4e005c86782e101c63cbc0938909014a130447490811e420db48668030802f001400385271e1a1fec72580110a66128400486a9001639a47ec801b039e005a00dc011020e006c0bc8045025202fc02a80f50459006e0038f0d0ffa3a140058ae3143603c48f389111212259c03584510982061415c4017805a2a1a003c005003601ac0058a6300121aa40038a750a56039c97c85c5106200a453f82e11e5e0ef2003c00b002e29fc00280090d7614cc00f8007016202b4013801b0016239c44a811320fe179400181d6802f001c00d806b0016239c00486a90a020b840898eaf142e275c00b8a810d9a3d944178e5d1efe05e407a814c802f0014013800b0dda0024354801b00d614cc4738007003e02b405881131d5e285c44a81c9067202447a4822f0acd001e00d806b00121aa4005800714fe005c53a8533024e038c068812905c23abc19a8103142e1de436381791cba36545404017802e001e005800714ea00a600284f50016009c00d806b11ce298c00486a925f21f8c3f287e90bde1d9c40d8a170dc205e405f80bd101200f426884e10fa1001e0028027003e006c0048533024e1c5403d8007026a013a013c0050052002401385610d82128429984c1010200bc0e7402780162a040058043000a00a40058a6d14c6012401389d6805300a400f801b01624a9c02b8059025e0144019802e80a3001400f800b003602c4953805714c629b403580a509e229d429984a102f2073c50b8a810882275a024c029009200cc0224049803e02c400588e7015a225409780d10036002429984c1004612fc1d0800300d100ce00580508053002c5368033009200a453a8533024e0344028c33506aa2a0439180508093007c005804500aa010e53a802981ce00a2019c005003e002c5318009142e00bc4eb8303150203ec09f8054805f00140058a17059a298c13385611f7e29fa014c0050016298c29584f514da0f94019801b00d6002435483cf10d61f7c26887db087a02ec4eb40278606285a00fc0050016298c30d801b00121aa419790f5024a21142c3860d0c6a1f642ff86010bf6148c2098a6d00c2009a00dc4390086002400d80290a0a128400589d7003e285c024857312c60b7c5a787051b4605d200fc0050086006c005801f1502298c07882cd0db20c0c954834914da21340178e850f5a07dc27f829f0211012600d8135001200a435d85050d7214cc005801f15021c6447382e901fe06c44c281af032a004c0b0874904b60c94074811300a223440444043800a)) (q (ReplayFast.packedGroup 5 0x2fc5af8c41178a002c953814505fd00060448009004e00cc29780030e3200041d684af0e1a1c4c35486c90e6a20f44228e5d1cea01ec78689d68017002403f806f015201845ef40078012009c3a0809b00da01246ac40058012000e16e8005000200cc53f802705c2346403f8d0f0006001c299802f0015001e53f8a7500b2192a002c00100320014003800d0a5e00a482587fb1c961fe472e84f90ffa1fd4028805f13ba080c03c80ed010605bc09f81d50cba01c465388ab136500363598004800f00a400284f90066397a002c01905ba276a000c00d000201fc00b4001802600340028001024a3cdc6b4400180260014000801b000e00440168c830512356a008c0111aa5006e00280010026006c009801d040a018c021801f172e084c5f0803b00e22dd200fc0050026010c00e80c5003e1da45f4828903d1007e0028013005600741028f191ad60a041448c8a803b00140008013003a007c6a68285051231f200fc0050026007c0898020803f0014000800d002600740158019007a07ec052806b093200d409887850f161e343c787970f921fcc01b837106e6009c08987430f960094113924701ae1dcc3bb81d910521acc0cb801e806f04c43c2803503f602c40898743254e013402b802502ee095a015c00100260074002802b006e006a00ec5890006015400e4037800a00dc5b58b37051207da01bc0950086032401b86a517d2302c089828d17c900de6b58c8b051a044c625402b80c6022c10285890036010c3b8809500e200aa00dcd6504120a2464240138002001400980410b16080403e8bdb019e2d8a009c00500020034009801b1f4635a401682dd022a002c93c906b006e068c1fd8282806f1adc043401b800a0004006801b0b16015403e80430057056c5f0401b802600b408a801b0652008e0d18bc48037149400d81a3037d006e29281bf07a2011a006c001000a183c01b804080173fd404f84c080030004019800985ba025a000c005000235a40f8806300ba01942bf86010bfa002a000c0050012018c02e80650afe18042fe80010017041c1928133011a0a8c6b78261005600340d28df080130494144828b19121ebc624400580461b0400285811e92024c260853300360694048803f00b6081c04c86c31186041c08980750772231a002c00500120c140428023124a1b02004c0230096016c3608f49222e128425c82ef002203440408045055e002c0d6808f0a42111404d40058226008c02d80051512029a002c0230d82016c002809f00060022017c58700b2128403340238046161c02e91ef1e4614cc03340238046029c38280050046026c10780b1020e) (ReplayFast.packedGroup 2 0x16e80d30002000c00c89dc8007079c0024001800e000c00080730e82002404f802716be2c3c007800b1882045c08980390aca00541ce845b1b4201a401880531125002e004809f004e084413e82ff0046343a001c0090002027c03980270252))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27619 : (runProg 6 (evenMask 217) (s27619,get4 s27619 0) p27619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h62 h64 h76 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s27619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,(R (R Z5578 u87 87) u112 112),Z1140,Z1140⟩,⟨Z1962,Z7159,Z1962,Z1962⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z191 u76 76),(R Z4380 u87 87),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1321 26),(R (R Z5782 u96 96) u112 112),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2065 8),Z7477,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2867⟩,⟨⟨(R u12 Z579 12),Z4617,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1481,(R (R Z6597 u64 64) u128 128),Z1481,Z1481⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7739,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3087⟩,⟨⟨Z999,(R Z5419 u87 87),Z999,Z999⟩,⟨Z1775,Z6913,Z1775,Z1775⟩,(R u113 Z2550 113),Z3439⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1157 24),Z5679,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1983,Z7221,Z1983,Z1983⟩,Z2764⟩,⟨⟨(R u65 Z239 65),(R Z4476 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1385,(R Z5829 u112 112),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7538 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u78 Z715 78),Z4690,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u26 Z1520 26),Z6722,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7776,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u45 Z3117 45)⟩,⟨⟨Z1025,(R Z5469 u96 96),Z1025,Z1025⟩,⟨Z1833,Z6960,Z1833,Z1833⟩,(R u49 Z2591 49),Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5732,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2021,(R (R Z7282 u64 64) u128 128),Z2021,Z2021⟩,Z2801⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4524,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1409,Z6058,Z1409,Z1409⟩,⟨Z2204,Z7602,Z2204,Z2204⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨Z883,(R Z5331 u87 87),Z883,Z883⟩,⟨Z1581,(R (R Z6817 u64 64) u128 128),Z1581,Z1581⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7822 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3211⟩,⟨⟨(R Z1091 u87 87),(R Z5533 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1873,(R (R Z7000 u64 64) u128 128),Z1873,Z1873⟩,Z2652,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4313 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1304 u90 90),(R Z5762 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2049,Z7434,Z2049,Z2049⟩,(R Z2835 u87 87)⟩,⟨⟨(R Z455 u77 77),(R Z4566 u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u26 (R u12 Z1429 12) 26),Z6334,(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u107 Z2233 107),Z7695,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z971,(R Z5376 u96 96),Z971,Z971⟩,⟨(R (R Z1648 u16 16) u64 64),Z6874,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3322⟩,⟨⟨(R u24 Z1108 24),(R Z5553 u87 87),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1889,(R (R Z7035 u64 64) u128 128),Z1889,Z1889⟩,Z2673,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1144 u88 88),(R Z5658 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,(R (R Z7169 u64 64) u128 128),Z1967,Z1967⟩,(R u113 Z2725 113)⟩,⟨⟨(R u1 Z195 1),(R Z4388 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1325 26),Z5789,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u8 Z2069 8),(R (R Z7485 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u12 Z589 12),(R Z4632 u112 112),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1497,Z6646,Z1497,Z1497⟩,⟨(R (R Z2294 u76 76) u112 112),Z7754,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3098⟩,⟨⟨Z1003,(R (R Z5426 u87 87) u112 112),Z1003,Z1003⟩,⟨Z1781,Z6935,Z1781,Z1781⟩,(R u113 Z2554 113),Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1161,(R Z5701 u112 112),Z1161,Z1161⟩,⟨Z1988,Z7244,Z1988,Z1988⟩,Z2776⟩,⟨⟨(R u8 Z263 8),Z4484,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1390,Z5842,Z1390,Z1390⟩,⟨Z2155,(R (R Z7560 u64 64) u128 128),Z2155,Z2155⟩,Z2946⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4700 u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u26 Z1530 26),Z6739,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7783,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1035,Z5480,Z1035,Z1035⟩,⟨Z1850,Z6964,Z1850,Z1850⟩,(R u113 Z2605 113),Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1219 24),(R Z5738 u112 112),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2026,(R (R Z7289 u64 64) u128 128),Z2026,Z2026⟩,Z2809⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4536 u112 112),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1413,(R (R Z6098 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u43 Z2213 43),Z7615,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2999⟩,⟨⟨(R Z930 u90 90),(R Z5336 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1590,Z6835,Z1590,Z1590⟩,⟨(R u49 Z2495 49),Z7828,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u24 Z1096 24),(R Z5538 u87 87),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1877,Z7012,Z1877,Z1877⟩,Z2660,Z3639⟩⟩,⟨⟨⟨Z139,Z4328,Z139,Z139⟩,⟨(R u26 Z1309 26),(R Z5767 u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2053 8),(R (R Z7443 u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u78 Z492 78),(R (R Z4571 u96 96) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1448,(R (R Z6398 u64 64) u128 128),Z1448,Z1448⟩,⟨(R u107 Z2240 107),Z7708,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z984 u87 87),(R Z5381 u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6882 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R (R Z7851 u64 64) u128 128),Z2522,Z2522⟩,Z3372⟩,⟨⟨Z1112,(R Z5558 u87 87),Z1112,Z1112⟩,⟨(R u109 Z1918 109),(R (R Z7081 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2677,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1149 24),(R Z5664 u96 96),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1972,Z7193,Z1972,Z1972⟩,(R u62 Z2742 62)⟩,⟨⟨(R u1 Z206 1),(R (R Z4402 u87 87) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,Z5798,Z1360,Z1360⟩,⟨Z2087,Z7499,Z2087,Z2087⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R (R Z639 u14 14) u15 15),Z4652,(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨Z1507,(R (R Z6686 u64 64) u128 128),Z1507,Z1507⟩,⟨(R u45 Z2309 45),Z7759,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3102⟩,⟨⟨(R u24 Z1007 24),(R Z5444 u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u43 Z1792 43),Z6941,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2558 113),Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5711 u96 96),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1992,Z7255,Z1992,Z1992⟩,Z2783⟩,⟨⟨(R u78 Z290 78),(R Z4496 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1394,(R Z5856 u112 112),Z1394,Z1394⟩,⟨Z2178,(R (R Z7566 u64 64) u128 128),Z2178,Z2178⟩,(R u62 Z2958 62)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4720,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u78 Z1553 78),Z6760,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2360 109),(R (R Z7793 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u62 Z3163 62)⟩,⟨⟨(R Z1041 u88 88),(R Z5521 u87 87),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1859,(R (R Z6970 u64 64) u128 128),Z1859,Z1859⟩,(R u113 Z2616 113),Z3609⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,Z5749,Z1254,Z1254⟩,⟨Z2035,Z7406,Z2035,Z2035⟩,Z2815⟩,⟨⟨(R u8 Z366 8),Z4550,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u12 Z1419 12),Z6178,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 Z2223 43),Z7623,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z934 u90 90),Z5364,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1611,Z6848,Z1611,Z1611⟩,⟨(R u113 Z2508 113),Z7834,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3252⟩,⟨⟨Z1100,(R (R Z5543 u87 87) u96 96),Z1100,Z1100⟩,⟨Z1881,Z7022,Z1881,Z1881⟩,Z2664,Z3654⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4332 u96 96),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u26 Z1313 26),(R Z5771 u96 96),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2057,(R (R Z7452 u64 64) u128 128),Z2057,Z2057⟩,(R u24 Z2844 24)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4578 u96 96),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R Z1464 u76 76) u96 96),Z6518,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u43 Z2244 43),(R (R Z7722 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3067⟩,⟨⟨Z989,Z5386,Z989,Z989⟩,⟨Z1754,Z6892,Z1754,Z1754⟩,(R u49 Z2526 49),Z3380⟩,⟨⟨Z1126,(R Z5565 u87 87),Z1126,Z1126⟩,⟨(R u109 Z1931 109),(R (R Z7127 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2682 49),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1153 24),(R Z5668 u96 96),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1979,(R (R Z7201 u64 64) u128 128),Z1979,Z1979⟩,(R u62 Z2751 62)⟩,⟨⟨(R u65 Z226 65),(R Z4420 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1371,(R Z5810 u112 112),Z1371,Z1371⟩,⟨(R (R Z2100 u72 72) u112 112),(R (R Z7521 u64 64) u128 128),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,Z2916⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4674 u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R Z1516 u77 77),Z6713,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u109 Z2316 109),(R (R Z7765 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z1018,(R Z5465 u96 96),Z1018,Z1018⟩,⟨(R u107 Z1819 107),Z6946,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2577 49),Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5716 u96 96),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1996,(R (R Z7264 u64 64) u128 128),Z1996,Z1996⟩,Z2787⟩,⟨⟨Z300,(R Z4514 u96 96),Z300,Z300⟩,⟨Z1399,Z6022,Z1399,Z1399⟩,⟨Z2200,Z7593,Z2200,Z2200⟩,Z2975⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5317 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1574,(R (R Z6805 u64 64) u128 128),Z1574,Z1574⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7811 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z1077,(R (R Z5527 u87 87) u112 112),Z1077,Z1077⟩,⟨Z1866,Z6988,Z1866,Z1866⟩,Z2645,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4274 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1296,(R Z5757 u96 96),Z1296,Z1296⟩,⟨(R Z2044 u111 111),Z7417,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2821⟩,⟨⟨(R u1 Z417 1),(R Z4556 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u26 Z1424 26),(R (R Z6230 u64 64) u128 128),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2228 107),Z7630,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z958,Z5372,Z958,Z958⟩,⟨Z1626,(R (R Z6855 u64 64) u128 128),Z1626,Z1626⟩,⟨(R u113 Z2512 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z1104,(R (R Z5547 u87 87) u96 96),Z1104,Z1104⟩,⟨Z1885,Z7027,Z1885,Z1885⟩,Z2669,Z3677⟩⟩,⟨⟨⟨Z183,Z4368,Z183,Z183⟩,⟨(R u26 Z1317 26),(R Z5776 u96 96),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2061,(R (R Z7460 u64 64) u128 128),Z2061,Z2061⟩,(R u24 Z2853 24)⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4600,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1468,Z6562,Z1468,Z1468⟩,⟨(R u43 Z2248 43),(R (R Z7729 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u24 Z994 24),Z5404,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1771,Z6904,Z1771,Z1771⟩,(R u49 Z2530 49),Z3432⟩,⟨⟨Z1130,(R Z5573 u87 87),Z1130,Z1130⟩,⟨Z1955,Z7142,Z1955,Z1955⟩,(R u49 Z2700 49),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,(R (R Z5580 u87 87) u112 112),Z1141,Z1141⟩,⟨Z1964,Z7160,Z1964,Z1964⟩,(R u113 Z2718 113)⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4381 u87 87) u96 96),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1322 26),(R Z5783 u96 96),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2066,(R (R Z7478 u64 64) u128 128),Z2066,Z2066⟩,Z2869⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4619,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1489,(R (R Z6598 u64 64) u128 128),Z1489,Z1489⟩,⟨(R u107 Z2270 107),(R (R Z7740 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3092⟩,⟨⟨(R u24 Z1000 24),(R Z5420 u87 87),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1778,(R (R Z6916 u64 64) u128 128),Z1778,Z1778⟩,(R u113 Z2551 113),Z3445⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1158 24),Z5687,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1984,Z7222,Z1984,Z1984⟩,Z2770⟩,⟨⟨(R Z244 u77 77),Z4477,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1387,(R Z5831 u112 112),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7545 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z716 78),Z4692,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u62 Z1523 62),Z6727,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2329,Z7777,Z2329,Z2329⟩,(R u45 Z3121 45)⟩,⟨⟨Z1029,(R Z5470 u96 96),Z1029,Z1029⟩,⟨Z1837,Z6961,Z1837,Z1837⟩,(R u113 Z2602 113),Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5733 u112 112),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2022,Z7283,Z2022,Z2022⟩,Z2802⟩,⟨⟨(R u8 Z354 8),Z4528,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1410,Z6062,Z1410,Z1410⟩,⟨Z2205,(R (R Z7604 u64 64) u128 128),Z2205,Z2205⟩,(R Z2996 u90 90)⟩,⟨⟨Z906,(R Z5332 u87 87),Z906,Z906⟩,⟨Z1583,Z6829,Z1583,Z1583⟩,⟨(R (R Z2460 u16 16) u64 64),Z7823,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3226⟩,⟨⟨Z1093,(R Z5534 u87 87),Z1093,Z1093⟩,⟨Z1874,Z7003,Z1874,Z1874⟩,Z2653,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4315 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1305 u90 90),(R (R Z5763 u96 96) u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2050,Z7435,Z2050,Z2050⟩,(R Z2836 u87 87)⟩,⟨⟨Z459,(R Z4568 u96 96),Z459,Z459⟩,⟨(R u12 Z1430 12),Z6342,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2234 107),(R (R Z7696 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z972,(R (R Z5377 u96 96) u112 112),Z972,Z972⟩,⟨Z1678,(R (R Z6877 u64 64) u128 128),Z1678,Z1678⟩,⟨(R u113 Z2519 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3327⟩,⟨⟨(R u24 Z1109 24),(R (R Z5554 u87 87) u112 112),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1890,(R (R Z7036 u64 64) u128 128),Z1890,Z1890⟩,Z2674,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1145 u88 88),Z5660,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,(R (R Z7172 u64 64) u128 128),Z1968,Z1968⟩,(R u113 Z2726 113)⟩,⟨⟨(R u1 Z199 1),(R Z4392 u87 87),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1326 26),(R Z5791 u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2076,(R (R Z7487 u64 64) u128 128),Z2076,Z2076⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4636,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1499,(R (R Z6650 u64 64) u128 128),Z1499,Z1499⟩,⟨(R u45 Z2299 45),Z7755,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1004,(R Z5427 u87 87),Z1004,Z1004⟩,⟨Z1782,Z6937,Z1782,Z1782⟩,(R u113 Z2555 113),Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1164,(R Z5708 u96 96),Z1164,Z1164⟩,⟨Z1989,(R (R Z7247 u64 64) u128 128),Z1989,Z1989⟩,Z2779⟩,⟨⟨(R Z272 u14 14),Z4488,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1391,(R Z5843 u112 112),Z1391,Z1391⟩,⟨Z2175,Z7562,Z2175,Z2175⟩,(R u62 Z2947 62)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4706 u112 112),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z6740,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u45 Z2334 45),Z7785,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z1037 u88 88),Z5484,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1851,Z6966,Z1851,Z1851⟩,(R u113 Z2612 113),Z3569⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5739,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2028,(R (R Z7291 u64 64) u128 128),Z2028,Z2028⟩,Z2810⟩,⟨⟨(R u8 Z360 8),Z4540,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1414 26),(R (R Z6099 u64 64) u128 128),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2214 43),(R (R Z7617 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z931 u90 90),(R Z5339 u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1593 u15 15),Z6836,(R Z1593 u15 15),(R Z1593 u15 15)⟩,⟨(R u49 Z2505 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u24 Z1097 24),(R Z5539 u87 87),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1878,(R (R Z7015 u64 64) u128 128),Z1878,Z1878⟩,Z2661,Z3641⟩⟩,⟨⟨⟨Z141,(R Z4329 u96 96),Z141,Z141⟩,⟨(R u26 Z1310 26),(R Z5768 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2054,Z7444,Z2054,Z2054⟩,Z2840⟩,⟨⟨(R u78 Z503 78),(R (R Z4572 u96 96) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R Z6446 u64 64) u128 128),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7711 u64 64) u128 128),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z985 u87 87),Z5382,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6883 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3373⟩,⟨⟨Z1113,(R Z5559 u87 87),Z1113,Z1113⟩,⟨(R u109 Z1924 109),(R (R Z7094 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2678,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1150 24),(R Z5665 u96 96),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1973,Z7195,Z1973,Z1973⟩,(R u62 Z2748 62)⟩,⟨⟨(R u1 Z211 1),(R (R Z4404 u87 87) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1365,(R Z5802 u112 112),Z1365,Z1365⟩,⟨(R Z2096 u112 112),(R (R Z7500 u64 64) u128 128),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4656 u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1510,Z6694,Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R (R Z7762 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u24 Z1008 24),Z5453,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u43 Z1801 43),Z6942,(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2574,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1205 24),(R (R Z5712 u96 96) u112 112),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1993,(R (R Z7256 u64 64) u128 128),Z1993,Z1993⟩,(R Z2784 u126 126)⟩,⟨⟨(R u78 Z291 78),Z4504,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1395,Z5857,Z1395,Z1395⟩,⟨Z2195,Z7584,Z2195,Z2195⟩,(R u62 (R u26 Z2959 26) 62)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4726,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R Z6763 u64 64) u128 128),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7795 u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u62 Z3176 62)⟩,⟨⟨Z1064,(R (R Z5522 u87 87) u96 96),Z1064,Z1064⟩,⟨Z1862,Z6985,Z1862,Z1862⟩,(R u113 Z2617 113),Z3612⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3918 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1255 26),(R Z5754 u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2038,(R (R Z7410 u64 64) u128 128),Z2038,Z2038⟩,Z2816⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4551,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1420,Z6194,Z1420,Z1420⟩,⟨(R u43 Z2224 43),(R (R Z7626 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3011 43)⟩,⟨⟨Z941,Z5366,Z941,Z941⟩,⟨(R u79 Z1614 79),Z6849,(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u113 Z2509 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3255⟩,⟨⟨Z1101,(R (R Z5544 u87 87) u96 96),Z1101,Z1101⟩,⟨Z1882,Z7023,Z1882,Z1882⟩,Z2665,Z3656⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4344,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u26 Z1314 26),(R Z5773 u96 96),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u8 Z2058 8),Z7455,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2846⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z4580 u96 96),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R Z6530 u64 64) u128 128),(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u43 Z2245 43),Z7723,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u24 Z990 24),Z5389,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1755,Z6895,Z1755,Z1755⟩,(R u49 Z2527 49),Z3393⟩,⟨⟨Z1127,(R Z5566 u87 87),Z1127,Z1127⟩,⟨Z1939,Z7131,Z1939,Z1939⟩,(R u49 Z2688 49),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1154 24),(R Z5669 u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1980,Z7209,Z1980,Z1980⟩,(R u62 Z2754 62)⟩,⟨⟨(R u65 Z227 65),Z4470,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1374,(R Z5818 u112 112),Z1374,Z1374⟩,⟨(R (R Z2101 u72 72) u112 112),Z7526,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4676 u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R Z1517 u77 77),Z6714,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u109 Z2322 109),(R (R Z7767 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z1019,(R Z5466 u96 96),Z1019,Z1019⟩,⟨(R u107 Z1827 107),Z6952,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2579 49),Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1210 24),(R Z5720 u112 112),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2017,(R (R Z7271 u64 64) u128 128),Z2017,Z2017⟩,Z2795⟩,⟨⟨(R u8 Z310 8),(R Z4515 u96 96),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1401,(R (R Z6026 u64 64) u128 128),Z1401,Z1401⟩,⟨Z2201,(R (R Z7596 u64 64) u128 128),Z2201,Z2201⟩,Z2986⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5328 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1576,Z6807,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7813,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨Z1078,(R Z5528 u87 87),Z1078,Z1078⟩,⟨Z1867,(R (R Z6991 u64 64) u128 128),Z1867,Z1867⟩,Z2649,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4276 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1299,(R Z5758 u96 96),Z1299,Z1299⟩,⟨(R Z2046 u111 111),Z7419,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2827⟩,⟨⟨(R u65 Z434 65),(R Z4558 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z6294,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u107 Z2229 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z959,(R Z5373 u96 96),Z959,Z959⟩,⟨(R u24 Z1627 24),(R (R Z6862 u64 64) u128 128),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2513 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z1105,(R (R Z5548 u87 87) u96 96),Z1105,Z1105⟩,⟨Z1886,(R (R Z7030 u64 64) u128 128),Z1886,Z1886⟩,Z2670,Z3680⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4374 u87 87),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1318 26),(R Z5778 u96 96),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u8 Z2062 8),(R (R Z7467 u64 64) u128 128),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u24 Z2856 24)⟩,⟨⟨(R u107 Z558 107),(R Z4604 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1469,(R (R Z6566 u64 64) u128 128),Z1469,Z1469⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7731 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u24 Z995 24),Z5407,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1772,Z6910,Z1772,Z1772⟩,(R u49 Z2531 49),Z3433⟩,⟨⟨Z1131,(R Z5574 u87 87),Z1131,Z1131⟩,⟨Z1956,(R (R Z7144 u64 64) u128 128),Z1956,Z1956⟩,(R u113 Z2708 113),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1142 u88 88),(R Z5581 u87 87),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1965,(R (R Z7162 u64 64) u128 128),Z1965,Z1965⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4383 u87 87) u96 96),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1323 26),(R Z5785 u96 96),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u8 Z2067 8),(R (R Z7482 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2872⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4620,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1493,(R (R Z6599 u64 64) u128 128),Z1493,Z1493⟩,⟨(R u107 Z2271 107),(R (R Z7747 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3093⟩,⟨⟨(R u24 Z1001 24),(R (R Z5421 u87 87) u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1779,Z6932,Z1779,Z1779⟩,(R u113 Z2552 113),Z3488⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨Z1159,(R Z5693 u112 112),Z1159,Z1159⟩,⟨Z1985,Z7223,Z1985,Z1985⟩,Z2772⟩,⟨⟨Z247,Z4479,Z247,Z247⟩,⟨Z1388,(R Z5838 u112 112),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7551 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z717 78),(R Z4696 u112 112),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R Z6730 u64 64) u128 128),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 Z2330 45),(R (R Z7781 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1030,(R Z5472 u96 96),Z1030,Z1030⟩,⟨Z1840,Z6962,Z1840,Z1840⟩,(R u113 Z2603 113),Z3551⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5734,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2023,(R (R Z7286 u64 64) u128 128),Z2023,Z2023⟩,Z2804⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4532,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1411,Z6094,Z1411,Z1411⟩,⟨Z2206,(R (R Z7611 u64 64) u128 128),Z2206,Z2206⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z921,(R Z5334 u87 87),Z921,Z921⟩,⟨Z1585,Z6832,Z1585,Z1585⟩,⟨(R u49 Z2490 49),Z7825,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z1094 u87 87),(R Z5536 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1875,Z7005,Z1875,Z1875⟩,Z2654,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4316 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1306,(R Z5764 u96 96),Z1306,Z1306⟩,⟨Z2051,Z7440,Z2051,Z2051⟩,(R Z2837 u87 87)⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R (R Z4569 u96 96) u112 112),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨(R u12 Z1432 12),(R (R Z6346 u64 64) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2238 107),Z7703,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z982,(R Z5378 u96 96),Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6879,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3328⟩,⟨⟨(R u24 Z1110 24),(R Z5555 u87 87),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u45 Z1892 45),(R (R Z7052 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2675,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1146,Z5662,Z1146,Z1146⟩,⟨Z1969,Z7189,Z1969,Z1969⟩,Z2731⟩,⟨⟨(R u1 Z200 1),(R Z4396 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1327 26),Z5792,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2078,(R (R Z7488 u64 64) u128 128),Z2078,Z2078⟩,(R Z2889 u88 88)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4640,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1501,(R (R Z6669 u64 64) u128 128),Z1501,Z1501⟩,⟨(R u45 Z2300 45),Z7756,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z1005,(R Z5428 u87 87),Z1005,Z1005⟩,⟨Z1784,Z6939,Z1784,Z1784⟩,(R u113 Z2556 113),Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1165,(R Z5709 u96 96),Z1165,Z1165⟩,⟨Z1990,Z7248,Z1990,Z1990⟩,(R Z2781 u126 126)⟩,⟨⟨(R u78 Z281 78),Z4492,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1392,(R Z5846 u112 112),Z1392,Z1392⟩,⟨Z2176,(R (R Z7563 u64 64) u128 128),Z2176,Z2176⟩,Z2949⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4708 u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u62 Z1534 62),(R (R Z6747 u64 64) u128 128),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7786 u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z1038 u88 88),Z5487,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,Z6967,Z1853,Z1853⟩,(R u113 Z2613 113),Z3575⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5740,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2029,(R (R Z7292 u64 64) u128 128),Z2029,Z2029⟩,Z2811⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4544,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R (R Z6166 u64 64) u128 128),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u43 Z2216 43),Z7619,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z932,(R Z5353 u96 96),Z932,Z932⟩,⟨(R Z1598 u15 15),(R (R Z6838 u64 64) u128 128),(R Z1598 u15 15),(R Z1598 u15 15)⟩,⟨(R u113 Z2506 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3248⟩,⟨⟨(R u24 Z1098 24),(R Z5541 u87 87),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1879,Z7018,Z1879,Z1879⟩,Z2662,Z3652⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4330 u96 96),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u26 Z1311 26),(R (R Z5769 u96 96) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2055,Z7448,Z2055,Z2055⟩,Z2841⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4574 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1461 u90 90) u96 96),Z6494,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨Z2242,Z7714,Z2242,Z2242⟩,Z3052⟩,⟨⟨Z986,Z5384,Z986,Z986⟩,⟨Z1731,Z6886,Z1731,Z1731⟩,(R u49 Z2524 49),Z3375⟩,⟨⟨Z1114,(R Z5560 u87 87),Z1114,Z1114⟩,⟨(R u109 Z1925 109),Z7098,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2679,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1151 24),(R Z5666 u96 96),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1975,Z7198,Z1975,Z1975⟩,(R u62 Z2749 62)⟩,⟨⟨(R u1 Z213 1),(R Z4408 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1368,Z5806,Z1368,Z1368⟩,⟨(R (R Z2097 u72 72) u112 112),Z7516,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,Z2893⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4664,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R Z1513 u77 77),(R (R Z6698 u64 64) u128 128),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u109 Z2314 109),Z7763,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1009,(R Z5454 u96 96),Z1009,Z1009⟩,⟨(R u107 Z1815 107),Z6944,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2575,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1206 24),(R Z5713 u96 96),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1994,Z7259,Z1994,Z1994⟩,(R Z2785 u126 126)⟩,⟨⟨(R u78 Z293 78),Z4512,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1397,Z5859,Z1397,Z1397⟩,⟨Z2196,(R (R Z7587 u64 64) u128 128),Z2196,Z2196⟩,(R u26 Z2962 26)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4728,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,Z6783,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7796 u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z1065,(R Z5523 u87 87),Z1065,Z1065⟩,⟨Z1863,Z6986,Z1863,Z1863⟩,Z2626,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3926,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1292,(R Z5755 u96 96),Z1292,Z1292⟩,⟨Z2041,Z7412,Z2041,Z2041⟩,Z2818⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4552,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u12 Z1421 12),Z6206,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 Z2225 43),Z7628,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3015 43)⟩,⟨⟨Z954,Z5367,Z954,Z954⟩,⟨(R u79 Z1617 79),Z6850,(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2510 113),Z7837,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z1102,(R (R Z5545 u87 87) u96 96),Z1102,Z1102⟩,⟨Z1883,Z7024,Z1883,Z1883⟩,Z2666,Z3672⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4356,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u26 Z1315 26),(R (R Z5774 u96 96) u112 112),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2059 8),Z7457,(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u24 Z2847 24)⟩,⟨⟨(R u107 Z554 107),(R Z4586 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,Z6554,Z1466,Z1466⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7726 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z992,(R Z5392 u112 112),Z992,Z992⟩,⟨Z1756,(R (R Z6900 u64 64) u128 128),Z1756,Z1756⟩,(R u49 Z2528 49),Z3394⟩,⟨⟨Z1128,(R (R Z5567 u87 87) u112 112),Z1128,Z1128⟩,⟨Z1943,(R (R Z7136 u64 64) u128 128),Z1943,Z1943⟩,(R u49 Z2692 49),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1155 24),(R Z5671 u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1981,(R (R Z7214 u64 64) u128 128),Z1981,Z1981⟩,Z2757⟩,⟨⟨(R u65 Z232 65),Z4472,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1377,Z5819,Z1377,Z1377⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7530 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4680,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R Z1518 u77 77),Z6718,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u109 Z2323 109),(R (R Z7768 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z1023,(R Z5467 u96 96),Z1023,Z1023⟩,⟨(R u107 Z1828 107),Z6955,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2588 49),Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5725,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2018,Z7274,Z2018,Z2018⟩,Z2796⟩,⟨⟨(R u79 Z341 79),(R Z4516 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1407,Z6034,Z1407,Z1407⟩,⟨Z2202,Z7599,Z2202,Z2202⟩,(R Z2993 u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5329 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1577,Z6810,Z1577,Z1577⟩,⟨(R Z2456 u64 64),(R (R Z7814 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z1089 u87 87),(R Z5529 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1869,Z6995,Z1869,Z1869⟩,Z2650,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4294 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1301 u90 90),(R Z5760 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2047 u111 111),Z7421,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2830⟩,⟨⟨(R u65 Z440 65),(R Z4560 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1426 26),Z6306,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2230 107),Z7688,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z960,(R Z5374 u96 96),Z960,Z960⟩,⟨(R u24 Z1630 24),(R (R Z6868 u64 64) u128 128),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2515 113),Z7843,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u24 Z1106 24),(R (R Z5550 u87 87) u96 96),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1887,Z7032,Z1887,Z1887⟩,Z2671,Z3684⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4376 u87 87),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1319 26),(R (R Z5779 u96 96) u112 112),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2063,(R (R Z7473 u64 64) u128 128),Z2063,Z2063⟩,(R u24 Z2859 24)⟩,⟨⟨(R u12 Z568 12),Z4608,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1471,Z6577,Z1471,Z1471⟩,⟨(R u43 Z2250 43),(R (R Z7732 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3080⟩,⟨⟨(R u24 Z996 24),(R Z5408 u112 112),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1773,Z6911,Z1773,Z1773⟩,(R u49 Z2532 49),Z3434⟩,⟨⟨Z1138,(R Z5576 u87 87),Z1138,Z1138⟩,⟨Z1959,(R (R Z7151 u64 64) u128 128),Z1959,Z1959⟩,(R u113 Z2712 113),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1143 u88 88),(R Z5653 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1966,(R (R Z7166 u64 64) u128 128),Z1966,Z1966⟩,(R u113 Z2720 113)⟩,⟨⟨Z194,(R (R Z4384 u87 87) u96 96),Z194,Z194⟩,⟨(R u26 Z1324 26),(R Z5787 u96 96),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u8 Z2068 8),Z7484,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2878⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4628,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1494,(R (R Z6626 u64 64) u128 128),Z1494,Z1494⟩,⟨(R u107 Z2276 107),(R (R Z7753 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3094⟩,⟨⟨(R u24 Z1002 24),(R Z5425 u87 87),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1780,Z6933,Z1780,Z1780⟩,(R u113 Z2553 113),Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1160,(R Z5699 u112 112),Z1160,Z1160⟩,⟨Z1986,(R (R Z7226 u64 64) u128 128),Z1986,Z1986⟩,Z2773⟩,⟨⟨(R u8 Z251 8),Z4480,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1389,Z5839,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7556 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2942⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4698 u112 112),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u62 Z1528 62),Z6735,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2331 45),Z7782,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1031,Z5473,Z1031,Z1031⟩,⟨Z1849,Z6963,Z1849,Z1849⟩,(R u113 Z2604 113),Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5735,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2025,Z7288,Z2025,Z2025⟩,Z2807⟩,⟨⟨(R u8 Z357 8),(R Z4534 u112 112),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1412,(R (R Z6097 u64 64) u128 128),Z1412,Z1412⟩,⟨(R u43 Z2212 43),Z7614,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨Z922,(R (R Z5335 u87 87) u112 112),Z922,Z922⟩,⟨Z1587,Z6834,Z1587,Z1587⟩,⟨(R u49 Z2491 49),(R (R Z7826 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1095,(R (R Z5537 u87 87) u112 112),Z1095,Z1095⟩,⟨Z1876,(R (R Z7008 u64 64) u128 128),Z1876,Z1876⟩,Z2659,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4324,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1308 26),(R Z5765 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2052,Z7442,Z2052,Z2052⟩,(R Z2838 u87 87)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z4570 u96 96) u112 112),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u12 Z1433 12),Z6394,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2239 107),(R (R Z7704 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z983 u87 87),(R Z5379 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6880 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3339⟩,⟨⟨(R u24 Z1111 24),(R Z5556 u87 87),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1899 45),Z7076,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2676,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1147 u88 88),(R Z5663 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1970,Z7192,Z1970,Z1970⟩,Z2734⟩,⟨⟨(R u1 Z201 1),(R Z4400 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1330 26),(R Z5797 u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2081,Z7497,Z2081,Z2081⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u45 Z638 45),Z4648,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1503,(R (R Z6670 u64 64) u128 128),Z1503,Z1503⟩,⟨(R u45 Z2301 45),(R (R Z7758 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u24 Z1006 24),(R Z5430 u87 87),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u43 Z1789 43),Z6940,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2557 113),Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R Z5710 u96 96),Z1167,Z1167⟩,⟨Z1991,Z7253,Z1991,Z1991⟩,(R Z2782 u126 126)⟩,⟨⟨(R u78 Z282 78),(R Z4494 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1393,(R Z5854 u112 112),Z1393,Z1393⟩,⟨Z2177,Z7564,Z2177,Z2177⟩,(R u62 Z2957 62)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4712,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z6751,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7790 u64 64) u128 128),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z1040 u88 88),Z5507,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1856,Z6969,Z1856,Z1856⟩,(R u113 Z2614 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1223 24),(R Z5746 u112 112),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2032,Z7401,Z2032,Z2032⟩,Z2812⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4549,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u26 Z1417 26),Z6174,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2222 43),(R (R Z7622 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R Z933 u90 90),(R Z5363 u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u79 Z1610 79),(R (R Z6847 u64 64) u128 128),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u113 Z2507 113),Z7833,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3250⟩,⟨⟨(R u24 Z1099 24),(R (R Z5542 u87 87) u96 96),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1880,(R (R Z7021 u64 64) u128 128),Z1880,Z1880⟩,Z2663,Z3653⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4331 u96 96),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u26 Z1312 26),(R Z5770 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u8 Z2056 8),Z7451,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2843⟩,⟨⟨Z512,(R Z4576 u96 96),Z512,Z512⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),Z6506,(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u43 Z2243 43),Z7718,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3061⟩,⟨⟨(R Z988 u87 87),(R Z5385 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1742,Z6891,Z1742,Z1742⟩,(R u49 Z2525 49),Z3378⟩,⟨⟨Z1115,(R (R Z5561 u87 87) u112 112),Z1115,Z1115⟩,⟨(R u109 Z1930 109),(R (R Z7106 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2680,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1152 24),(R (R Z5667 u96 96) u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1976,Z7200,Z1976,Z1976⟩,Z2750⟩,⟨⟨(R u65 Z221 65),(R Z4412 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,(R Z5807 u112 112),Z1369,Z1369⟩,⟨(R (R Z2099 u72 72) u112 112),Z7518,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4672,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R Z1515 u77 77),(R (R Z6710 u64 64) u128 128),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u109 Z2315 109),Z7764,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3105⟩,⟨⟨Z1017,(R Z5464 u96 96),Z1017,Z1017⟩,⟨(R u107 Z1818 107),(R (R Z6945 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2576 49),Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5714 u96 96),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1995,Z7263,Z1995,Z1995⟩,(R Z2786 u126 126)⟩,⟨⟨(R Z296 u72 72),(R Z4513 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1398,(R Z5867 u112 112),Z1398,Z1398⟩,⟨Z2197,Z7591,Z2197,Z2197⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5313 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1573,(R (R Z6792 u64 64) u128 128),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7807 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨Z1076,(R Z5526 u87 87),Z1076,Z1076⟩,⟨Z1864,Z6987,Z1864,Z1864⟩,Z2628,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4272,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1293,(R (R Z5756 u96 96) u112 112),Z1293,Z1293⟩,⟨(R Z2043 u111 111),Z7414,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2819⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4554 u96 96),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u12 Z1423 12),Z6218,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2226 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z957,Z5370,Z957,Z957⟩,⟨(R (R Z1620 u87 87) u96 96),Z6851,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2511 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z1103,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1103,Z1103⟩,⟨Z1884,(R (R Z7026 u64 64) u128 128),Z1884,Z1884⟩,Z2667,Z3674⟩⟩,⟨⟨⟨Z177,Z4366,Z177,Z177⟩,⟨(R u26 Z1316 26),(R Z5775 u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2060,Z7459,Z2060,Z2060⟩,(R u24 Z2850 24)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z4588 u96 96),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1467,Z6561,Z1467,Z1467⟩,⟨(R u43 Z2247 43),Z7728,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z993,Z5393,Z993,Z993⟩,⟨Z1768,Z6902,Z1768,Z1768⟩,(R u49 Z2529 49),Z3399⟩,⟨⟨Z1129,(R (R Z5572 u87 87) u112 112),Z1129,Z1129⟩,⟨Z1950,Z7139,Z1950,Z1950⟩,(R u49 Z2694 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1156 24),(R Z5675 u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1982,Z7220,Z1982,Z1982⟩,Z2763⟩,⟨⟨(R u65 Z233 65),(R Z4474 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,(R Z5828 u112 112),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7533,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z714 78),Z4684,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1519,Z6720,Z1519,Z1519⟩,⟨(R u109 Z2325 109),(R (R Z7775 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z1024,(R (R Z5468 u96 96) u112 112),Z1024,Z1024⟩,⟨(R u107 Z1830 107),(R (R Z6958 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2590 49),Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1212 24),(R Z5727 u112 112),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2020,Z7278,Z2020,Z2020⟩,Z2797⟩,⟨⟨(R u79 Z344 79),Z4520,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1408,Z6042,Z1408,Z1408⟩,⟨Z2203,Z7601,Z2203,Z2203⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5330 u87 87) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1579,Z6814,Z1579,Z1579⟩,⟨(R Z2457 u16 16),(R (R Z7817 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨(R Z1090 u87 87),(R (R Z5532 u87 87) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1870,Z6997,Z1870,Z1870⟩,Z2651,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4312,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1302 u90 90),(R Z5761 u96 96),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2048 u111 111),(R (R Z7422 u64 64) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2834⟩,⟨⟨(R u65 Z446 65),(R Z4564 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z6314,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u107 Z2232 107),Z7693,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z970,(R Z5375 u96 96),Z970,Z970⟩,⟨(R u24 Z1636 24),(R (R Z6873 u64 64) u128 128),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2516 113),Z7844,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3321⟩,⟨⟨(R u24 Z1107 24),(R Z5552 u87 87),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1888,(R (R Z7033 u64 64) u128 128),Z1888,Z1888⟩,Z2672,Z3707⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4378 u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1320 26),(R (R Z5780 u96 96) u112 112),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u8 Z2064 8),Z7475,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u12 Z573 12),Z4612,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1477,Z6586,Z1477,Z1477⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7735,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3082⟩,⟨⟨Z998,(R Z5411 u112 112),Z998,Z998⟩,⟨Z1774,Z6912,Z1774,Z1774⟩,(R u113 Z2549 113),Z3437⟩,⟨⟨Z1139,(R (R Z5577 u87 87) u112 112),Z1139,Z1139⟩,⟨Z1960,Z7158,Z1960,Z1960⟩,(R u113 Z2713 113),Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27619 ok27619)
