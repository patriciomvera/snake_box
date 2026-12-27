import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s29015 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 123705863954577) (lf 127558315409512) (lf 123705863954577) (lf 123705863954577)) (node (lf 44535120437257) (lf 6789140490831622602772) (lf 44535120437257) (lf 44535120437257)) (lf 16577798375)) (node (node (lf 900803498022609030) (lf 112160789856286) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7315234859) (lf 950367285863284792) (lf 7315234859) (lf 7315234859)) (node (lf 131405532717255) (lf 1071957877122252856) (lf 131405532717255) (lf 131405532717255)) (lf 8389566549)) (node (node (lf 44533509398541) (lf 113262180548666) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973625493) (lf 9002749773083725561864) (lf 101716973625493) (lf 101716973625493)) (node (lf 680007) (lf 7231916403891613597738) (lf 680007) (lf 680007)) (lf 17114816703)) (node (node (lf 3691175955) (lf 950350790235832332) (lf 3691175955) (lf 3691175955)) (node (lf 138001528610995) (lf 6789140486433576091660) (lf 138001528610995) (lf 138001528610995)) (lf 6510321741) (lf 3309873))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1071979317867429924) (lf 1368103) (lf 1368103)) (node (lf 119311039013001) (lf 765702107344224292) (lf 119311039013001) (lf 119311039013001)) (lf 7449976939)) (node (node (lf 7453250302387237781643) (lf 138550545711156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 792728653582860428) (lf 116011630952516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 1099005863165591656) (lf 53331750395977) (lf 53331750395977)) (lf 9298262528114529304756)) (node (node (lf 114908697043081) (lf 116561923440716) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015777091763) (lf 792708308456046600) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023623) (lf 855780693471903792) (lf 2023623) (lf 2023623)) (lf 3285391)) (node (node (lf 10330573028832560988180) (lf 1004392886386851854) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1024045) (lf 8560081960708442816524) (lf 1024045) (lf 1024045)) (lf 778319) (lf 3375433))) (node (node (node (lf 1006706695) (lf 113259361976336) (lf 1006706695) (lf 1006706695)) (node (lf 7046897703) (lf 950360687853895722) (lf 7046897703) (lf 7046897703)) (node (lf 15772278987) (lf 936839992696242214) (lf 15772278987) (lf 15772278987)) (lf 69826438324303)) (node (node (lf 918828891648401546) (lf 113263388508236) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133602945179827) (lf 7231754255613330292744) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912724066449) (lf 7674638258362913259556) (lf 114912724066449) (lf 114912724066449)) (lf 1693418338862825528)) (node (node (lf 10134659219) (lf 8265096218100487585864) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 936823496532164616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 8560172060188781084734) (lf 14564368585) (lf 14564368585)) (lf 3293461)) (node (node (lf 7969822190145161576596) (lf 950350790772703252) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 46734412161093) (lf 1044912086612508684) (lf 46734412161093) (lf 46734412161093)) (lf 8302034753247350751392) (lf 3473749))) (node (node (node (lf 4899020805) (lf 109961363914776) (lf 4899020805) (lf 4899020805)) (node (lf 1342130966025822218) (lf 1004407182319927344) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 112713566560397) (lf 855780696961564720) (lf 112713566560397) (lf 112713566560397)) (lf 1908945)) (node (node (lf 113810124955783) (lf 9298077846437966217268) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852171315) (lf 801728703729385480) (lf 7852171315) (lf 7852171315)) (node (lf 51132995510293) (lf 8560226089090658467876) (lf 51132995510293) (lf 51132995510293)) (lf 16846315707)) (node (node (lf 99516071190675) (lf 1004403881100640264) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717040857240) (lf 666609717912698892) (lf 101717040857240) (lf 101717040857240)) (lf 1810643) (lf 3522847)) (node (node (lf 1302559) (lf 116009618112550) (lf 1302559) (lf 1302559)) (node (lf 1026932878649892996) (lf 7674674275065304383502) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7315693637) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 123156108132496) (lf 134154579869812) (lf 123156108132496) (lf 123156108132496)) (node (lf 99135164195684672269221896) (lf 6567833605142233874452) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040911047)) (node (node (lf 2885787659) (lf 138549069316126) (lf 2885787659) (lf 2885787659)) (node (lf 3288702989) (lf 1044957721445335096) (lf 3288702989) (lf 3288702989)) (node (lf 8781650092566125297862) (lf 104464342941758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 112434676543674628493180980)) (node (node (lf 10035389090457605750792) (lf 139650460008506) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 828761849185206420) (lf 7674593206973476683784) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038938879508502) (lf 9002803834970951778346) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9408965512754617893054)) (node (node (lf 10671562903) (lf 950360685840629772) (lf 10671562903) (lf 10671562903)) (node (lf 138001260109995) (lf 9002749775282748817420) (lf 138001260109995) (lf 138001260109995)) (lf 8389369941) (lf 3326259))) (node (node (node (lf 9463472261) (lf 83572547584016) (lf 9463472261) (lf 9463472261)) (node (lf 15436529831) (lf 950360687585460262) (lf 15436529831) (lf 15436529831)) (node (lf 7969930299079227113608) (lf 855774099891798052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943819)) (node (node (lf 5167751181) (lf 139650191573046) (lf 5167751181) (lf 5167751181)) (node (lf 1450033) (lf 1098994321514725456) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 7010510435711887654948) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1040503)) (node (node (lf 97317584773257) (lf 116562057658446) (lf 97317584773257) (lf 97317584773257)) (node (lf 105015777091751) (lf 7674674271766769500168) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1044931877821808688) (lf 1777753) (lf 1777753)) (lf 3416479)) (node (node (lf 101715631349911) (lf 950360685974847502) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705591) (lf 7231952416195958210572) (lf 69823216705591) (lf 69823216705591)) (lf 1827023) (lf 3375437))) (node (node (node (lf 9597689991) (lf 7527172381168909221904) (lf 9597689991) (lf 9597689991)) (node (lf 7046832165) (lf 950373881993625642) (lf 7046832165) (lf 7046832165)) (node (lf 59928551710789) (lf 1098969579281874982) (lf 59928551710789) (lf 59928551710789)) (lf 17114718443)) (node (node (lf 17043571204107) (lf 139652204838996) (lf 17043571204107) (lf 17043571204107)) (node (lf 133603213631667) (lf 9002641686692668473352) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101206729) (lf 6789203550022498926628) (lf 15101206729) (lf 15101206729)) (lf 1693417238545760312)) (node (node (lf 7748434236364146507923) (lf 116010288668720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 8781695088973470040072) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564270233) (lf 1044942872938086468) (lf 14564270233) (lf 14564270233)) (lf 3473689)) (node (node (lf 253979) (lf 1004399483859370004) (lf 253979) (lf 253979)) (node (lf 11953940561512800755716) (lf 9002677718788222386190) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1594336947366314084) (lf 3490135))) (node (node (node (lf 4899151881) (lf 138548666662936) (lf 4899151881) (lf 4899151881)) (node (lf 102266125508746) (lf 122607358541872) (lf 102266125508746) (lf 102266125508746)) (node (lf 990906280989769924) (lf 96767761547312) (lf 990906280989769924) (lf 990906280989769924)) (lf 130857454665904)) (node (node (lf 927828394321764490) (lf 9297996782744185028662) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852204085) (lf 87970057912328) (lf 7852204085) (lf 7852204085)) (node (lf 102762089264516544363790356) (lf 8781695104366632828964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389615725)) (node (node (lf 117108257235077) (lf 950373879711924232) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 765699906978791436) (lf 1531963) (lf 1531963)) (lf 1827019) (lf 3309861)) (node (node (lf 88521357615247) (lf 122607358967856) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 1044913186124136462) (lf 5302198343) (lf 5302198343)) (lf 6778560549) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608644) (lf 950356289404665892) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 128106595147973) (lf 6789203541226405904404) (lf 128106595147973) (lf 128106595147973)) (lf 9076870068535266164902)) (node (node (lf 10403029131) (lf 1409068) (lf 10403029131) (lf 10403029131)) (node (lf 7315234853) (lf 1098994319904112696) (lf 7315234853) (lf 7315234853)) (node (lf 8781650092016033906830) (lf 1044942876427747396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104664461525)) (node (node (lf 97316511015053) (lf 9298113878533520130106) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098979476296204436) (lf 6494019600652427411464) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023641) (lf 882798992701292586) (lf 2023641) (lf 2023641)) (lf 2072801)) (node (node (lf 12282159251) (lf 1044951121422778380) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 6789167508031340363788) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1024093) (lf 3277117))) (node (node (node (lf 10000375941) (lf 112159850332176) (lf 10000375941) (lf 10000375941)) (node (lf 3288653861) (lf 1044951123167608870) (lf 3288653861) (lf 3288653861)) (node (lf 8560262142083443753096) (lf 90170691780644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1126030764498567338)) (node (node (lf 112711552835723) (lf 139650460008506) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879678096) (lf 1099005866588143720) (lf 11879678096) (lf 11879678096)) (node (lf 123709085573321) (lf 8781397866791225835556) (lf 123709085573321) (lf 123709085573321)) (lf 16577880247)) (node (node (lf 6493974569610265067656) (lf 123159530176596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105015642841255) (lf 9002839845076273135624) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 8560172056890246201400) (lf 5973385241) (lf 5973385241)) (lf 3326223)) (node (node (lf 119307817394325) (lf 936826793389326350) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200551866551) (lf 9002839847275296391180) (lf 140200551866551) (lf 140200551866551)) (lf 12986944728738600517712) (lf 3359055))) (node (node (node (lf 10134610055) (lf 98966247473176) (lf 10134610055) (lf 10134610055)) (node (lf 3825606665) (lf 122606955888682) (lf 3825606665) (lf 3825606665)) (node (lf 59928820162573) (lf 855777398426681386) (lf 59928820162573) (lf 59928820162573)) (lf 17114718415)) (node (node (lf 43432789811215) (lf 109963242962996) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089971177462849682) (lf 8559928836122088685576) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8265082710607389065360) (lf 8560118002699601379364) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523833403)) (node (node (lf 46732801122323) (lf 116009215262728) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825655833) (lf 6493893502061884063756) (lf 3825655833) (lf 3825655833)) (lf 761883) (lf 3391773)) (node (node (lf 10671579275) (lf 1004407180440879124) (lf 10671579275) (lf 10671579275)) (node (lf 125907840344261) (lf 828750301896310798) (lf 125907840344261) (lf 125907840344261)) (lf 1925351) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 102265185058846) (lf 84122371432581) (lf 84122371432581)) (node (lf 128655344099466) (lf 1004403883919212594) (lf 128655344099466) (lf 128655344099466)) (node (lf 990904631520952460) (lf 855781796473192498) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577896691)) (node (node (lf 9346855575561) (lf 116560447045686) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852171285) (lf 6493992579054663139336) (lf 7852171285) (lf 7852171285)) (node (lf 9003002018649834406084) (lf 7674674288259443916838) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980549853)) (node (node (lf 954846693886673028) (lf 116007604420616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959840811) (lf 936836692819181580) (lf 3959840811) (lf 3959840811)) (lf 2056403) (lf 3326247)) (node (node (lf 105014032031887) (lf 122607895838776) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490512007) (lf 792721505279934484) (lf 13490512007) (lf 13490512007)) (lf 16443547845) (lf 3342701)))) (node (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 125356406571173) (lf 1004407181514620964) (lf 125356406571173) (lf 125356406571173)) (node (lf 128107132035269) (lf 9002839851673342902292) (lf 128107132035269) (lf 128107132035269)) (lf 15638257865)) (node (node (lf 11476787339) (lf 7822320301741961707564) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 1071979319612260414) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523155985) (lf 1071971071261786192) (lf 44535523155985) (lf 44535523155985)) (lf 1135041812513980628)) (node (node (lf 97317584773263) (lf 123158724870216) (lf 97317584773263) (lf 97317584773263)) (node (lf 65424767508531) (lf 765686710691774472) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728663) (lf 6789203556619568693296) (lf 1728663) (lf 1728663)) (lf 3219847)) (node (node (lf 1253401) (lf 1071972719187050508) (lf 1253401) (lf 1253401)) (node (lf 483373) (lf 6567833600744187363340) (lf 483373) (lf 483373)) (lf 14832804045) (lf 3178821))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (node (lf 3825606695) (lf 1098994318696153126) (lf 3825606695) (lf 3825606695)) (node (lf 5167996939) (lf 792724804620124198) (lf 5167996939) (lf 5167996939)) (lf 13429720636300764741676)) (node (node (lf 112711552835717) (lf 1736788) (lf 112711552835717) (lf 112711552835717)) (node (lf 11289920813158069854226) (lf 720652915320127496) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 123709085573265) (lf 765702103854563364) (lf 123709085573265) (lf 123709085573265)) (lf 1144050111280365750)) (node (node (lf 7674638256168252850312) (lf 139653010145376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7010591510958326464662) (lf 7674728314962298044424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729161) (lf 1044936275868319800) (lf 729161) (lf 729161)) (lf 3457297)) (node (node (lf 119309428072601) (lf 122605076840462) (lf 119309428072601) (lf 119309428072601)) (node (lf 139650796044446) (lf 882782500026875916) (lf 139650796044446) (lf 139650796044446)) (lf 15101305049) (lf 3244369))) (node (node (node (lf 13356032135) (lf 102264782405656) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786848186376) (lf 1004400585250062384) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 100344827885064449117683724) (lf 93469226663978) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040927409)) (node (node (lf 87420906365063) (lf 123157382692916) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825639475) (lf 738678308946083848) (lf 3825639475) (lf 3825639475)) (node (lf 1990867) (lf 855774096402137124) (lf 1990867) (lf 1990867)) (lf 16980598971)) (node (node (lf 46732801155093) (lf 950356287525617672) (lf 46732801155093) (lf 46732801155093)) (node (lf 466969) (lf 720657313635139596) (lf 466969) (lf 466969)) (lf 614427) (lf 3408159)) (node (node (lf 221205) (lf 1071972719723921428) (lf 221205) (lf 221205)) (node (lf 125908377247941) (lf 6493992582353198022670) (lf 125908377247941) (lf 125908377247941)) (lf 1876069) (lf 3473761))) (node (node (node (lf 684626317392527492) (lf 139648580960286) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416811) (lf 1044957721042681906) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465414) (lf 882806692772347960) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577880243)) (node (node (lf 44531361898505) (lf 9298059833138968330294) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 7674584199774221926408) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 8560226090190170095654) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902398014)) (node (node (lf 954862087250813060) (lf 116009215295500) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8254873643) (lf 1098966279404814348) (lf 8254873643) (lf 8254873643)) (lf 2056347) (lf 3260715)) (node (node (lf 8191210140627843072142) (lf 114359947386960) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035941177416278150) (lf 1044923084413141012) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7449944167) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3309941) (lf 90119) (lf 90119)) (node (lf 123705863905425) (lf 14161281132) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259970569) (lf 7674584206371291693076) (lf 57729259970569) (lf 57729259970569)) (lf 15638257863)) (node (node (lf 900803498022609028) (lf 113260301500446) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926403964941) (lf 936849883133509688) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 1098979474886524984) (lf 113813078204559) (lf 113813078204559)) (lf 8389566517)) (node (node (lf 44533509398537) (lf 116560715481146) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025317) (lf 6494001586253917896712) (lf 134702591025317) (lf 134702591025317)) (node (lf 974919) (lf 7674638261661448142890) (lf 974919) (lf 974919)) (lf 17114783983)) (node (node (lf 3691241495) (lf 950352989259120652) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 7674584201973245181964) (lf 105015911211163) (lf 105015911211163)) (lf 8389402717) (lf 3162419))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 1324114369164140550) (lf 950352991003951142) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 128107132035209) (lf 792723705108496420) (lf 128107132035209) (lf 128107132035209)) (lf 7315742763)) (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (node (lf 96768634470540) (lf 1098994320709419076) (lf 96768634470540) (lf 96768634470540)) (node (lf 44535388905489) (lf 134151156957292) (lf 44535388905489) (lf 44535388905489)) (lf 1135041811574325428)) (node (node (lf 97317584773261) (lf 123158993305676) (lf 97317584773261) (lf 97317584773261)) (node (lf 101717107957927) (lf 6789203534629336137736) (lf 101717107957927) (lf 101717107957927)) (node (lf 1630359) (lf 7674728336952530599984) (lf 1630359) (lf 1630359)) (lf 3293443)) (node (node (lf 10330573028832560988168) (lf 950352989393338382) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1423205655862738988) (lf 792710507479302156) (lf 1423205655862738988) (lf 1423205655862738988)) (lf 1040479) (lf 3408201))) (node (node (node (lf 1543626759) (lf 123154966773776) (lf 1543626759) (lf 1543626759)) (node (lf 7046750217) (lf 950363986388828202) (lf 7046750217) (lf 7046750217)) (node (lf 13893197963) (lf 1044926383753330726) (lf 13893197963) (lf 13893197963)) (lf 69826438291535)) (node (node (lf 918828891447050372) (lf 116561923440716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816485367955) (lf 7674476113383164837896) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101206733) (lf 8560081973902582349860) (lf 15101206733) (lf 15101206733)) (lf 1693418338862694456)) (node (node (lf 10403094675) (lf 9372081006510169096264) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8781587002582412951560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 8560226103384309628990) (lf 14564368537) (lf 14564368537)) (lf 3375385)) (node (node (lf 7969822186296669536392) (lf 1004393986301149204) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 55531042054213) (lf 8781695091172493295628) (lf 55531042054213) (lf 55531042054213)) (lf 942181) (lf 3539285))) (node (node (node (lf 1677860873) (lf 112160387203096) (lf 1677860873) (lf 1677860873)) (node (lf 10994736881380184383498) (lf 950367285326413872) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 114912724033677) (lf 882802294725836848) (lf 114912724033677) (lf 114912724033677)) (lf 1908913)) (node (node (lf 711647915559436422) (lf 9298113875234985246772) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987412501) (lf 828750301493657608) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 936838889694953508) (lf 64327672045589) (lf 64327672045589)) (lf 16846250171)) (node (node (lf 117108257235091) (lf 1004407179635572744) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717040857240) (lf 9002677717688710758412) (lf 101717040857240) (lf 101717040857240)) (lf 1810635) (lf 3178789)) (node (node (lf 10551960965571011592206) (lf 122606687879206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026937276696404100) (lf 8560226076996030562318) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7315693605) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 1008894837821472912) (lf 1004393987374891044) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527523827993837576) (lf 6789194534027151147028) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040911015)) (node (node (lf 2885804043) (lf 139648580960286) (lf 2885804043) (lf 2885804043)) (node (lf 7315267629) (lf 116010825646136) (lf 7315267629) (lf 7315267629)) (node (lf 8191291231262545068174) (lf 1071961175657136190) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664576213)) (node (node (lf 10035389090457605734408) (lf 7527172404258653405242) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1098979476296319140) (lf 8560036922513145774088) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777875) (lf 828755797172748330) (lf 1777875) (lf 1777875)) (lf 2089213)) (node (node (lf 10268893319) (lf 1004403881369075724) (lf 10268893319) (lf 10268893319)) (node (lf 855786745484361882) (lf 7674593209172499939340) (lf 855786745484361882) (lf 855786745484361882)) (lf 761941) (lf 3359031))) (node (node (node (lf 10000343173) (lf 7822104113566684741648) (lf 10000343173) (lf 10000343173)) (node (lf 15436406918) (lf 1004403883113906214) (lf 15436406918) (lf 15436406918)) (node (lf 8560226109437932765320) (lf 882795697656070180) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943787)) (node (node (lf 81000834017446539126980612) (lf 1523770) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 127557509677160) (lf 3288702993) (lf 3288702993)) (node (lf 114912858317001) (lf 7674593222366639472676) (lf 114912858317001) (lf 114912858317001)) (lf 974903)) (node (node (lf 114909770817673) (lf 123159127523406) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802505339063) (lf 8560117987306438590472) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 1098975073887158320) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 101715094462601) (lf 1004403881503293454) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705567) (lf 7674674273965792755724) (lf 69823216705567) (lf 69823216705567)) (lf 2089183) (lf 3391821))) (node (node (node (lf 10134560903) (lf 7822320286348798918672) (lf 10134560903) (lf 10134560903)) (node (lf 3825508361) (lf 1004417077522071594) (lf 3825508361) (lf 3825508361)) (node (lf 42336231399437) (lf 792727003643379754) (lf 42336231399437) (lf 42336231399437)) (lf 16040943823)) (node (node (lf 43431850270731) (lf 139654889193596) (lf 43431850270731) (lf 43431850270731)) (node (lf 133603213598867) (lf 720654014831771656) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085524113) (lf 7674647265562168016932) (lf 123709085524113) (lf 123709085524113)) (lf 2056315)) (node (node (lf 1220629) (lf 950336496316022792) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 9003056017858387312648) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627771322520) (lf 1044949470007853136) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3490073)) (node (node (lf 483355) (lf 950357387842568212) (lf 483355) (lf 483355)) (node (lf 11953940565910847266820) (lf 738678309348737038) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1892581) (lf 3359067))) (node (node (node (lf 84122371432583) (lf 139648178307096) (lf 84122371432583) (lf 84122371432583)) (node (lf 128655344107691) (lf 1071979318672736304) (lf 128655344107691) (lf 128655344107691)) (node (lf 8117504253868195217548) (lf 1071953479075741744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1990771)) (node (node (lf 927828394321764486) (lf 109963377180726) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64325255864357) (lf 1098966279136378888) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 1098968476817391652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566573)) (node (node (lf 117110136316053) (lf 936823495659749384) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341811) (lf 792721504743063564) (lf 4228341811) (lf 4228341811)) (lf 2056415) (lf 3326245)) (node (node (lf 105014166282395) (lf 116010423418930) (lf 105014166282395) (lf 105014166282395)) (node (lf 5302181895) (lf 738678309751390228) (lf 5302181895) (lf 5302181895)) (lf 16443580645) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 1004399484933111844) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 7674647256766074994708) (lf 110514274869385) (lf 110514274869385)) (lf 1908841)) (node (node (lf 11476770955) (lf 112161729380396) (lf 11476770955) (lf 11476770955)) (node (lf 7315234829) (lf 1004410481794383934) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 107762877825092) (lf 1712209) (lf 1712209)) (lf 139104664461493)) (node (node (lf 88520417992841) (lf 112163608428616) (lf 88520417992841) (lf 88520417992841)) (node (lf 1499191) (lf 6789167505832317108232) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 936842188229836842) (lf 1777815) (lf 1777815)) (lf 17047716064)) (node (node (lf 10671546503) (lf 1044957718492545036) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 7674611223571009454092) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15101305045) (lf 3326269))) (node (node (node (lf 11074117765) (lf 113259361976336) (lf 11074117765) (lf 11074117765)) (node (lf 3825524773) (lf 1044957720237375526) (lf 3825524773) (lf 3825524773)) (node (lf 1663051) (lf 1071946882005975076) (lf 1663051) (lf 1663051)) (lf 68726792478797)) (node (node (lf 95117487743109) (lf 1638472) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 130856044576876) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 6494019616045590200356) (lf 14027448521) (lf 14027448521)) (lf 17114783975)) (node (node (lf 7674566190327676371080) (lf 138552693194836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802505322675) (lf 7231979435594699227144) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288969) (lf 8560226100085774745656) (lf 6510288969) (lf 6510288969)) (lf 3375377)) (node (node (lf 101715094446217) (lf 950373880114577422) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551866527) (lf 8560145011103226118156) (lf 140200551866527) (lf 140200551866527)) (lf 12986944728738600517712) (lf 3408207))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (node (lf 7046897713) (lf 1071972721200316458) (lf 7046897713) (lf 7046897713)) (node (lf 59928551661581) (lf 882798996190953514) (lf 59928551661581) (lf 59928551661581)) (lf 1144045712696983758)) (node (node (lf 9961593089371192508422) (lf 112162266251316) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1089973376486105234) (lf 720657313366704136) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1728595) (lf 828752498637864996) (lf 1728595) (lf 1728595)) (lf 17114833147)) (node (node (lf 1677893637) (lf 1004392885984198664) (lf 1677893637) (lf 1677893637)) (node (lf 3825639449) (lf 6789041407241773760524) (lf 3825639449) (lf 3825639449)) (lf 680011) (lf 3440925)) (node (node (lf 12550660251) (lf 950367283447365652) (lf 12550660251) (lf 12550660251)) (node (lf 112713432342661) (lf 855771899660582926) (lf 112713432342661) (lf 112713432342661)) (lf 1990887) (lf 3375457))) (node (node (node (lf 110510650499205) (lf 1294366) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 950367285460631602) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 936846589766008882) (lf 990906280989720716) (lf 990906280989720716)) (lf 16846332147)) (node (node (lf 26939175854093) (lf 123157516910646) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 6789140484234552836104) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 8560118003799113007142) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139105000128732)) (node (node (lf 954862087250813074) (lf 122604674187272) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3959840795) (lf 1044923083876270092) (lf 3959840795) (lf 3959840795)) (lf 1728667) (lf 3457321)) (node (node (lf 8191075032088930599054) (lf 116011228725310) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503843527) (lf 801728704534691860) (lf 15503843527) (lf 15503843527)) (lf 16443547813) (lf 3162479)))) (node (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 125355869642884) (lf 1044957720103157796) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455598217) (lf 936830093601931284) (lf 114912455598217) (lf 114912455598217)) (lf 15638241481)) (node (node (lf 13624270987) (lf 102266661453876) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 1099000917376532542) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 1098992669026058320) (lf 53331750412361) (lf 53331750412361)) (lf 1135041812513980596)) (node (node (lf 114910844559503) (lf 138551887888456) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638441930775) (lf 6789194527430081380360) (lf 34638441930775) (lf 34638441930775)) (node (lf 1827015) (lf 7674674293757002055728) (lf 1827015) (lf 1827015)) (lf 3227907)) (node (node (lf 31337759285257) (lf 1098994316951322636) (lf 31337759285257) (lf 31337759285257)) (node (lf 1024059) (lf 6789194529629104635916) (lf 1024059) (lf 1024059)) (lf 16980353237) (lf 3227973))) (node (node (node (lf 13221798021) (lf 102264245534736) (lf 13221798021) (lf 13221798021)) (node (lf 3288653833) (lf 1099000915765919782) (lf 3288653833) (lf 3288653833)) (node (lf 13893214411) (lf 801732003874881574) (lf 13893214411) (lf 13893214411)) (lf 110016824868412175078228012)) (node (node (lf 774698310208405636) (lf 1835104) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11289920815357093109778) (lf 6051162634893771505672) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 14027448465) (lf 6789194542823244169252) (lf 14027448465) (lf 14027448465)) (lf 7852597305)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651925158) (lf 8560172030501967134728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 9003056044246666379320) (lf 5973286937) (lf 5973286937)) (lf 3522833)) (node (node (lf 119309428007049) (lf 1098994317085540366) (lf 119309428007049) (lf 119309428007049)) (node (lf 139650796011678) (lf 8560226075896518934540) (lf 139650796011678) (lf 139650796011678)) (lf 15101304993) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 7379535382582227583000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 950360688256548912) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 1098971778305130538) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1958097)) (node (node (lf 113809185431687) (lf 138550545711156) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864371) (lf 747685508200841224) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 7674728330355460833316) (lf 1728659) (lf 1728659)) (lf 17114816755)) (node (node (lf 5704425477) (lf 1004399483054063624) (lf 5704425477) (lf 5704425477)) (node (lf 101717107974297) (lf 6493920523659648335884) (lf 101717107974297) (lf 101717107974297)) (lf 1007643) (lf 3440927)) (node (node (lf 172045) (lf 1098994317488193556) (lf 172045) (lf 172045)) (node (lf 117111747289221) (lf 8560027918612425900046) (lf 117111747289221) (lf 117111747289221)) (lf 7315726437) (lf 3490145))) (node (node (node (lf 7379382255801213173892) (lf 98966650126366) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 116010422992946) (lf 3020251173) (lf 3020251173)) (node (lf 100948774286038799349235726) (lf 936849888300892216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846315699)) (node (node (lf 44533509398543) (lf 9298077847537477845046) (lf 44533509398543) (lf 44533509398543)) (node (lf 99517816152213) (lf 8560027915313891016712) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 936839989206581286) (lf 729159) (lf 729159)) (lf 14093884496544365527102)) (node (node (lf 1237015) (lf 122606285062156) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 6125057699778824273932) (lf 34638576115755) (lf 34638576115755)) (lf 9224371956932425629850) (lf 3326251)) (node (node (lf 8191210140077751713934) (lf 116012436684880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 87970863218708) (lf 1646665) (lf 1646665)) (lf 7047274535) (lf 3178869))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 88521290481808) (lf 14966587500) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729796874249) (lf 9002749779680795328532) (lf 57729796874249) (lf 57729796874249)) (lf 15638257831)) (node (node (lf 1138699) (lf 116558836432926) (lf 1138699) (lf 1138699)) (node (lf 3288703013) (lf 950373882933149752) (lf 3288703013) (lf 3288703013)) (node (lf 131405532717199) (lf 936853186835775550) (lf 131405532717199) (lf 131405532717199)) (lf 7852433461)) (node (node (lf 10035389073414974177288) (lf 123157785346106) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025301) (lf 6789149491433807593480) (lf 134702591025301) (lf 134702591025301)) (node (lf 581655) (lf 8560081977201117233194) (lf 581655) (lf 581655)) (lf 17114783935)) (node (node (lf 3691175943) (lf 950356287794053132) (lf 3691175943) (lf 3691175943)) (node (lf 138001528610987) (lf 8560027917512914272268) (lf 138001528610987) (lf 138001528610987)) (lf 794717) (lf 3227955))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298439) (lf 1004399485067329574) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906121) (lf 801730904363253796) (lf 128107668906121) (lf 128107668906121)) (lf 7449960491)) (node (node (lf 3020038157) (lf 1490998) (lf 3020038157) (lf 3020038157)) (node (lf 95119165653132) (lf 116012436258896) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750395921) (lf 6494001601647080685604) (lf 53331750395921) (lf 53331750395921)) (lf 2023543)) (node (node (lf 114909770817677) (lf 138552156323916) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107957911) (lf 7674647250169005228040) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023575) (lf 882802291236175920) (lf 2023575) (lf 2023575)) (lf 3318163)) (node (node (lf 10330573028832560971784) (lf 950356287928270862) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 9002803818478277361676) (lf 1564735) (lf 1564735)) (lf 778271) (lf 3424585))) (node (node (node (lf 2617368583) (lf 138548129792016) (lf 2617368583) (lf 2617368583)) (node (lf 3825606693) (lf 1004407181917274154) (lf 3825606693) (lf 3825606693)) (node (lf 1053955576194228362) (lf 91270203408422) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1648386740300103782)) (node (node (lf 918828891648401540) (lf 139651667968076) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213615283) (lf 8559919828922833928200) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085556881) (lf 792723701618835492) (lf 123709085556881) (lf 123709085556881)) (lf 13872483031964266987576)) (node (node (lf 12013707411) (lf 8265096221399022469198) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9002947931467330224136) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 936853183346114622) (lf 15101272265) (lf 15101272265)) (lf 3408153)) (node (node (lf 7969822190145161576584) (lf 950352989795991572) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 55531042086981) (lf 9003056020057410568204) (lf 55531042086981) (lf 55531042086981)) (lf 876647) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 116558433779736) (lf 40133852274697) (lf 40133852274697)) (node (lf 102815948431499) (lf 1044957720908464176) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510062301325) (lf 936845490254381104) (lf 121510062301325) (lf 121510062301325)) (lf 15638077617)) (node (node (lf 7600770206283894702214) (lf 102266795671606) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639461) (lf 936836692550746120) (lf 3825639461) (lf 3825639461)) (node (lf 64327135043605) (lf 9002947946860493013028) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 117110136283283) (lf 950367282642059272) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416630936) (lf 738678309214519308) (lf 12416630936) (lf 12416630936)) (lf 2056413) (lf 3227941)) (node (node (lf 10551960982613777399830) (lf 116009886548010) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276964839556) (lf 936826795067047950) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7852564549) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 123156108083344) (lf 950352990869733412) (lf 123156108083344) (lf 123156108083344)) (node (lf 99135754527527676485877768) (lf 792714905525813268) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16577781927)) (node (node (lf 5033517067) (lf 98967589650476) (lf 5033517067) (lf 5033517067)) (node (lf 59926672416781) (lf 122607895412792) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297806) (lf 1098982773421408318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104664576181)) (node (node (lf 79724190736521) (lf 9298059835337991585850) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476296319124) (lf 747672312182259720) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827033) (lf 7674728333653995716650) (lf 1827033) (lf 1827033)) (lf 17114833121)) (node (node (lf 12282175639) (lf 950367282910494732) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078634) (lf 8560036924712169029644) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8389369933) (lf 3178813))) (node (node (node (lf 11074084997) (lf 86871082516496) (lf 11074084997) (lf 11074084997)) (node (lf 126456052375686) (lf 1004407181648838694) (lf 126456052375686) (lf 126456052375686)) (node (lf 8560262138234951729288) (lf 936838893184614436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846250155)) (node (node (lf 95117487743115) (lf 116560715481146) (lf 95117487743115) (lf 95117487743115)) (node (lf 167129056116752) (lf 127558314983528) (lf 167129056116752) (lf 167129056116752)) (node (lf 123709085573325) (lf 8560036937906308562980) (lf 123709085573325) (lf 123709085573325)) (lf 8523800631)) (node (node (lf 114910844559497) (lf 138552290541646) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107859607) (lf 828737105475076104) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 9002839868166017318962) (lf 5973385289) (lf 5973385289)) (lf 3383707)) (node (node (lf 88520954912905) (lf 1004407180038225934) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672799) (lf 8560117989505461846028) (lf 69823216672799) (lf 69823216672799)) (lf 1826975) (lf 3440973))) (node (node (node (lf 11208302727) (lf 1245208) (lf 11208302727) (lf 11208302727)) (node (lf 7046897701) (lf 1044951123436044330) (lf 7046897701) (lf 7046897701)) (node (lf 59928820162629) (lf 801734202898137130) (lf 59928820162629) (lf 59928820162629)) (lf 17114718439)) (node (node (lf 17043571204103) (lf 100067638165556) (lf 17043571204103) (lf 17043571204103)) (node (lf 837769598330101906) (lf 6493893499862860808200) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027399313) (lf 9002812838871671652388) (lf 14027399313) (lf 14027399313)) (lf 8523849851)) (node (node (lf 1677893651) (lf 1004379691844468744) (lf 1677893651) (lf 1677893651)) (node (lf 3825655833) (lf 1098953083654602760) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 1098992666073202768) (lf 761931) (lf 761931)) (lf 3522841)) (node (node (lf 3959676955) (lf 950360686377500692) (lf 3959676955) (lf 3959676955)) (node (lf 11953940565911115702276) (lf 747685508603494414) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1925349) (lf 3391835))) (node (node (node (lf 110510650499207) (lf 7822320290746845429784) (lf 110510650499207) (lf 110510650499207)) (node (lf 128654404575370) (lf 1098994319367241776) (lf 128654404575370) (lf 128654404575370)) (node (lf 936861435992506508) (lf 1098975076840013872) (lf 936861435992506508) (lf 936861435992506508)) (lf 7852679219)) (node (node (lf 927828394254614662) (lf 112162400469046) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3557072917) (lf 6125057697579801018376) (lf 3557072917) (lf 3557072917)) (node (lf 134704738771141) (lf 6789194543922755797030) (lf 134704738771141) (lf 134704738771141)) (lf 14020088513050675347548)) (node (node (lf 117110136283269) (lf 1004417075240370184) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341803) (lf 828750301762093068) (lf 4228341803) (lf 4228341803)) (lf 1826971) (lf 3162407)) (node (node (lf 88521357582479) (lf 122607493185586) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893181639) (lf 747685509006147604) (lf 13893181639) (lf 13893181639)) (lf 15638241477) (lf 3260781)))) (node (node (node (node (lf 80273610948740) (lf 3219847) (lf 80273610948740) (lf 80273610948740)) (node (lf 125906229502117) (lf 1004400584444756004) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 9002812830075578630164) (lf 114912455614601) (lf 114912455614601)) (lf 7047274569)) (node (node (lf 13624254603) (lf 138550008840236) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 1044957721847988286) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 1044949473497514064) (lf 44535523156041) (lf 44535523156041)) (lf 139104664330421)) (node (node (lf 97316511015049) (lf 113263120072776) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638441930803) (lf 7231889363602151653384) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728711) (lf 1044928579286925354) (lf 1728711) (lf 1728711)) (lf 3162371)) (node (node (lf 12282224791) (lf 116007872856076) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 8560054939110678544396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15101305037) (lf 3350935))) (node (node (node (lf 13221601413) (lf 116557896908816) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 116009617686566) (lf 2617548809) (lf 2617548809)) (node (lf 5302231115) (lf 1098968479770247204) (lf 5302231115) (lf 5302231115)) (lf 68726792233005)) (node (node (lf 112709673787525) (lf 1671244) (lf 112709673787525) (lf 112709673787525)) (node (lf 11289668611578937106450) (lf 134154579509356) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 114912858284177) (lf 7674611236765148987428) (lf 114912858284177) (lf 114912858284177)) (lf 17114783927)) (node (node (lf 7674638247921714299016) (lf 139652204838996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 135801968418983) (lf 7674701293364533772296) (lf 135801968418983) (lf 135801968418983)) (node (lf 794713) (lf 936849884811231288) (lf 794713) (lf 794713)) (lf 3408145)) (node (node (lf 119307280490633) (lf 1044951121556996110) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200551833759) (lf 7674728317161321299980) (lf 140200551833759) (lf 140200551833759)) (lf 1585320401457348696) (lf 3440975))) (node (node (node (lf 13355835527) (lf 7379517368183718068248) (lf 13355835527) (lf 13355835527)) (node (lf 7046832137) (lf 1098994318964588586) (lf 7046832137) (lf 7046832137)) (node (lf 100344827939109294114947140) (lf 936842191719497770) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1958121)) (node (node (lf 87420906365067) (lf 113261777895476) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089973376620322962) (lf 7674512142180183867400) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 696403) (lf 9002839860469435924516) (lf 696403) (lf 696403)) (lf 16980599027)) (node (node (lf 3556974613) (lf 1004393985495842824) (lf 3556974613) (lf 3556974613)) (node (lf 466997) (lf 7674485122781442850828) (lf 466997) (lf 466997)) (lf 679963) (lf 3522845)) (node (node (lf 12550627475) (lf 1044951121959649300) (lf 12550627475) (lf 12550627475)) (node (lf 125908377215173) (lf 936836692953399310) (lf 125908377215173) (lf 125908377215173)) (lf 1990891) (lf 3408225))) (node (node (node (lf 110511187370117) (lf 116558836432926) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288703019) (lf 950373882530496562) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 1044932980823097394) (lf 1695823) (lf 1695823)) (lf 16443662515)) (node (node (lf 44531361898509) (lf 138550679928886) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740197) (lf 7010501413119470108680) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 8560145025396877279270) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087)) (node (node (lf 7822230218758660702340) (lf 1098994316682887176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8254873651) (lf 87970326347788) (lf 8254873651) (lf 8254873651)) (lf 2056395) (lf 3162411)) (node (node (lf 8191210140627843104918) (lf 122608298491966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165191) (lf 828750302298963988) (lf 13893165191) (lf 13893165191)) (lf 15369543845) (lf 3285391)))) (node (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 125356406513796) (lf 116009483468836) (lf 125356406513796) (lf 125356406513796)) (node (lf 119310502109321) (lf 9002947938064399990804) (lf 119310502109321) (lf 119310502109321)) (lf 128108541542600)) (node (node (lf 11476885643) (lf 1474612) (lf 11476885643) (lf 11476885643)) (node (lf 792728653582860428) (lf 950373883738456132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523123217) (lf 127554087125096) (lf 44535523123217) (lf 44535523123217)) (lf 1135041812513849524)) (node (node (lf 88520417976457) (lf 139651399532616) (lf 88520417976457) (lf 88520417976457)) (node (lf 34638307680295) (lf 7674638242969750470664) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 8560118009296671146032) (lf 2023647) (lf 2023647)) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 950340894765252622) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 434221) (lf 7231916387398939181068) (lf 434221) (lf 434221)) (lf 16980353229) (lf 3260741))) (node (node (node (lf 7231862348606289805445) (lf 109960827043856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046832167) (lf 950356289807319082) (lf 7046832167) (lf 7046832167)) (node (lf 15772262603) (lf 828753601639153702) (lf 15772262603) (lf 15772262603)) (lf 13429788191944442740780)) (node (node (lf 918813498284261508) (lf 2064508) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816619602099) (lf 6493884492663606050824) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085556937) (lf 7010555471708161441828) (lf 123709085556937) (lf 123709085556937)) (lf 7852466233)) (node (node (lf 1204243) (lf 7822338331533634011208) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 882780301003620360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729113) (lf 1098979471933669432) (lf 729113) (lf 729113)) (lf 3227925)) (node (node (lf 6789122479188201341064) (lf 116009215361044) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1144019321196298398) (lf 936825695555420172) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15101272225) (lf 3391829))) (node (node (node (lf 1122313) (lf 7527109335172172431384) (lf 1122313) (lf 1122313)) (node (lf 1342104577746755594) (lf 1004403883784994864) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 100344827939109294114897932) (lf 801737501433020464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1958065)) (node (node (lf 113810124972175) (lf 139650057355316) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187621) (lf 765699906710355976) (lf 3557187621) (lf 3557187621)) (node (lf 1744981) (lf 8560172045895129923620) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 5704687637) (lf 950357387037261832) (lf 5704687637) (lf 5704687637)) (node (lf 101717040857240) (lf 7674512144379207122956) (lf 101717040857240) (lf 101717040857240)) (lf 104576584825608356753915930) (lf 3473695)) (node (node (lf 761869) (lf 116009483894820) (lf 761869) (lf 761869)) (node (lf 125908377182341) (lf 6789194530728616263694) (lf 125908377182341) (lf 125908377182341)) (lf 7047258181) (lf 3514795))) (node (node (node (lf 900799099506311300) (lf 102265185058846) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403964965) (lf 1098994319501459506) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 1044936279357980728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9224480056519836713138)) (node (node (lf 26939175837705) (lf 109963645616186) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573477) (lf 738665112927502344) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 8781695105466144456742) (lf 974937) (lf 974937)) (lf 14093884494345342271550)) (node (node (lf 2080579607) (lf 950349690724188172) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276715) (lf 6272631652368769122316) (lf 105015911276715) (lf 105015911276715)) (lf 1810525) (lf 3178801)) (node (node (lf 88521357598865) (lf 122609506451536) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729259987013) (lf 1098966279941685268) (lf 57729259987013) (lf 57729259987013)) (lf 7449927719) (lf 3195253))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375481) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 123156108132504) (lf 130856850292846) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135754527527676485877828) (lf 6789149498030877360148) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577847527)) (node (node (lf 1006739467) (lf 123155906297886) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 1044951124375568440) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 1044939577892864062) (lf 131405532684431) (lf 131405532684431)) (lf 68727329169461)) (node (node (lf 10035389090457605750796) (lf 138550948364346) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322458773) (lf 7010510420318724866056) (lf 134702322458773) (lf 134702322458773)) (node (lf 974871) (lf 792727000153718826) (lf 974871) (lf 974871)) (lf 17114718399)) (node (node (lf 10268893331) (lf 950357387305697292) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 738667311950757900) (lf 102816351084699) (lf 102816351084699)) (lf 6241820749) (lf 3277107))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 12215181446) (lf 950357389050527782) (lf 12215181446) (lf 12215181446)) (node (lf 8560262142083443769540) (lf 828752502127525924) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846282987)) (node (node (lf 5167521805) (lf 138550679928886) (lf 5167521805) (lf 5167521805)) (node (lf 96768634421388) (lf 122609506025552) (lf 96768634421388) (lf 96768634421388)) (node (lf 53331750363153) (lf 6789149506826970382372) (lf 53331750363153) (lf 53331750363153)) (lf 974963)) (node (node (lf 114910844559501) (lf 139651667968076) (lf 114910844559501) (lf 114910844559501)) (node (lf 135802102669491) (lf 7010591485112017682440) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002143725928598) (lf 936845486764720176) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3350935)) (node (node (lf 84122774184073) (lf 950357387439915022) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576148511) (lf 8560090967907697573900) (lf 34638576148511) (lf 34638576148511)) (lf 1843423) (lf 3457353))) (node (node (node (lf 4764852231) (lf 139647641436176) (lf 4764852231) (lf 4764852231)) (node (lf 3288637449) (lf 950367284923760682) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 1071947981517602854) (lf 1679437) (lf 1679437)) (lf 1648378493627318350)) (node (node (lf 1171471) (lf 123159530176596) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 630578721870413832) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027432081) (lf 8781442902787499622436) (lf 14027432081) (lf 14027432081)) (lf 1693418338057388088)) (node (node (lf 12013756563) (lf 116007872749580) (lf 12013756563) (lf 12013756563)) (node (lf 3825655861) (lf 1044909887589253128) (lf 3825655861) (lf 3825655861)) (node (lf 15101272217) (lf 936856481880997956) (lf 15101272217) (lf 15101272217)) (lf 3424537)) (node (node (lf 7969822190145161560200) (lf 950356288330924052) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412128261) (lf 1098955282677858316) (lf 46734412128261) (lf 46734412128261)) (lf 942187) (lf 3424599))) (node (node (node (lf 4899086345) (lf 123155503644696) (lf 4899086345) (lf 4899086345)) (node (lf 129205167038635) (lf 116010288775216) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793800333) (lf 1044931881311469616) (lf 121509793800333) (lf 121509793800333)) (lf 1712305)) (node (node (lf 927820697673220230) (lf 7527109351664846848054) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825639445) (lf 1044923083607834632) (lf 3825639445) (lf 3825639445)) (node (lf 102762974726248130400632900) (lf 1044925280752042020) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389615733)) (node (node (lf 99516071190661) (lf 936823494854443016) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416614552) (lf 747685508469276684) (lf 12416614552) (lf 12416614552)) (lf 1810587) (lf 3260709)) (node (node (lf 10551960982613777399822) (lf 116010289201200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 9002947934765865107470) (lf 1630279) (lf 1630279)) (lf 7852564517) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 1004396186398179364) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 9002803822876323872788) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15503777959)) (node (node (lf 9597722763) (lf 102266124582956) (lf 9597722763) (lf 9597722763)) (node (lf 3020201997) (lf 1071979319209607224) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125265038) (lf 936856485370658884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 134706483601589)) (node (node (lf 88520417992845) (lf 9298077849736501100602) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098977826827436180) (lf 8781397851398063046664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777863) (lf 8560172049193664806954) (lf 1777863) (lf 1777863)) (lf 2089185)) (node (node (lf 10671546515) (lf 950373879980359692) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 6494019602851450667020) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 761933) (lf 3244349))) (node (node (node (lf 13221568645) (lf 1179664) (lf 13221568645) (lf 13221568645)) (node (lf 126456052375686) (lf 950367284655325222) (lf 126456052375686) (lf 126456052375686)) (node (lf 8560262142083443769480) (lf 1044925284241702948) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772246187)) (node (node (lf 112709673787531) (lf 138550948364346) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686289) (lf 1071984269629177960) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 747687705345048612) (lf 14027448525) (lf 14027448525)) (lf 17114783987)) (node (node (lf 114910844690577) (lf 139651802185806) (lf 114910844690577) (lf 114910844690577)) (node (lf 135802102669479) (lf 8781478916191355863048) (lf 135802102669479) (lf 135802102669479)) (node (lf 729173) (lf 7674728341350577111096) (lf 729173) (lf 729173)) (lf 3293453)) (node (node (lf 101715631349909) (lf 950367283044712462) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911309471) (lf 828739304498331660) (lf 105015911309471) (lf 105015911309471)) (lf 1843297) (lf 3457357))) (node (node (node (lf 13355786375) (lf 109961363914776) (lf 13355786375) (lf 13355786375)) (node (lf 7046733833) (lf 116009886122026) (lf 7046733833) (lf 7046733833)) (node (lf 44535388872717) (lf 828755800662409258) (lf 44535388872717) (lf 44535388872717)) (lf 16040911055)) (node (node (lf 43431850270727) (lf 102266661453876) (lf 43431850270727) (lf 43431850270727)) (node (lf 1089973376620331187) (lf 7674485120582419595272) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 15101206673) (lf 7674674287159932289060) (lf 15101206673) (lf 15101206673)) (lf 8523833459)) (node (node (lf 5704425491) (lf 950340894362599432) (lf 5704425491) (lf 5704425491)) (node (lf 466999) (lf 720654015100207116) (lf 466999) (lf 466999)) (node (lf 1007709) (lf 1071984262045859944) (lf 1007709) (lf 1007709)) (lf 3375389)) (node (node (lf 10671579283) (lf 950363984912433172) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 792721504877281294) (lf 117111747322053) (lf 117111747322053)) (lf 1990885) (lf 3440987))) (node (node (node (lf 110511187370119) (lf 100066161770526) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053944578930204810) (lf 950360688390766642) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 990906280989769868) (lf 828760198708920370) (lf 990906280989769868) (lf 990906280989769868)) (lf 8255332403)) (node (node (lf 1187857) (lf 113261912113206) (lf 1187857) (lf 1187857)) (node (lf 7852171301) (lf 6272631650169745866760) (lf 7852171301) (lf 7852171301)) (node (lf 134704470204565) (lf 8560081975002093977638) (lf 134704470204565) (lf 134704470204565)) (lf 16980599029)) (node (node (lf 810731505810817156) (lf 1044957718224109576) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8254906427) (lf 882793497290637324) (lf 8254906427) (lf 8254906427)) (lf 1728715) (lf 3260711)) (node (node (lf 105014166282383) (lf 116010826072120) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503794375) (lf 765699907515662356) (lf 15503794375) (lf 15503794375)) (lf 15638241445) (lf 3309933)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 98967590576260) (lf 1004403882979688484) (lf 98967590576260) (lf 98967590576260)) (node (lf 128106595147913) (lf 8560117993903508357140) (lf 128106595147913) (lf 128106595147913)) (lf 860233)) (node (node (lf 10403045515) (lf 9297969755648862617644) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 122608298065982) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 114359947591760) (lf 53331750412365) (lf 53331750412365)) (lf 134705544077493)) (node (node (lf 114908697059465) (lf 116561655005256) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 7674611221371986198536) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 1098971775352274986) (lf 2023635) (lf 2023635)) (lf 3187075)) (node (node (lf 12282159239) (lf 122604942622732) (lf 12282159239) (lf 12282159239)) (node (lf 483381) (lf 765688909715030028) (lf 483381) (lf 483381)) (lf 16980386013) (lf 3547567))) (node (node (node (lf 11074183301) (lf 98965710602256) (lf 11074183301) (lf 11074183301)) (node (lf 7046750245) (lf 1071979318001647654) (lf 7046750245) (lf 7046750245)) (node (lf 7181279307) (lf 765703206855852070) (lf 7181279307) (lf 7181279307)) (lf 13429788191944845590572)) (node (node (lf 112711552868493) (lf 1687630) (lf 112711552868493) (lf 112711552868493)) (node (lf 11289920815357227335731) (lf 5239505895649074839560) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 15101206735) (lf 8560054952304818077732) (lf 15101206735) (lf 15101206735)) (lf 16577781943)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322663) (lf 8560145008904202862600) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 9002947957855609290808) (lf 6510288921) (lf 6510288921)) (lf 3440913)) (node (node (lf 101715631349897) (lf 116008007073806) (lf 101715631349897) (lf 101715631349897)) (node (lf 139650796044470) (lf 8560172032700990390284) (lf 139650796044470) (lf 139650796044470)) (lf 1585320401457348688) (lf 3457359))) (node (node (node (lf 11208417415) (lf 7527091320773662916632) (lf 11208417415) (lf 11208417415)) (node (lf 7046897673) (lf 950357389721616432) (lf 7046897673) (lf 7046897673)) (node (lf 100344237589254090412032012) (lf 1044928582776586282) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040927441)) (node (node (lf 113809185431691) (lf 116560312827956) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 9002677715489687502856) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 8560145024297365651492) (lf 1745107) (lf 1745107)) (lf 16980599019)) (node (node (lf 5704458261) (lf 950352988990685192) (lf 5704458261) (lf 5704458261)) (node (lf 3825639449) (lf 8559928838321111941132) (lf 3825639449) (lf 3825639449)) (lf 1007691) (lf 3359007)) (node (node (lf 12550627467) (lf 116008409726996) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 1044923084010487822) (lf 117111478853765) (lf 117111478853765)) (lf 133056612319460) (lf 3440993))) (node (node (node (lf 110511187435657) (lf 138549069316126) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 1044951123972915250) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 1098976176351641650) (lf 61028331806735) (lf 61028331806735)) (lf 16846348531)) (node (node (lf 26939175854089) (lf 139650191573046) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973740181) (lf 7231862342004387381256) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 7674728331454972461094) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093884496544902529118)) (node (node (lf 954862087049461892) (lf 950340894631034892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959775259) (lf 1071944681640542220) (lf 3959775259) (lf 3959775259)) (lf 1663131) (lf 3244331)) (node (node (lf 8191210140627843104910) (lf 116011631378500) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503777927) (lf 936836693356052500) (lf 15503777927) (lf 15503777927)) (lf 1099005867796758692) (lf 3342703)))) (node (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049348) (lf 122606553235492) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595131529) (lf 747687708834709540) (lf 128106595131529) (lf 128106595131529)) (lf 1925227)) (node (node (lf 13624500363) (lf 112162266251316) (lf 13624500363) (lf 13624500363)) (node (lf 96768634470564) (lf 1044951125180874820) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750412305) (lf 1071984265401319528) (lf 53331750412305) (lf 53331750412305)) (lf 1103514964915290292)) (node (node (lf 97316510998665) (lf 113263388508236) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104703966975552176150) (lf 8560081958509419560968) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826967) (lf 828759095707631664) (lf 1826967) (lf 1826967)) (lf 3260675)) (node (node (lf 10330573011789929414664) (lf 122606285078542) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1024053) (lf 7674638245168773726220) (lf 1024053) (lf 1024053)) (lf 794719) (lf 3293509))) (node (node (node (lf 1105927) (lf 112159850332176) (lf 1105927) (lf 1105927)) (node (lf 3825524745) (lf 950357389318963242) (lf 3825524745) (lf 3825524745)) (node (lf 13758980235) (lf 882796797167697958) (lf 13758980235) (lf 13758980235)) (lf 1957999)) (node (node (lf 7527046280383705464964) (lf 2080894) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100617462112403) (lf 6789032397843495747592) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432137) (lf 7231916400593078714404) (lf 14027432137) (lf 14027432137)) (lf 1693418338862825560)) (node (node (lf 3422724115) (lf 9298077857433082495048) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 8560226073697495678984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 7674728344649111994430) (lf 15101272277) (lf 15101272277)) (lf 3277077)) (node (node (lf 7969714099905612644488) (lf 950349691261059092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1613893) (lf 9002947933666353479692) (lf 1613893) (lf 1613893)) (lf 15101206689) (lf 3424597))) (node (node (node (lf 4899020807) (lf 7822257240352062128152) (lf 4899020807) (lf 4899020807)) (node (lf 1342130966965354539) (lf 950363986791481392) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912724082829) (lf 828759099197292592) (lf 114912724082829) (lf 114912724082829)) (lf 16040730801)) (node (node (lf 113810124955787) (lf 7527172400960118521908) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557187605) (lf 792721504474628104) (lf 3557187605) (lf 3557187605)) (node (lf 48933972254741) (lf 882795694166409252) (lf 48933972254741) (lf 48933972254741)) (lf 17114816699)) (node (node (lf 83418980840614172431630340) (lf 1004400582565707784) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416630964) (lf 8559955859918876213260) (lf 12416630964) (lf 12416630964)) (lf 1827037) (lf 3490079)) (node (node (lf 1279072873453092876) (lf 122606553661476) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 954875284611965060) (lf 7674638246268285353998) (lf 954875284611965060) (lf 954875284611965060)) (lf 7852630117) (lf 3539297))) (node (node (node (lf 900803497552822404) (lf 109961766567966) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3020251149) (lf 1004407182856798264) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 101165808058424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007157)) (node (node (lf 44531361882121) (lf 112162668904506) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573461) (lf 8781388844198808289288) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 6789194546121779052586) (lf 729111) (lf 729111)) (lf 17114816751)) (node (node (lf 3691192343) (lf 1004392886252634124) (lf 3691192343) (lf 3691192343)) (node (lf 105015911276699) (lf 6493992581253686394892) (lf 105015911276699) (lf 105015911276699)) (lf 6510321749) (lf 3211569)) (node (node (lf 123705863954585) (lf 127557510103144) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874309) (lf 6567779561946705330196) (lf 57729796874309) (lf 57729796874309)) (lf 16040927463) (lf 3228021))))))
set_option maxRecDepth 524288 in
private def p29015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c40987e089c70a646e54375800a2ca41808e0306cd0dce30b88d083bb0164293400589c6382c01d8893163a170c5a28b410dd637342ef8005158636c40ee844707ca13746e882fb164a19b434487fd0e321dfc05382ac83bb138c7058005158607746ee8b2483bb138c705803b077e170c5a28b410dd637342ef800515860d146d8896b12ce0acc336830d029618f43f587ed0e3a1c843ff87910d120e8c26e86bd06ea0dcc0ee83e509d22b943dd87bd0e5a1ca43e587d50aba16cc219846f0b3a16ec49b463d8b862d145a086eb0bbe18f2271cb39000a2b0c0108b4108a6170c5a285df11262c746e684e307920fec35d8b3f0c3a181411c8b0889c7170c5a28b410dd6177c1bcc79b0e3a1fac31e4377879a1a243ce808d8fea2002002c5c3168a36c40198e0905322c5c5a086eb1b9a08740028ad505f62c941b88ddf1bed00160198e090b862d145a086eb1b9a177c14c8b170c46028c4b58967000a137427284e316720f9422380b70c761f9c38b87751bee09841b6837706f202340458b350aba2b3c57287cb0f9a07bc39687290e661d6408281e7105900160198e090b862d145a086eb0bbe0a6458b86231b6218dc3f387eb0e2e1c743ba873d04c20004002835902bd205622380bc8fd320543f44dcd9126373458e4e0991262c7410d8dcd8bde094c59f47f18c461fc22e1c5c31b9a0a645618e0915862d046d88e0b167211b444fc453113d3836029822a9c130c1c6e84815902a1dfa702c2270452003c2e882709baf08a43028b3e9b9b17cc6e645c38be6170c6e6c21904360c1c6e645c3962e17cc6d88893163a2d0431182a31bae00cc6fb821d0eea1ddc183830305fa1c5c38e8ad516522c943be87e70f0a04fc1568dd5057603bc18983170b86094c5848639167e111c30280bd001e08b26ebcb170be6224c1b882a3164a00cc17e821c8fe3022422986390fce1c5c6eb47278e4e1fc23b6c8130ed936c616b8893163a36c41398e05042d36c66d88e091689382e01d85f50439382616b8893163a0ba417082f116522c9456a8037043a173c2f78d53167e0c8c11e8b089b632d0416b8893163a17cc10e800d002e00cc01d803715862ce456a8db10c3e18845a182e705be2ca4592867505a2175c19185ff161208f459f4db19682178422985f30c721fac38e879b079a137416f8db116491f962e487270fc9381e1458b409c0b00cc1448ac29c0706bc5724e0180aa121c30483f89bff188c12f4df784e637da6fec5d7002a08942eb80150d6e065c1a04dfb87ee00526fcc6750d3537de12f8623168137d66f9821b1bb3172c2e68dd89be70024005822b1be317441364dd5827e0ad23c3c7210f0d37266f5878c912737245a285f31baa086c5a0803300762b0c59c846d08a60a4c4494de38066086a6e4cde31baa372459f85ef1b9a086a6f7c6eb168137266ea8dc90d762ca26f6c03b0bea0f823a0c03b0bea0f8a392c7250e8137ae40987749bd3198c59f4de3806e37546e48b291bc60c1c5a2821b0bde1aec59f4de3806e375410b4dd9845611ce007826c88db11cc2b1846c9bab0a6c5618dd51bb22ce42fa8de30439379e21f846e9bcb15242174de396820a6c5618295162e02241398de31ba11cbe3e8872e9bc70b5c31182fb060e2c945a283710dd637861318ddf8eea1c5c3c683a29bb30a6c5618295162e02245a0862304e617842298dd91bba2c941b882630eea1c5c3f3863b03b61bac56a83071689377617d8dd09bb720143cd4dd985362b0c0108b4108a6178414a8b171baa02243118273043a173c2f98b450dd618ec3f387eb0e2e1c743ba879b04c60f341b4837109ca2c946dd8ad49baf1dd41304dd5806e37426e9c67505a537266e78dc89ba3076c56a4dcf806e373656a80331b97076c5614dc99b8e2ce410b821b05ae0c0417a83030b9a176456a8b25168a2d0409f84e50cda1bac34487fb0e2e1e0c15d836906e209ac58b4dc7807617d410d4dc58fd6370e40287649b83178c6dfc023042136f6317809f04dd36ee0a282d29b7318ac1364db78eea204c3f34db58b2614fc2e04db38e6603ae40f875681d303a400780ea9b6319d46d7c2fd0d3d36b617c832106c136ae57c82ed15a924fe1a7835910a5237e49f868311bd36a633a85eb0d31369e4078da58ff21e9a6d1c0091b4317c41f14d9f8b4e135c29f85269b3b08f41188afa9b37169c256843b091535de2d48d769b33024c14b80ba9b2f18b41364d958b560eec50c4d938726364637186e10bad363e6af81fb0863074400a442b8862143c215462989de17c41f246278c52189c2bd4d8d8a92070a6c5c549038936263ea8d8790321ef26c2c58b09d2077c3a9c7bf101a1d4a6c1c58503be16cc6c0c75110321f526bfc43508ad35f622184909af716a41f6843b0956122a6bcc5a7096235de1f6848e9aeb0fb42d384b1091535ce36c86f29ae310ec2344d6f96062c6c1208b1e9adb18ac1384d6b8eae207c3a14d698b4a073436881e71acf1be46b2c75f0fba209a1c6c6b70bad071e317857a837b071c28981bc87170e342bc838a9ac7188c31b4d618bf218943234d5f831e073c0fd4d5d83a607d26adc53d06a21b0a6acc59f0a5615fc2da4d57830607922d8c5810b3e129429b85b0812b024404a857a9aab0db412f4d53828a0b426a8c0310179) (ReplayFast.packedGroup 6 0x3a0641287b78ff21eda73fc4c708dd39f60ab86811c4539ee0538065157d39e60ab81a09acb16941d68d649cef14d42c285b49ceb167c35586d1075239ce37c8e3d0b6939c62d683b31ab939be0b584f49cdb0af41864e6b89b215ea734c0950029399e25d848e9ccb140c2064e638d9a38ca730c5ef043135963668d651aad397e2c28e2e9003135c40047619c5e05f43ef81e50f2e1d8272ec595098a170272dc5850a6e38bc0d08e598fae390640687469acb359471947578ca2122236ece410ead1b6e36e86db0bad395e26c86db0cf939562d586df07661c22729c0dd0915394626b859909e9393e26b84f49c9b0f3c2784e4b89ae13c2724c7dd0fb535ae6b581a09c8f064c041c3f10a4d020604080090105391615e838a9c870af41c74e1f8b46387a720c81f0fa538fe0ca81f49c3f16d43e9881f0eae207470f4e2583a203540f94e238a62135471147bd9c4a1ef271ec7d31c77207c40e4e39857a0cf271bc0f103bd38d60ae8e289c67168c35683ad0df138c61d781951ab938be29b85b49c5b0fb42174e2b9032205a3d1c7bd10321e8a3dfc80d0f7d38a62c584d50a5613ac713cd891ab1389640c88209c4713ac0d08e218f7a20643a24e1f83ca141c37c4e1d831a07023afc7dd0ebd386e1d281e48ea320643a84e198d86385e3ed87dd102138560c686b50679384e0c48d5c9b6b169c6da4e118b320f3c2794d75888635d2707c0931b711836307860d0a4d08b6307822c9c130d7c19787fd8a4e183c3fe4e078ba2380e026822a9bef00c40614db190221f743a54b45812602ea5a1c3750ec52c762f884ef0d452b5608880ba8ecb182c11440c580a6089a00bc0171652001457c80c5048a2c7239ec09d0af503166d8873c8183030400580c48c7b18f43b24acf800a0b9457c473d8e7a2242239c60b0c5611cc11748038c0a08a239ec00515f21cf458b8b410bc619745a18273002e2ca417282971586007c1088765100a1fac567880316892b3e00b8b290e7a2c5c0028af905ca0a5c56181db15aa0bfc44e47758be21a6a39ec0170e7a2c24594800504662be239ec0171652001457c82e504e6093459f86051bd220545678b3501160db412e87770eea201440987650f1a1cf41d1802700461b9459c8ad5168217b43758b450cea0bfc34d4def8c4a09826f4c6051c19377604d84831b9f038c44bc0510a4d1e463fa87909127051417f8dd284c3022c1304815866208a239ec2730e7920062c984f48ffb016411547e18eca201438bc7eb0c6d0bce04c826c802f373c00b414788a60f3200bc00515f22d04148800515f2005c561801f16820bcc6e88b450bce1c5c37582110ece1fd440081db11262b5426e82f71aa619ac34440179682001457c82f31ba22d142f3814706d21ff400b8297162e1c5c40a800515f2008c56a82f706bd005e5a082f31ba22d140028af90fc2005c013802316722b5417b8d530b9e19ec38b86eb112e1bcc2ce859b07c91f861798717000a2be41798dd1168a179c3f087fc902b188c40a82109baf00240714dd185f236ae33a82d08f3f1f443cf489383b62b5457282f7035e05ca38bc00515f20b5c177871705a120563b188130eea097a179cdb1168205140028dab15aa003400987fd15f2178c6e08765100a1fac40a8b450dd6076c57282f3158520560a280051b562b540a382cb058604f400680130ffa20540cc8362902b001457c8dc10ece1fd439f8765100a1fac2f1802302be13740ed869d15ca2b0c37282f38246366405e8b17088e35520a3c7fd000a2be44498dcf059e19d45a282cd028a2b541798db10bce008c10887670fea1cfc0a3813d06c2076c0cc8ac3102a057a6e7c7fd1bd2001457c83231b9b08dc5844dcb828a36f6018816e9b6300146d88af89127001457c88931b630a445a045c5812609a2001c36d04be09742e28003044520560068013000a2be42f3802304221d9440287eb12d225b426e84e5167236c458b8b4115ca1bac3118123102a18ea6d8c29712ce36f42e6862d07ca119c2bd4d558c4618ea4b5c6010bad259e14b826e91271ff416b82f715aa0be45a2800515f2179c01187e184221d9440287eb0cba1f82416c3f10029200e37587828fff13941e547fd963a001457c823116120c8c1248dd68ff718946aa47e19bde2d045a187838c4218da3bfc5410a4d1d3601c84ef02ed1cf60028af90422178c5a0422d80b208b2314c0390c511cb60eb81d500291cae375863a8e2b1c54003472983aa0e3a38ec317056d1c5e33a8b448c7b20143c745c78c5a15ea2e1c8050fd5138e2a084f4800b00144498e07163900166e7800486eb204c3c142b98e561d32002c5c3168a2d0437585df06ea2b540028b290572171c3368b2505ea382c10e8b390bde13940128b3f0c6e1fac38e879b0c2e0f2a15cc5c3168a2d0437585df06ea2b540028b291b620ae459282f51c16085c59c84e5004a0ddc34484530ffe2b0c38e82990fd6358c58b42b98b862d145a086eb0bbe0dd456a8db1027e18f438b878305760ae41b4836b06262cd427185ef167e1c645a18707076d138e6d8837515aa04fc31e87170f060aec1b88b1709c6086a392c57508dd1c8639288028c7b170c5a28b410dd6177c1ba8ad51b621f9c3fd868909ba139459c85f507ca111c31e47198c4217e431b86bd8b92)) (q (ReplayFast.packedGroup 6 0x3cd62748f339b0e1f542da4f318f5e1f02797c57f0d0a39da796c4e91b0e1f542d94f239e461c22795c18f00293ca63548f278d9a1be2792c1f303a60eda791c63f08fd3c861d286fc9e330afc0a44ee38be20f82746ce9309cd1a8e21d84888d3b1a8c2e7869c9c4714c4340858909d6388c6c385071d193ae621a847a9cef16cc6c484ea9c43063c0a447238c1608ba2e4c7230b911cde72087cd0a7a1cdc73c419f9c42067a733c03b0bea087a23cc43508f1396e01c83e09c8f10fc00a4e2587da109a6cec02b005e13ca6cac1971b1f013c2934d85832200526c1c34d1d7135a62d08f18903f150c7124109893a042240cc59f1cb50dde2f28376902716b46c7480d89aa3612405c59f1b0520162968ee28ff314d473a47f185061fc23fbc5ad1b291fd61d58d688eaf12cc3ab47f38b52399a3f1c59f1ced1f762d68e468f07176c3c141478bc2051a3e7c23b1b39079e2d281e688f7168423d44eb89aa13aa273c4d509cd16de2cf85b68df3168c37c41e38b4a078a37dc5a30df51bde2d186f688ff168423f44798b4211e223ec5a108f91c7e3ee871e8e37201438d47af8ff21eba3b9c7f90ee5142640685088f9b203440547c790321f1a3d5c8190f551f2640f87c88f2b1e543fb473f8fea1cfa38ac8130e291f2e40987f28b931f8c2e4455d8f9e15723e4c7cb0ab91f1e3e6855c8a131f1c284471f8f921422003c71f000d1c6e38d80069d6b1aa436881cd1d693c7e0c181e58b4a07922d9c59f0b6539362a085991c993bce0c481f48dfb168c37e4d5b8d56356a75ec59b1d7939762d38e5c9d5715247794d7d8b5235f233ec4d90cf9052626d81488b83169c2e044f989ae13e2279c4d709e513de26b84f6891716a4245448d8b521232244c5a90911123e2d4848e892316a424847098b561c2257cc00515f12c9600b8b2483f316b40fc41f38b5a07ca6aec5ad1ab907d62d681f483ef16b40fb479b8a8a1e6a72bc3af1d551abe3578e569beb0a546fa4d5f8b5a357a78ec187037d3b8e2518ee283f716b40fd4f1b87de149a78cc1e30ab211ea78bc43b08dd3c5674586c29e1700a403c4e3f876a38fa75ec4d70d223af2278c61709e1397e300861c9c5f16a41f685269c4b07040e281631d2135962d68e248fb70d340bf8e228f4f1394536479b8b4e165425e85c08b87170c3cd474b839235923a3c59f1c5e1f6c3eb87dd101a20443a38ef48e93167c72f44f189ae01a429e83591e16141c28181a30e921d2c3fc87dd0f4e204420586c9077e19fc27846c58a7a1a0474b8e930d893c4e06a80d900293a5e29e85911d2d3bd629e835900d2185c77a4f11831239c22dac59f0b693c3e291842e9e1b0d3c35586c29e17135c29e83590c2e3c243638505101e20443fc87dd0f4e1d2c205819d077e052c2794f098a7a0d640348617034636c43634f0783fe0702782c43b0b2a12b42344f0383fe38c2709c5a703fe384a74fc35b02d63a7a780c5a502fa079277fc14b1c9d3bf60a581c09df71b5c36a85d69df31aa43634ef78ace15e437947a5901a1e923cbce5903391d563cb87549deb1cdc0d14ef3831207f403b81be903b207c2d1881d0df11e1640287849de3385c3634eef8da2168c1d486ad0df13bb62c286d103960eac70fce1f09fe13f46b34eeb89b6149a774c1cf0861042603381089ca716b41f684b51ca53b9e1a78ee58d561b1a771c61700ce0f042074e6f8a8639ba770c7b10f413b7e083825102093b7605a801489d3135427447378a0e1b1a084cec102121e9440687369d9f0fa42064ea58b1e3a923e8c30b1d9e0c32391c0070fa21c8a70ac3b11c291d862c281c90b4a1d82737c6951cdd3b6e0be81a09db308c462f44f589ae166c27a4e1b8b4a386a76bc077099a04e270dc6a50a0e386c19e4ed580c6068a769c2bd0615355e2d283ad1aad3b4626a814b09d53b3e01b821a9d9b0e943ec4ecb837a06fc0c6835e8eaf0fb43ab4ec98a9201dc09d8139011e030c01a803108523b1e29181be961f36943a4473b8f2e1cea57fcb4915fe08dc58747b1903e1ec23ecc6d91c85069601480ba833b069427f819c8e73127c2c2859f086a3b0c3998739103e1fe43d887d908f613ec2d94ec589aa14bc0ae86850b1613aa726c4d71c993b0e0538499020d384626b8e109d83185c29c806707d212742064e15857a385275fc23516353af61ea84f089c7135c2cd869509c539e62988e789cdf135c2cd8e6e9adf33bc12b8d6e9d7712cc6bb4eb982fe0c7c12181a29d6f16743794e1586b6385240bc4d71cdd0cee19d88169d6b0eac6b3c5a31acd3a8629e8ea09d6714f42c884d502ae1a042758eb19d261b0a74bc4d502ae3a5a757cead061a1a3c34b85d69d5b05b40b280149d5716b40ca81d303f53aa6291852106793a9e2cd86f29d4b029c0ef4ea3887615ea70cc5351ab21a1470c4e738b3e160c3668e729d4306846d886c28677206440443398672149419d4e659cca1afa6b3cd6703c93a7e0c68e9d8a86070274dc5650ace0e3a74cc4d51d2f1a042754e318b5a38c271fc5670abe38fa71cc3b11c713a5603b8d8a9d27361c4044e9180e201ac00a4e8f8d0a1b0a3c5c81f0f153a3640486c29d1738ec4034e8987d21f1640f87c50a113a1e35786b30bad38ce2ad8e3289eb150c27a4e858cfe1b0a741c2dd184d) (ReplayFast.packedGroup 6 0x332284cc2df05ba300284bc5470406397284ac3e9093611ea849c029021a4152848c64f07e61222847c599087612bc1ec8468a11b107c2f6802f07c53f2e24c8fca8ea713ac3a98ea4a11714cc24d85b2a113050c04b80148e33176c38c508789760abc33446dd80a61aca27dc4fb0a0a16cc36e81e4a10b150c0388169037d420e135827101260a9a38ec66d0e39420601785ed083e0f8283fc2990066030a83ed07d19a232b411f8afaa0fb41f4119824b161541f6595823519e504260688108a0cf06cc0b74b039606092411e825515d92c0e833824f046e2c0a833d06715e1375e6eb80bca0f717cc181869ea0f32e9c6a98b5ea0ef0c440a282d4a0eb41d413f828f197141d65cb827b170d41ce004801102e141c62bd8d2183d2025c0714cd9835a01e265eccbd050a0a2c66c4cbd997a0a446904e778a5639da837c73b0fbd042e053810aa0db17cc10c506b8066085a802d0050d8d41a6315826aa0cf090c65250659de216d2831c095207a02ea830c03102ed3e7e3058f9ea0bf180435c505d8a6a16d282dc5810b65416607080df0029415e01a9055811e02f2829c09301793f8e01b803b09e51ace11786b30c161c222a8c1830d5614d41d685511ab73f8c2da475d8f9a39046ad45538eba1edc3ad85a501a20fa4284855308f53e1e7c387589dff14f40d04d5b8a7a356c77f81a0a09f14fc2c9904d0cea354c82750518a7e164c825ce4b2096393a827c69b0be213ca826ce4f1c960514825c03902dd3a2e36686c31d161bda7ddcefb1f754126306822ea08f029c2518104a08b357c82181fb102615dc1fa848aa087148c0c9848b2083110c00a503f891e1234291857703f538462a08e10a07b00c401a84f29e2740a47898431a05207e40fb8193086140ee04780e6a07314dc2da50378b9e0b3a81ac6d1103940ce62e8371189540c62ba8468a05f074c0fb502d898210aa7ebcfd71e3d385e6ad8e170e9140ae1fa80db0915403e2ea869e9ce71aa480746ad8d5a39ca814c1cf031e07d2343c6871c51409e2bf8f32a04b133409d4e21839e3882811c17f10314086049901f805202f223ec43508f9407633f8ea09ec314bc7b04f2b83263caa80dc52f0a7221b238fc71f0d8d40662a284cb085d3a262d08e889d631a0475846c58d561b12780c1c91e013ace3548eb29d633ac42735017806e21c62f9821e90df21c443783ab114521c61d483ad10e135ae0be8d6b1e01405601c83e4a0271bf471e85b2a023180c30085269fff15fc2754ffd9ffa3ffa40ec81d0b653ff61708ffca01f15fc7be4fff9ffe31da806c6850b0e3df2805c3c109d140263418f158d9a3c5437c50078d86401670b85b2a00714f43e68e410d8e141c0d05001801609b2798c3c11e610976045825c9fff0b7461a4ffd85de30922a8c5510a9e359a7fdc2670bad3fe629786810b123df27fbcb4f159603f45e74ff587da12cc2174d8982aa20621a4c1550691207640e87d2833b3624762417986b2018c0ce417382f200340b94ff3894a029c4054ff182ae206271bc6810d851d560be81c90a62055c2c5819f09d61eec3e180eb0eaa38dc0f14fef82aa0d5c40c4fed806602ea7f5c09900293fa60ab83511c453f9e1ab8e1886930d240d04ed586b23b527f2c09304d93f8e6ab87d29fc312bc2464fdf809a3c2a7eec5f30d313f6e2bf85b29fb319442444fd78dba35626d8c6811b613f562ff85eb0bad3f4e317809f04d91f660e987d89fa300cc10f4fcf8d521b0a7e6c6df071d3f2e06881049f9303440f14fc7843600241154fc583a2037c0f94fc387f2149a798c5871afe3cc42734fc189ce3efe74986be9f5f0d147d7471f8e3e20427c6cf8d03c53ef61d28d5c9b0336042da4fbb8ce61a6a7dcc08f01753ede1a586c29f6b1f343614fb38dbe1c227d8c521085d3ebe02e81c49f5b06340e24fab87da12227d4c4350f913e9e01a83de9f4b14940e04fa38aee11ba7d0c0351b4111e61f484789e5b15fc29584a107823cb2799cf3309d53e7e029822e9f3b185c7734f759eea1bca6b8c4af1ae1399603386171cc93e6e164867c9f33143c29181c29f2f05ec0f14f958bea0f927c9cc95188208dc6164f918a4a07127c7c18903893e36282847a9f170e9c0e68f1e9f130efc33f8e4a9f0b3e143a24f878ea2077a7c2c0a71ec939e60bf83511cf13e0e1da81f49f0312fc23485750de53dfe1df84569efb3ac42754f7b811e02fa7bcc4b31e91067e0cf84ea9eef1e942044f758aea11c27b9c5bf04193dc635a83b50e113dbe03d8f6d802205ba041c05101053b4633f8ed09ed70d5c0d08f698a0e1b0a7b3c02f005211b27b2c58f0ea21eac0ef855908ad3d8e01880ba9ec33b143428eb09ebf10f42344e338d620b0433e4d5781d638ec7198d569ebb175c7adc4410c9612227acc1d3057a395c1c7838b0dc60bca7abc6cd0d521bda1fec3fd0d7d3d560e981fa9ea7004c0b74f518ba61a627a7c40f0f471e8c2734f1983223c626b4c0991b711ed63ad87b51ad136c67a28db11ab53d363688f4b8d521be277fc67f1dfd1216313848508893b961a88ee49e930fb42454f4787823cea7a2c17f1e870d440d14f4187d211ea6c2c43d0af5065e0cb8d849e7f05f40e481e29e7b1b343764f3b8afe1a046ac8f399b12139a79bc5850b6a07243e980eb03c5))) (q (q (ReplayFast.packedGroup 6 0x265a4e8c13d0b5616b444883b921ce437485c83031393281414889de938709ec1488a50932718c42eb498b823e3f7a4b9c04d00f1257e2b6856b0b5616b4463838e8abf16ac2d387130abe257c1458285143d157e181856b0abe1bca4b7c5f32171258e2f9821a92c3173410d495f8ad6157c53486f305222a224aac1230411254e2f78de29193046407448c786520eea456c62504bd22a633682ba90ff0eec1c748778c0a0ca411448758bde1fc23fbc5a70a3e16b428690b28fe300b410d4783851e1e0a3c7c2bd07751e0e1498a1e8cd704f44484645816200522edc42300f9147644283c110fd0ef61de8a5d142608cc51243bd877a282c1228a2a877b08e41188a1686eb17843f842b7809a08ba09ec13d216e433415b8375027a0ef4154856d0ad6157c87a88a910ee0e3c17e86f2877b0ef42b6856b0b56169c2d6855f0a1a0bd418183011c9e42dc1c788a9145a2a6c4e8823b047a258c54a908d1526139443a88ad11923bb446343bd8b5616b411482270c0a01344b082f5077615b42b5896e827b04f41ad8644827b176c1898375042a084c15b90cd04e60b5c2d585ad0a3a0ee485890e706d2099413383a30f1e1e1409e82250bae0ef434688bc827b08ac3028015027a0ad4538825314f1147628e851f067a42fc1608a7f04a6094454a89631c0e43ba322c5db0652429c46545db8bb6147428f8341067e439c85845db86ea15ac2d585a70abe42b21bac2b70552169c2d690a106ea25542ed835b0cd608c432289de8cd70adc15490a10bb60d6c1ba89550552169c2d689e30c8b082c08e82a68bb70adc15483752142433413985ab0b5a176c11883bb05ae15b42b58a2d11520da41c783a305f20bdc3c78a3b1386370c2f38dbe8bb716ac2d683bb217e1fda1bac3750452089c302804d0bb6286c12a89528bb7092412390ec86eb0aa48508329217e2864124824714890ade866827305ae147428f85db1392191485890e7067e42f415b8a5d151e0a5414b8a17151a262c2f18621003e1f8410842b78c8a42c44e4851f0a3a176c873833f217a16b42d583b904ce09941b490cd04e60b5c15b8213042a0a5452c8a6b14d20dd411585d7077a0c1c86f89e886eb0c4c3028225002a299409e8783056a1e143f542b7856e191485889c90a3e14742ed90e7067e42f42d685ab0772099c13283690626433413982d706120c2c50a8a21143e19ac4af8605044a43cc50d802b0f0600543f3813d06ea0ad24afc22b0bae01342f590f28cd716ac2d3868d0e250ade4e4851f0a3a176c32290b121ce0cfc2d685ab0772099c1328369062609cc16b820f049a092c850830906160a5c4c990f312e6257c4a686050bd6178c00f85d7042219ac15b4993809a00ac1158605002a2ab44c98a79027a178c00f82b516860842522ca9521d2258a4e4c5ab0b5a0eec322d0fb217e43922edc5db219a09cc16b856b0b56169c2af87130de629a418183050c8a284c4e48a6b0bc6370431087e0946f1c9c31b45db8cba176c51b90bf153128de2ed8663155e16ac2d683bb21620ca414a8a37046e28822edc5ad0b520abc07490cd04e615ac28d851d0b56169c2af86630bb629141dd83b90652099c38986111b6f1bcc54bc6930d1a175a522d0e1119742fc4fa45dba16242fc54b8a45152a26b42ed88a79ac636dc6f748778b5616b44658877075a229a544c303142525be1c788a921f90ef62b5851d0b5616b4719867d058a0ef24b0ca8912c225ba87ec96304aa2a52544c25504a22a2287dd0bf14c1256e4aa8a2512b608d4509495592aa08c411d895292ab25541238a0aa17f16ac2d688bf21b2390c85f50f990e622dc068882ea1ef188431c50bf90e622c61d688a4915316ac2d690bf10f321e445888a89ac311dc6b0496184a609544b050f594c229fc11c825104a643b45164e438ada15ac72150f3a1e6095c1258a1aa1e725bc1268952a1e300ac03e50ef8c0a175a850d0a121e643c452e8233049643ba879d0a11426285c11c8251141643a44a950f1846209141238a2b21d22582877d0a1144a43a44ad50ed8452089c302804d12dd43ae0268226a1d30134302822a8c8b0a7c32290bd146743a48758a0b049228ca875c23d0462286a874ca1314ca08dc51250e78b5616b41be83b8a1cb0abc871d0e113e91d8e2998916856f1d8c1ba82b6a1c3169c2d68208a1bf169c28f85ad0a1a081c104806b038543762b6856b0a3a16ac28f85ad071e0cfc1dd50b98ad6157c37990b89c3f1b3470f50db844a0cfa86cc5ab0b5a435e45590d590e60eac45f50d3809a4346305822aa19f16ac2d683b8a18f16a42d690c6a19b1b9485c50cb811e03b2864c0ef017942c62d585ad21620eea863c10d01d14316026801491630e9c45850c386b6081a860c35b038942c685883b8a17f16b443750bd8b5216ac857c62b215d19162d485ab0c5617fc32945f98bf2191285dc0991ad942e62d585a70e2542de2d585ad077542d60e4858503bd42ce0e18206a16315b42b590b09fb714ac7ed50b1857a0e4a857c60b0ca542b618190ab8de61c4a854c11d0411429e2d385ad040d42963058e0ca147026402980eca14342845448a5d0492285a850d0a114ca093450950a1848a094c50d509f861613bc184509d80b2014c245509b9b8a18e284cc41b1bd9304684c8c1105da) (ReplayFast.packedGroup 6 0x1ba43e351658d1e19f28b1c4c7026d458631a80a916e938761ad8e1ca2bf17a4108515d80a6038a8add03d017900f61eb8d9d207a3f8c01e4479892a11e28acc5351ed145562ca9154a1df162487751578c2e13f2816c3cf00ee40b28aac4c30b81402629c9008a2a714542bd5151879e10aa865c5470b813dde7bb87d6a04b15d42b29007879e11a27b4c5830b693b5e29a90068eeb13cc3ba8e4e8e0716bc38940838b561c0c32e8ed7204a020c86544ff89fe3da28a7c3611905328e2d79141194545361af8e949d73125c75c4ca38d022a3c64d844d1945452e3e48435122945261aa88dca28f0d544684a8587822a128a2c34f11d52a16297858709cd26a65428a5b01f626a278dc6b71e3502fe14c80be9f6b0d147da51439b3a070a8a0c7130cb644fe35a83b11f6544f67d98e0f072144ee205805d037944e615790249f8314bc7e0513785d21afa89ac14b062144ce31784449aff12646bf4715819a1c527b4c7cd1ed144c61df84068feb1aa43fa48018a7e2002258c54507da12c4214512f842a0a7a896c82d084d44ae1df89aca25314fc81e90fc9f131f343d286c91f12101a893c3c1122136ce6d98106a24b12e48155123897236d2890c4cf1b691e3e1c9878f0721447e1fb8610a23b1a44379511b87ea016a88cceb512710eae48283ab1271445e6e98342a22b01a40d15113806642e2888c2ed19a9443e2b985269a7334e45d684531a613df62978f7c8923124432d848aa21b023c884510b8a9201f2884c04901c5409603b90249057019c4154b3b80ce2cea7cac03b1f29217e1e0885ea20f14242ae51058602440e01b821ca0ef41dc18551018cf21ae287fc2270452015c30650fd8a7e200477189aca1f7027c138477f87e21dfa22ec2c71bf9116622c854d08b9346616f8d18a1eb0df414f50f3828a0e3a877c52f1d313c26354817d1e1143b62888513067943960be8ea08d3717342ea869aa1bf012403c4bfb97f631fa86ec5cd0baa1a62866c5f30536378a861cd3919a6093c5964bfb97f6066c57450c182fa3f22286c50d0af525062978539128142de85b8e62a17f1a0c7b540bf812602fa85ec265072142e62f9821ca16f1bb441050098d524022859c2b3061942c62d483ed0efd38e630b8587078238e2856c6a91e11429e29a85810d0a3ce2280c50108f541fe10982a69a2f345c68a4f3d8d0218d479e4f6b8a6a16d43eb87cd1c823daa820c3ed1d193ede3558fb69c57013403e46ed9c56361c2c6852f0d02139c3768e729e7312841e08f390b6540e62f9869a8ddb1124376500f8b9a403a81ac68509d5406e2f986f2a02f0eac81a500b9db6396481c4fe79b3a06fa7efc0090016038a6a6c545096238b260dcd4d183613946a34fc78d6e0fcc6cf433b8d7e0cec3764fa5998a09ec6834f838d561aa447b4f819f021a0c34088d69f03236c34289329a2f342c35d8d169e9302b405980149e3b150c0b18f1c9c7314bc71c4f478cc234a27a2c2c31dc93cee5d284e516b53cbe2e685d10c393b960c38148997f32fc1488d249dab142c28c81c09d8f14447d24a1b831a286c0e24ebd8a1e3b1a747c3f100b53a3621784291d1717b41f24e7d809200a403e4e778a5e3a3a4d5c9ab1352149a739c4d50b0e1f1a3d1c7a3080d1b060c690c089fb1b0427e86c89c733a343644e25831601bc0df4dc3896a3d226dfc545096217026adc4b90b82143c289848b19fb15dc0f94cd98b0e402a658c5851ab52d0e3548e8a960714d4739434982fe0d2257fc53d1da92abe2998f46890b158c2424a9b8b3a3e0254cc5351e5d1c760158cd885b70b6c38e4a938afe39da547c52b1e752a3629e8ee4951314f47a2497b8be225ea53fc09320fd29e6016821694e314f480d4a6b813209a2534c1951f051f661d787d88eaf16ac3ab41478042051a4d6c53f13592996183901694bb150475e46af858a1aba52cc5911cf92946247848d07ea41023bfc4d70efd292e2bd848581361212522c6b51c7128ee18883090cea1a62516c1d30b5a1b642ce857a9457074c0f94a2583fa06240e28d651d21288621a9094943f344c13a8d269437144419f4a178a7e164c7254a0b94162bfc121824f1961282e5a48cfd046a33a23e7cb0314161f3c656824716151be61d586f9142b141c0f24a13841e0a4483a4383870615ea507d083053d282e5818b1f198608d46774a05832a0d024b3c09312cd277e3548fe693a3035c221848a938712cc71249ad8b2613ca4bdc4ef07c51fde6d086f28cd717ac30e455f8abe0a144d6455f92f6284a09ec66b027a22442af87f7142626b61488a688fef04f4448855f0fee25ee1458a1e8fef04f414288908abf1fdc09e88910cd6157a4b7c935126222142a888f08fef04f4448866b12de086c0198037005a1fdc4f4828912f5232e46589c3141d232e13d8281143d19ae33583a5217d19ae33585a90b5a232c4d680e9023227d2465c8cb216119ae33588cb0cba27444ef84770cce2a9c1408a4a93bf16a445b49d1919642c454c497f8c0a17bc7e3496192c209b2465c97f119604f4448897f0ada15ac158812302521e0c4cb838f05ea0bec3fb499784d209ac005896092ff16ac2d385ad12fe0ee41dd90e7132e430c86e499792fe04f44488df521c2048c3c1497f827a27446fa89c911211e0e3c1897f0522)) (q (ReplayFast.packedGroup 6 0x1a042c484d51b0e1f1c2738433077e18cc23546c9898e219c1fcca8f077e18cc23643b1868a1b1a041c1e52332425c04189310a6a3da431987d70f9a0ec448b83f91f3a23c21fcd19901063a648cc808303ca425c8b48f96876344e4430408383ca425c1d883f90762020c36443b183ca425c26383b1116616642a1816b1c9e13cc1df88bb0cfe14e47b485838fae185c3d287cd0a7213f435f83450a0644ea1d8ce1102d2160a041c1e5212e22ec0f285431d3e131c0c690850b060ec429c89f91ed21f5c3e680830c2e13f435f86a92291020e0f28e9f212e020a4fcc5990cfe392c7058633074222443d0c2af054d0ec674f83b08b07150c2cc84d71c220f3c03b902502c610a428d882d012a10fc8bc41e5916a07948cc858d155e133c38787a11f0622e4340858313f20f0489045838a5e1a047c185470b1a169403b81c91946202437686cd0b05328e03b86c30d7e0d143098e950a4640622c1c52f0d0213547c185a511ee3c341a78183100e160c75849f9923a23ac0e48ca28f4307948cc8547099e17042b1870f0b1a2abc0c687a113f23ce41d88e99078238e485b9148a243185c7e04f3980ee3a540df834502963a647fc86a91d9f0e7c46e4e99873e235a4fcc18d0b1a07843608e1d06b60174038806b00ee052c0b089f90a723b3c74c83c10f82369430b85391f82140c205440987d212542044ecf8a7224d400a86a90c2e3ce435f8929101e12546d28ecea16f185c7bfc6a91f8127e62c685a503c2245c48e81c909aa14bc74c80150d9a1eec79c914a8f4307948cc8547031a133c2e085630e1e163455785a503c21a047c089350d8238741ad81c90d9a0174038806b00ee058448b80150a72185c79c8929086a125476787a113f21f2279cc9d121221484115833f0682386e15e83b89947169436690b6955f44840f2c1e51175160e1df87c507ce10a20f2c53503ca16948cc8aaf194623b449081830d5613543408a8f1ed21f4c3eb85830f8a1f341fe8912994714d47b48ca30b071f546c387d301d607242c1853500ee15247bf9195018e052c0f18e99030623c2651c5351ed21f5c3e6858311721a0479c8f0d11d52abe8cc853503ca0634557892103921a041cf8f690736234c3e987d711fe0d6c07587cd057a3a5470d89130c2e1afa557c18d0b0614d48c9869d1f023da4504839b0faa1c4c6c386b5155e133403b8549193606fc717849702963a644944aaf955e4504651917f1935464e0c6835b1d2a0e6c8b48aaf92062abc47e4f978736240a700cf1d00291b262fc85351ed21f4c3eb80eb0f9a380436441e583ca3b1e1cf889c9c0307241af8e0100ee3a547cb8f7e9c0336543418fb7230a23aa6cac8d11f3a2332364c85310a21a0c7db43f9873e23621d8c39f11a1020e2a1818d09ae07842d586b50a4e1b248a083b11f661974328864d010638041fc8d9502711b261cd839f119d07962fc86c923263b1c0f28712a26312ec4e84ec7869e23ca0f2c5f90d92464c1a281c90a6a3da43e980eb0f6244c48cc854302d60704763919502f645140f283a51f6618fc328834f11da11e447751998bf22132898c34f07362392364c8bb0bf2464c0e485351ed21f4c3eb80eb0f9a1b240c186ab03c61b1c0639131232f185c45951319efe01dc42646c98a6a3da43eb87a50f9a17e442988ed0a8605ac8ca88eb0942185c36486c70cfe140c89884f6a32b1f4c07581c900ee3dfc0df8f97818e3e5a8c9ce9f10992c3e5878ece8e8b00c40b845f98bf222f23a1c58f03921d0c3a280eb0ea2078c0ef80c7014602a409b9191855e22428c7c39b11fd0cee36686a906754586289851122c1462e340858909aa3ac436183bf100e11a421987c8a2c30cf415e889c8efb16642bd4761887e10ec07645f98bf2133c6da835902fa296445c45f9917622f40e487490bf218cc0be87d301d6078c06387d71c8214f4263813300ba0d640d14633816e21822fcc5af033222d43b085351ed21f4c07587d71c820d640e4817d03c6031c07781a30e26017437a83a111220abc62f8139055a198432d877d18fe31f464087cb0c6617e28abc39b1155402e266842e8ec321341a287610a6a3da43eb8e410fa603ac0e4817d03c6031c0d1805d1eff133409c82af10c30e84448480b886a3dfa3b0c3450a6a0d9c3b0814b2016218c43081c90942202c051853522ad1d868c588b30ec20d928abcf690fae39043e980eb068a464c4264761868a160c29a82bd231e12842d987d30fae03ac71d87cd0f4a1d848b091910cfe455a8b0c1c90c2e1b1c283850303c645842065193839205f40d181e322c3017406391608ec30e941d887611e5221aa8b0c131055e4584448519187420c3c1c5918d853222428c5d18b0b060e6c8c6518f8e8e218a8c6c74710b1462e1cd88fca2f745ec408518990461f3435f5187a2722242510c2af027604c425d80c7144224a28c2c35522ad460e1ad91819d2206f28bfc4a1122d45f679487bd21dd45ee7249158a2f313041e7846a912f015444b51778d1e38ca805c583201545d602480149c6f14bc71b4f9d8a723e728b9c4c7027545c6297916f8d023c328b6c0a707822032893c1c91019243e2a39154921b2434893890e9e8b07547a244c5898a36d24b0c03301260a644b04db39b66079a8b5c4c708d945a670a8712a2cf) (ReplayFast.packedGroup 6 0x2cfc670823519f118ce1d581e5212e22ec1d587430c66020c0f284fb00e239bc1fd859d098e258c23683e30d261c2c4904963815e1c2c89b8e191d211d0e1d581e5212e22ec31980830756079473784fb07f616740f084c70e161d0c099846d08de10ec21f80ed1b4624866b991368e8718cc04183ab03ca1c2c7c184fb0a7216740518585226e1d842da8d7302961f5c33f8fb5037918ce1d581e5212e22ec1d58743010613ec29c81e500e21674263892108de15dc21f86331d2206d478c492186b6028c05b80af0ec2052c8c182bf0612258c186474387560d6c0de814b010613ec29c81e50b3a425c0f0870b0e86028c45d87618b0a360485a4743898e04cc23787430ec113ae7df84ea8e870d6c7c8818d00a60d0470d8a1a89f70eac45984fb0106079426390970e1622ec7c183ab0a9201dc04181e50b3a14d42c291370b6a35cc3eb867f0f9a1b0c35f83450c263c3c74a44fb89f60eac0f288b30e86446405b91388e870eac2a4818d00ee06fc0a586c103ca425c04188d911ae14d42bf8d590faa361c27584e90cfe0efc54d46338d823874038806b02c2005421f80af08dd13ee1d58543010639bc0f284c709f618cc03b83cf0852148c8a6463381060eac0f284fb0e16425c48c891d0aa223aa27dc3ab010639bc0c684fb068a3a548a344fb87560794041859d098e0634842870b0c661aa484b84fb0c2640b448c85350b0a3bb42da88fd0fae1b643e68e851d4d13ee1d581e501061674263818d210a150c27d83ab03ca020c2ce84c7031a421438586330d52425c48c8535144118ce2a1891d09f701dc1e78f1d085211a421f882c83cb079404187111175103e28c818b1cd10ec61f9852683cb18cc2d781e509f60eac1d8840f124206760ce8d58881f0eac2d784fb03ca18cc1d890a71171101e30b8742876314d446988d70942160479683c10b66052c3eb87cd0f4a185c20383b1081d18ce29a80830c662abc476870b1962249a557c6330756020c2cd85af03ca13ec29a84a10b0216cc3eb87cd0a860fec6ca91850cfe392c7278e0b00720f842e78d531ff918ce04185af03ca13ec29a870b0c66249c46986a90c2e0d54510c58520c918ce1d585af03ca020c2cd818d09f61c2c51085350b0212842d987d70f9a185c3a185030c65288629a8581094216cc3eb87cd0106166c1d588dd0d52185c3638633068a0f9c1f4881f22622352319c535094216042d987d70f4a150c7c48faf0819079645d863309f628841d584fb155e079403b84cd0a920d7c76581c50a463a3401c8428955f079427d8aae9c73237465888cc955f0eac26680830b36328c03b8f1d09ae15241af81c50a3e062c89b86d91c7107961d585490a6a13ec0c68aaf11a616142da87d50ea20792557c581075601dc2a4818d037e052c29a85b50faa1d4485a80a30152461a510c535123a28845578cb111d52886354891311a214d41d5808300e2451c51086a91226160429a859b0a86405a557c9132292245c46886850b0214d41d58aaf068a06f40a58f32a2930eac0c686a91226160429a80830b36150c8429147202f3bb42da88fd0fae1b643e686c30cfe44741f08e4aa01b2274766c3971155288648b815d201913ee45d8633229222d41d580831cde2884038806b00ba14e425085810b661f5c3d281c91d9a0f0449a8cb109f53b3629c8617081d13ee29c85b30fae1e9449a88f10d52405c30b8903081a1cb476684fa944322d429c84a10b0216cc3eb87cd1f3a14e42c084a10b661f5c3e687d50ea21f4c3d883ab010639bc5108f2d029606f41a2835b1f06185c3634a2191e20d6c0de814b216a028c0548a2111213e462888f908763017428183b10379452e1e088b8a29322ec3198535229232c445f5149875622cc03b85490d82229289bc5350b0a16d43e980eb226e32c47c58908a26f23dc77688e49fe30e644484f09830e05840df4eb5877e052c2744743a26e1b1a1d5c84d01061c441d588ba89c7055c27543ab9fe218cc29e808309c616743a18f0911b224e41ab81550d5243941d5867f1ae51d0e319817d09c6020c34a8e4d22923ad43a185850e8d452634a8e62a2330e7444844e381061c44271884ca15b02540614f0982fa3fbc44e44e382fa18cc27183fb1e12163c3a390ad12711d0e88c890489c714f42718ff11246246449884cd06b2055c3a14ff186b23fc2271c0830c6614f41ac91491246246426687430296055427188d88e8705f43a18edaa2931d243eb87cd0106166c29e817d1b1220640a588b30a82138c72788dd0cfe3f3a1d5c17d039220641d58d6aa283055c796513b889639ca7f8c17d1fe222e285bc3971209409672784f90a8237b275ac91d1d6a23f2784c92712263c24431501986b20d544284f45892e24ba79cc1451d3300dc0bb497b807225ea731c59d1ae51fb63c887ec9cbb13cc7718e4e90bf00dc10b485d90be217271cc0150e5a02542bd809b026538660b08f44994715240b4803c955f1aa470c49f98cfe2002364c68b1f3518ce38580828bf31a5475343f98b361a546b94083810622f20f2c077037e052c85a839d0146461a041c1e501060fe42fc909711750fe626383f88bf3020c29781e50bf2169426381c90d92165472e870f10d61b34354839b073e462c42c83450c6620847318f2910a60e948b046338a5e)))) (q (q (q (ReplayFast.packedGroup 6 0x162c0ab81dea39f163c0538d7ea39b166c2bd51cb83a606240fe81f4a39306240fe8a2a881712642054f318a721a04798474f9aaa1d3a8e3c61715cd3dd62ce8f749bf317cc1c582fd1bf13ffe0c48ffea20717cc8814d0d83a61b7c1d983909957343465582430e853436107824f0e852c5e6868403162d336e2018cdaa00f166480347978f2e16d28e2c4d905a5470e0c481f2a383026c07351bf96d603c456f48a38baa0b521d3c8ab10e60e9c452437b86f60c74451440f830e103a73bc6a91ced44460e881f298033004178911099930bbc66451bd85c233528ddc06f00ea46e600a90bd8e5a42f27a7c4a307823d3a8dbc64b1f553c460fe8f10919307bc4644e099c1243fa8dac18903fe28aa8d9c3a51e9546c60bb81c2a35f185c24d90049b0b36142eb4fff83fe151c7ff908903e9362e0c5806f1b1506860bf83510341160e29983e90b0546b66ce8e5ca357164c6ce90fca35302c405c8014a087125c82d90430fa5264e80e86b5214a0d0a425c4d90ade15c44c9482b905601a4031884a905720ac43651a78c4609826ffc44d08020f224facdeb1bfd12a623b84a893e727d44f985269c130cb470451a5852237028d1c36b06e231428d0c62304c5467e116822f00ae149a8cecdc50421466e20f9184906703ec23b88329e4b3c941dd5199923212744955195801e002c03e4ccd999a2fc45f5823117d9333666681db16c933360ed8b6b04622d9a60acccd05da0bbc16e8c14999b465416f82f1199946565ff82e11809464e07a8b6aa0eb003c005807896fb41d4149828116f919e63388679061d462e82b90930851461e0ca901d0af207ea8c2c5ed0c39460e2a4882d002a01bc214517f809240ea6adc1cf03e535563d880eb0392102a25cc4b91ab51cfe0c581fd01b207ca390c27d1aa9057e09f84e50cda057c3908688879b057c39f83cc9aa70bfc6a951798022004c07350058a6a40128b4ce0b043a17bc21650fb8a6a3cda083d06320de041a853d0a721f542260e281c1009200ac8445161805a45762f7821ca2a7136c26b81769fcf150c0b48fe6a2070c1c881514d836e01e28a4c09904e1451e7568800970f002c0734b7f970e2dfa36ec06709460012359c6b30dba064c0fd48178a86205a01ec541007934b6316826e99ab335466682e51a59335616c82dd19a927e60a589f8a273122424683f501c544de6dc800f045544c618190b8a23332ec668823d194d43ee6118c2704a630ba5c3c28505220a3c5d14b7f970e0a2c1498b7e970f33141448b86a14f429c124824518f9429e633824d18bd3f0e3068fc2a0cb18b413550638b0212942db50438b4216047d45035828605ba816c4bf07a611a280ec6b50e11356e06e8d5b0402158c2b3848b202f148c0f94fff831207fc0fc4fe1801a002416885d3045d3f761408dfe9fb30df46b64c0198320bbc6004fbf82fa3fba7dac5850ff13a4e749830c9ab708046ad44858aee12127d7c52b1ffd386e0ea8e1a9b2b14ac6ca4f9b8d623e6a4a0c535128133662968cd89cfb043473e4e258a9238927c8c62f21f51d761a8875c8ea7162c3a94f8d89ae418a732c5391cc9154e24e85529eef063c8214db18a5e36c27a7c52d1e9d067e298819e8e2b10f431846a185fa19d435046f981921c520e6c1cd1c7603ac36886f89e1f10ec36c84af1e1e35c437985f10c653d0e04c915c97bf12fc23746fb81d638ec37d86fd0ab6285222ec2c908b92d565aa80fd17bd3cce0318f429e1f1b8c3258ef98b5210ec25791530d45368e29a8da29d4f181c35c4ea38c363a8a05fc033017d3a8e30c85d69d273f741844e85907a39fe24f89149cd7129c24d88409cd312fc2344e3989b21a7a70dc2c71dc9103630b80671d82103449683e703c9369e0378d8c9b4715fc81a473f8e7e1e726cac57f09cd360625f8668955f10ec7f04a9b8b523a8a510c3db09e5286e7088e4d029640724b1c52100b51d86033840c895710ec2558faa8c6716a484884fb8bae3644735440b886a101e0688f8c83cb10ec2578fd883c712bc35141a787e61fca041c0830756079484b84fb0c66078c02e840711b2185c1aa87610816069c0d989631435102e84b83550c2e102c50dc9310fef1a147628e9309f9102e84b86170b3a150c72884f30cfe0efc20583e9125610ec4904761816e4462203c3ab03c61d8420387f68ec31d8431984fb03ca020c05b8891073a14e43858e388ec31d8420383ab03c61fde27d83fb01060794038859d098e248423685750fed1d8627d85390146286c0a587609437079405b8891015e0eac0c681e300d601c4319839d0732233c748872d0a0f0b1c0a444078756078c31984fb0a72020c0f28a1b06be101c28381a712c5101e510814b080d288605785430382061c7484a1b8756078c27d8539010607940c68507029606cc2038963924210fc40f450781060eac0f285430b3a3944279867f077e141a490c59d1cfd160e24d8f772115102e29c84fd1b4e102a283c3ab09f614e42c285830b69078e1d581e5212e078c45d440781461d820f1c08303ca131c31984fb0a7216740e485850b6a1f4c3eb80eb0f621f34490813308de031c219843b03c64254283840711a924862c284fb0a7216d43eb87cd0c6607941d58083014602dc3b088910e16052c1ce81bd11ba0d1430b8ef88e87) (ReplayFast.packedGroup 6 0x44240e181770bae36ce10a830a8e0b07bc08c82090e2207bc08c88c90cc6081410485bf1bba01441d280c70e0a079e6d9844703ce47d26d9c2a9123a222c42381c9014e128c6d9470583de04647ef88c90cc6081410485bf1bba36842dd83a5018e4792028c11903de08242df85bb040a151c4648705153a01428f2c70f1ae223140f388809bbb152432e91e4953b16a42b78ddc904f114c54e47018912025c8de405182321c1c04b88c90e0246f4383811903de16fc244856f00a11d7e2288aa083cf22f479488270ebe079a8fac88b1112221444085a31e521b348be882103b21bb28f2cfab1c5a110c88451d98ac612228dec5a90a2a120c2bd51b78132038a77ac7cd1c823bd28d5c4a316712ea65d58ba9175d469648d83c112654026493892512260d548044ba9889a2ea28a6c0110026038a028c0510886038a664d1bd1991014602880550b7a4532602c5eb0d3d300660082e705ca0ba4602514d8b521c142934383870a0e0a3dcc045229912a66ff84011bb61ee4254514d810e034a4b5c6b112d544f60a281709e773cec5ce4fcd83a63f32899c68115092d062018b40a04f14dc0be8f369e1f16747874cf38b1233ca2c3c52b204d068629e81a0872b161c1ca45318a624762894c53f235537fe2f08dfea23304a48a647218bc61c8213cc279234d22a617188a8a21b043488644e38a62138a7cdc2ed23493e2622091b68d931b8436444858ade121279ec02d22613ac614d8952813f027c8994e819c1a17441794e698dbe44f26dbc5391f1135be2ce8db689d714bc2754d1d8b1a3cf2679c52f1d611fbe05b87a08f33167473446c98d621b2237bc593225111fe37b8e8108fd041e25281068bbb06248428f1286f31b847cd42638c4602243cc879f1bd61fbc131839b0c75051e2ee845306f2051a677c0370602085a656ccd10486329a58fc23b047247d2510c59914412c6e58d8b1f1ade094c1288b0a963f2c6c5828ced04aa33ca58dcb1f163608ec11e8b2a96372c7c58d82431a392c7e11c8241047e2c7a652cca5240a446411c82411985329665291e5048a09346774ca5994e32941298caca40b08c411b9204a44f325c2298c8e8f031e04156522591121a0444250439ce2149472a4501892e10d42809042a44702dc26392150cd2423409a5221935a0c1450b4efd868a3bf2817ce4b060e13ca813c157204d155e2ab902e83cf07240f3521f811a31a290ec6d10752207290dc1fd03123a5290cc69502dd485e1e091cea42b131c05b846ca427150c2cd84f2a42312fc80351ed899e08046da5187935a299450b4cd5876a461a5bed1a318e1284e5098b7c9993335466482e919a947ae2a184f2a3af14d48eb4ec3a3d647b2399c5710ad6149a039c0730275034606887331d85483e2cd8e4aa41b049406047958f2a1dea069c62101a51a862f986a0a0bb0a543f84ee181e62ae25c3cadd06e22b8223dc009170d10261f483c1086a1024770847a8f5f1ebc22b480d82ae203277fc063109f019c4274e5982fe0d4477f8e5920b93a760b58e9c9c7b1b447a58e3d20b9482e1cc88948d5b14dc35652098bfa1f9281bd0370439481e016807e9ca707cc2bb8e5287a710bc21583d3105948161198d1ca3b71a348ed52038aee11a2900c367214a0d028ffc6b105920cf27e5c4991f95116e3d4845a9f8706241db81f48aab154c28485551f911d3e0e4874f1d491e8e7f1887083bb07747e143958a5a0f0424a83e90f45071e0e38394a3fb023c89c409b813644228fdc443091947e62ce8d709aa719d46a951f79886093460f51f596362c141188af29d073a0c6374f6f80563dba8f9c08f1aa14796679824919d93d3e60f824918853cce1238c1e9b470ca43b2403980720f7a6b5c53702fe3cca62dc4b31f55314e2e9861c97df019c5f7415982b2368a5f7c5871e9d07c60e48d6a812f07c404b87ffa27203a2398c48b0ca50f36293832f2091034e2fe847701a6191c3ca873082bf13942f0813f02be18d41e646898a86392a046c28123d609cc610868907f61ffc6298c5b189e2da4019828b1896023410b830117dd316e8f58c2123ca316c1398b6912a61aec62b408d92a6315c012808ca3cb09cc2f9821b00662da23ffd1eb18421e761398dc68d1347ac61082730d12315c4a98b688d13479456e91eb184209cc3448037042e0c0412b8c4e8d13479456e91eb184209cc6e38c530806006c8f98bef16d202366e38c530bc200cc866821718b60b5c27287ff0f3a023437586890d7619b462782f5189947968f291f38516312a8f2d1eb184209cc0168b69023e47928f8c04b035601e28f7c00f017547968ca80ba862b0c546ea48a9827e22a256ac08f15a92da68f28b6905022dd28f6cc21050230c28f5c29104f631628f4c1b306cd479e07f8848a3cb0a4c13f8c58a3c709cc060437789ca009433682e306ed478610180829c47055c711482582d620023aec17f0eb91ede53485791ee1155e106820903123d522a7cf2b0a4d11fe1f4849d08fd153629a849b0a9a42543d887b70fa620942d9854f1e95153629a86a90aae153440e4f158a5e1a043548f14a3bf299c8eec6eb14d9476e36a8e32a3b3055c27443ab840e0eaa8ebc681204d42fe2c88155217d138e2c584e2a3ab055c29887529f97029c6aa87331f95474e00780bca3a3)) (q (ReplayFast.packedGroup 6 0x295410a869890930a740508a3d04162834527828b11c22904448821511322124488c6550c0a212a2edc0a1147a136c129823904a229345118957009a1ee47a489a30bb62112470c8e10416283414e85610ae20c0c37989c509ae24cc0ab8ac910d1238652780a1147a0a2c14e820b141a0bd451f85710ae60e4c18185610de622544888a43042a255c4708a4d0476288c3028da3109524461b5890691c3255c05082551479237e08990de9193028451e89830512227e1518890853b136c26c85710ae60a741c982d107220c8419888999446028451e8239148120ae26b84db0a32142c8d8429d89b2136c1698a3f1056260c14e89570416283401980a1147a457412a8a4c8e8b135c28a850b085a10bc2318f94853b082c50691610e8a0a7452080a1147a21261298a4c853b293c1058a0d0ae2135c2b08f3d053a382c52a86f3138a291c37584e511c520ae1058a0d119211ae26b84db1d3102861058a0d0ae615c426c84db014211ac17a82d305a21dae190839088d702841058a0d08d60a6c4c1876b060223223b5c20b141a11ac51f8745149e0a6c4c1856f0ac2382c5238471113d1d161058a0d05be0b844e2910314a902861058a0d148202844ab823f04ae288c52686050bde34ba235c20b141a11ac53289c5219a2c02235ca5508d61c161058a0d006e2954677821b148217bc382446b841628344e2846b149a254c580446b938a082c50687451482371c52384e50142255c00c84d70a2a142c3098403085a226423581990ed6260c0198217149e0b5c17a815f147d1dae26b88990ade158405180a908e224f2235c5150a160284309842d12ae291c201856f09ae158441589e5024604bc4c18a4908d6113c49e47458142255c1058a0d047e095c511897f149902860508745138a1ee458047458142012408a871d13c902863b58a41041628343a2910314aa028443a87058d762932050c20b141a1d148818a550ed6290401685730ae215bc26b84db0ac20a6c05086f3149e005417486eb009a1c145118a4f130629041058a0d0ade145c28c8561148e11c422988e105f60cfc51f831711f51d161058a0d138a1d143b58a41041628343f888750be6293435d8a548ed7082c506802d0ae615c426b85612262295414e89c50ed629e46e382f5148e293c379839309ca1bac90589108ed7082c506829d138a1d1614d8b008e0b3e543a0841b08dd0a7601684d709b60c040d981748417279414e8745149a1dac10582371445082e4248129153a29040db80810e8a15cc28a85190a162e3c0178427099243ac105832903f50a7646f89e5153a290442481b7041e1c1414e80490e8a142c83a80811386039a46fca9d14822124024802f17121dae3a28a4d049228f214ec115021a0a723a2c7450ed627123a2c84900561d123b5c8df10922a74520876b1492108c56480808ed71c14107829f0e0a09cc42484d7211a291c01385e905da08443b58727148e09cc527844d21ee196452948df999e237c4244ccf90921c1410782a102522792424c56f0a2a1584285895719a233945248ceb134603e46838ccf0bda293c2348a47085211342008848999f33444ab8235144618146678a3d1a5f19644254d078e0a333c1578a3c99d7255c6688de9046a288a672ccd1199e199451e4cd1949a093c4ab4ccf848e255a602c5610de52e3e26d804d002a15cc2b7898b00f204540504b89a23227925a6c32921d51c1638288909663136426b8c049603076c4c14ac9836e279254eca9d048a28f22edc0ef01e603dc07d898312ae2924014804d0bb52a76331824d14992566018915291bf04744f248c983b627123a2c74513c91ee601484db011e45d23a2c4d709b606b40b84705852209ec527470189ae136c3a2469b938e066c4ac450d8a1614321c0c0f9070112a607a87b888a316642374381889a12a2175c2eb05260a045c742eb974609fc6834051823201440f3c2730561025e6f691031c9501460f7805107760464102818d119208241dc81e71f8e135c33185bf1bba16ec2a38fdf0cba1c4417583811e2e3b8c87e81af02d61a6c04b8a9d0ce240e40d68451073e234c46888370e02128c382470197521c0469784531a691146492891b11b6185c1aa8d38812f0e042d48097070618cc2f982a511210e067ef808f227210ec05e42eb823207bc10487110cba01441dd8205031a23240f38fc70cc616fc6ee85bb1002285c40b81ad035e0bac0479057087644e2175cf171fbe0f846f685d905d60e0455f8b81049e2eb21c0c38108a2333c5798cd10e02101446f4381966234ec69b8381080a479a228cac9165a2ca459584510c2e237a564cac90e0203fc41f4ac9849e34ca175cb0115922d3438282eb003e08443b587270d76092c5a3845121ee2d225a6c6bb04962b12564cb890e0a2b24228824b16992e2641f870517122b261258ac8971303fc1268b4a960334f435d8b011712339467580ff080a11444244d3d970a338457d8ce701fe114441f47059c1a32ac3a1824d15f11c0622890c287032ec469e84511a6d079e0f7805107760ee408c88c90cc6081410485bf1bba16ec2a383a5018e1c14388865d07020cac1ad8a9d2272023c23781e72012234a1c0c65d031a0ac48f28a9d21221c047068381067d479632e8379031a45347ef85210d6e0ccc7ad84890886) (ReplayFast.packedGroup 6 0x37741a386630d5a037425d84b9026a223432a8aaf091a3aec3f985630a1e0fcc3358367209605cc600834c911b00cc8ae46ad825204748b0838596fe0d761538890868f0d4c6ee84bb0972223415790870c9637047059215068e35b4151811d0166444c7a4842b02de40ac2b190251d9a0d3642888d311b223448a088d6868f37741a9888d210e192c6e08e0b242a194415780dd097612e472b8dc9069a0474626802d0546411400a90b9074a3f641c2902b0ac64094379834711b6233442888d90d5a23721a3c35d1812253c1a38c07047a305a6e0c2af01ba12ec1538a0f023a395c6e4834c911b037425d888d0ca21c2c81f83b31c9e2242446c0dd09763704094811d14f219a45bf864f1c0632941ae8e571119370625d8e6d02463704334864f045641ac3e74e6d81ba12ec25c81350cba12342b185751fa62244509906d2155393e1ce8cfd919e0e6c46d435381ba12ec6d38cfd0cba0d4a67ec4bb19f9377606e81fd031207cc25d85771a0e377481580149c970a7c65988909bbb01c4842813320c23af21a9c139005204da1a6c0dd026a02cc7a48f7722350d1e1a68353068e214a1a6c8cd069a21426e4c765045a1fca6e0d02b087634ea3cbc5370f2d369e06e84bb091a1fcc2bb901699fb037400a8f7719fa40aa6d1c567072535f62a181b3235934f633886b898a7173c6294d3b8012003c0614d398a1e14443084cb98db20e4a659cd39196609d41458cb8996733141408cb29a730a141488fa486c70b141b1472985861ca269bc6d920c934d60498d349a331224605cd691fa6122a346d001043519f636c82c50d1a19e433e485d90ba216a604cd191812302a68ccd1918130b9c16c8c08972f15d48488efa85d70bac13a828b05122e5a69ac0290185223e26b91cc911b223c1cb888c9a0f12ec2454ce58a86339262cc08d18b133be1348a6b19d702740f94ce58b36399c3d1920e89f3166c27c4cd1a0221872667c25119a5320e009800d017531de2cd803c989b06b4015816e986b17cc7e84bf38a32145c19e4beb8552040c07b8b54971f327464983ff192d2e262e58f5096fb2df48fb8c3c96fb2df463e8233185d2df611b8241184d2c061d18dc923412b263db90a503f12a763068e0295132a7416c8a8905ca0ba4612910318ed2a766378e8305be0b845fa910319052a2663782e717e5037e06f8d7c94ab295461382ed17e9295617282e717d5294e52982ef05d2309a529cc8305ca30d2527c5351f6d293601b8dbb0b9e0872454cb7d23460db4626431f8b3635ca0a6c18b1b4d0106162867c800f1aac70b8351151a05345448041000e1e1c4548243063d138e6c384e288a3485405b84c70fde0a8c3a08f9108a1292638583b8948f070c0de81890411290e1368fd304d6075c2bd45038d4a140c7914a419d5a384251fc3b31f9928f617e90b88043178401083c8944702640734a15942a03ec0818aca942b2b7c07c8bce941b319457280fd16e1197e32c865f085d279632e870893b3167423749cf822240ea4e2c599153526fe9138b7093471a5c72749839f72002481d45538aa63f224bfc0091ed9255e05b846e929f05740aa88649137002c7a941dd831a07741a14827904e0e6c44d48e18c1a0d0a450c8a1199122be2fa87411e36175a44dc6df11360e7c41346838a6a1a0c8bd8fb6914306bc60a4895802200340e0910b037917b62f685eb1c95209e41386d30dbe0e5c4574877801a01f2413c6d311411dd674881be8ed314fc3ba475f80a64122397c03722b91c6626d91c48e0b285479346998d32209c55246bd8bc6467431c45e98bc6426c6e045e786b6070a2edc5d11c190a1e1438aaa88e7275c55a84e515410a1e55a86bb1515007600e82310bb6007411c893d0512007411e847305ea0c0c14381db13a90a1e0518087050e10660ed89d6850f076c4ec89d31396276c2fe86210bc209dc33686bc803b00742f342778c42114c31c42118dd62ac2043c56f09ae15847ca8741083211ba00ec1db08e60b5c4ec801d041e021c30289d504a6273438283031396276c336828913ae02ae3758718810f0b5c13b80a1003a083c2b884d90ac2380c4a7825104aa273438289d50606272c2f789db0bae0a244eb86f30dd622541338877115e0dac4e7401d89ae00744df82870492091c4ea894f1bd242344ce89d3010e03cc2f482110ed21cbc3af80aa88e711cc0ed89bf0462091c4e090d3129d232600582709133182c89b447384ee028431588e1113211cc4648da30bcd232623982f504ee028431588e10ae615c41c788c90c56136430585d7042a41a2239c473127b076c4e648e189b217fc424c5ef0bad11ce239834504ee028431584d91092182c2eb82150be61d947369068909311cc13b80a10c56136447085d70bde2122470c5ff1193179c44cc1db047a2752424c23904a628c2239c2a901460a9c239475f93ae114c4e94473868a09dc050862b05520c241889069057a11cc65284d91fa91c164df82f51399007600f801d137d1a66227875e8bcf076c4e045db83b626fa14ec5e7042109de051825b04ee0aa444f420b8eee1e1445440a1841628342b88561053a23240508307060229545208699149e1bcc37585da8d33082c506829d01420c1c38240a190921b941058a0d053a028451e84d909ae293c14586eb1122))) (q (q (ReplayFast.packedGroup 6 0x60c35585550f6943164938f4d11fd1026499891b125a1024492404f809e366a2c6c5890b193aa68629212895b18fc75484ac9f533ea43dd524586ae2352921c199127d49060e4887ca47f2b7c633824f184539b65718e6d16d921e64378878a47b20d43428836a2a312f48a8523b8e2222f26b3c43f01623f52458c8b10392359a914cadf18c6100c633520b993631b40818aea8b1b16344614ab781f6040455b4b5181fe2d42687c48f091a143c2b185c084fb352466e827d1a1d45fe1fd861c882b0cb420a4d5b92460ab615684a1092e2452495c499094a24aa48cc10d22fd10c62188f2524520eda1d6c3ad110d1fa60c78d5a859b003416642ad92321254495428d8a32070a13bc5e1051a03cc13b87e9055940e6338903885330a642e24d61a26200ec181910324151e563ca8d60a3df00248f7426d84e609b24b1c52512c548e604982991fd948de14d8fec9b1f012c6c75235805a42e205dc273017548ce4228067123540062b392028433086410b85cd20011c962b28724a463253c4284fa38ace3e8a83bc2091d85373e08f80291c55153e2a78dce859f41dc167522f82463b0a916c43b2139273e02989ce9be3089c114800f1be1025e29f80968cef19dc35c48c9a17223246e2522b801e002c03f522984ca3caa135c27304d5153e2d6854ea44f3cac0fd52238bfe17bc30e4731a17618ac7c8873092e700b44b95213832e0cfa905d07b24260d9a1e6c04d005204841e6520987f60f82902c0ef01c548063158fe4a3ef00d456a4fe5852e3f928fac2991c1d47c60db820c882b0cbc29343cda3e201f420a84210799479e4918931078224621d6c939075a23ca8f2c02921bd213e31691489053213c4144b6f886a101a2e3cf910b8d2d665ac8b6f09ca2de2783c58f0b2224923e3c0831111147628e88808f67151c78344078b4a1f1c3ac87b3080d3c1e0c48f06a1e709cc6b986f31a5a32ca81ac16f206a43ca8e9ca431425428685087fc8f47150c73387a30d1141860a290609c2328847085089a11207e28b1c2af016e458a8b6c4d722d94736031806910793e266c88f8891c312cc47090b09ec31aa47b0434b86963d828e2c0a711a5470652e85411e3644a28dfd2011cad402e03b900a9f1b058415f8e2083a307440fd415f804a057a700d0851c01030606085991f1946f67288deca2e70abc05b9172a3633e94738904303261944511485590aa0f0442b51a38b16163c4614771a4121dc2487c1ff121d46767cc842895930d6c564480b901626b2894cefb0bf13e267fd83909edf3dbc89445dd83fa17723a7c4990e9d191e2fe86469eef02bc7bb438180360e026aac10f1f71293624c8d548dc30bec526402188a60082020c6e1008114c62c585309bff006c6ff4a218a862882326c4b31f1112162b484848a3f193432485d681a70114069440f8a3e103a0a3c28d028d3fde15792228d8b0d443624cab80ba32aa798c4951e613b867fb91bf01ee3b828bdc5930a7e0a9c14f915b8126456a8bac6b711c145b604a915aa2cf074c2c9853f0b4e135c15e8195075e071c7aec6e122ed238629086b11eb9071e0e386b711c1179e0c685e6a257052c8958456a2a70b0c7104e1b82c6386a708c4bf1c22401a3bace210ee93dde2638de6902f07f40c48d65103e150c0b588170eea0be471045a98c96099c7bb43b18b521adc1d84e11887e38441e784bf02c6460a7a0c4351e811dd60c481fd1aca1dd28a0c3cf08d9071e6c881c70bad448e101912292af131c4ab5137845a1f3a7a0c4951e8128860b48a209b0b45e46af4d7f877e35fa4e8cd911b090d1e4e88346a25f00ec215452d87aa13da204c52d092a1022626d2150f3631327eac5951fa93ea62d08fa897e7356c1a346a38d460c2a19cc2bd1c8a0ce48768bf304ce18342eb50db84ce09942eb80150d6e436a6d9c6931b65446e0b38213061120c60548830a23303748e4510b8ffa0cfa87ec0b71ee93b460a58e1c8d473b4418444ad895a1a8a7ffc3b71e252b261da8ffe940b06341ad83b5140a07f456450d38ca23aea861c0270d79426e296916c93270ed44c9507f8b2a12b478b50538cba414a4c9c1951326395a829d04320a604641064a058d6a0ed450250539caa0ecc2928f54a097064c747445b8932116a822cc3918ce090c56f503f8052465405e4ceb9ada42ec675445f88be11942bd502f853e22341514dc5853e444c15147219b8a1c8280bc60d1c1940262b981f28d0f05743434fd98b22459a7eac4c308dd3f4632e82a69f9b16fc3344fc981b2016a7d2c3b30aad3dde22086309edb09547734f53a0a60a7a7a8c3ef0ca53c9e00491d288b7029c2c784351aaa116a083c0a7020d3c8e14b80c09d2b15d42bb838e9b4f19446d34e83898e0abc05b81fd1d2a04ec0d984c7055e48540fe8eab1d053a560c484c7242a02dc0fe8e949dbb0e844994e95855e3a54741ce83027604dc84690bb0cd13a0e3a082a09cdb03f462f4e4f805201ea6eec1fd1c61372605c907e9b83131c3344c4d8e821fba60bd12f0bad264e15e86df132530260578edc980f19fc73140978d5a025a5c2cc0705220a4c5c24c0797820a3c67348d9846e2c123f9c5c516fd1ab66f6902e812f3f8c04b90b920490d4e2a381ff031206fa1a6c0550a2a15ec8de91c0834f193c0d3434786a6) (ReplayFast.packedGroup 6 0x6246b2805d1d22073c0f980c707361c2c204434f91da0d3c24d41f7838e07f41a48da70a6e1b4429a83690b0a16bc0de834509360ab482d87d70f9a0e6c38591ad03ed126e48988ed0f6e247a1a4c5370da2071c0c481fd1aca0da428481cf1d220d240b38ffe8693071c1b486d10a1215dc7c1853503fa16140de8ebd068a1f2424d8f830b0a16bc1568ed70cfe14d482d836907363bdc1a481f68937244c476891f124e126c90e47c981ba341a3dbc6ab235d1b460e38a050da2052c45c839b02ce3e341ad818903fa35941b485af144a3c4c00a850f074a036439f85670aee15e468385370e8e1bcc33f8faf0f76361c71d87d5218a0ab47ed4747924a3cb448d4537838e0da47418ff0868f177429b8329068d1b5603b921b1d5615240c481fd1aca059c0b0835b0da91cde46a834b11dd1bfe2d987d51b0e1b8e762889c8dab0d1c29b46d1831207f46b2835b1f1a4602365c39711ba39d446646b3872e22722aac369072e33f22a0cf53054d14de00a882d1f9114260fe8fc28a0b037472943eb82ba2a621a4c7d30fae38ec3e68eef1f3a250a1a3c5ad018a402487f41c7868e21343a483490a6e071a1a4c5af02aa083471885548347135c4e241598c8217240c283eb0a1105561a381a302b2209c2c2834920320d8442681550e920e5c6c490230f2e1f5c0bd88e500ba39c40e983b320061acc7aa861302322c6a1a4c1a302b2209c0ca83b50d6a3dc48df8159068e21341cb90bf0e16241a0acc159068e213429b8749038f1f5c720834882b306540d185ad0b0a21343a487d30faa1ec46c3855503a6395c1d780c701ba22740aa85870db2071c4978fef02b23dac28289350cfe3ae444789270866393484a891c838f1b643a487d70f9a1f4c3d885370d96277c45c888f086642542cd86c909ae05542c288b31ed629742a0867f209a071a365d2451f9e39dc33f831f1251161e1cf88bc8aab3b341a3c1a31139063e25d85550a46063c1a3455581ba35945f9434986922292280cf9712650dbe47e839b12350a8e8c7892483ef0a8c47241a383ee068c3ec8e791099068e0fb85af0e0634340d1820d2361068e2d7870303ee414c4308d0d04ce099451f82c50dbe264c0e983b30d6621343a487d71c821f3429b858506ca0dbc280817f2486068c02e8b1b0c263b9a280c74711d63a8c6528b1b0426044c913436f87663c4c821821301663f420fbc1f711550a861b2830c83ef07dc385884d0e921f5c3e682a105461aac1a88e17151a19fc1b286e285470e6c47a41f78e060a842d783b70a020a8c106836f205222e434a85f91dee1b5436b81f705aa452445442a38e06218415085010e921f543a883b7039616142aa82af11721a542cd85f914d23bdc36b8a0f204a052c0ef80a30546213c0fd817b24862062280c2a10b0a214c3fc886a854322ac280870b0541140615081950b5a16bc42687490fae1b2c106836f11721a5477b81f5074a14048e08ef5123914062c28e3c86df1d243ea8d870ea21f4c0e585850b3e13542c3815723a214c433f80a3077e3dd4280836f11891b2e150884d10c206542d68585055e3db42aa88b90d2a166c2fc8a690dae283c81291c122520c0417d86b7067a0e9471e92528aab0abc3a487d51b0e1d443eb87d3039616142cf84d50b0e055c8e885310cfe0efc87e8501118a113c796845306b2247439b8797099a095469345018da21f2422588b486df3a9442342a19156072c42687490fa61ec43ea8537032a21842d78703076a0e6c1b782a1041a1edc32e8ceb1eda22a4160851e85430abc7b68a69124a0a84347851f1ee2335436580c701ba140449642a185420abc7b685550dfe38cc28f45559ee23354087855494d348541e7845085430abc150436f8396361c3a888610b5e167c45c815723a214c4051836f041a211471f8a690f6e3a942bb865b08de24921b7c3bf076a48544928453234a112c22784cd1ce60dbc6a242a1876a06546b287b71e2635b41504f599bda0a9a6c1c39b117921867ac884d0a6e1d243e987d70f161f3472091e5132628fc38582b310c223d43558d8315193d668f28f59109a1c0c73cc6d91cf217e445c4f59875e3d62929c747123939e63a487d71c8239e4452506f874241ba8f2c89121670e64455506f8732241a7b6c5cd042a283a371c7490fae39043e9878b0a6e408c3718d828b6316c4837900a820f029c2528535020e3db4082500b894a042a371c14b2165155642782a285c7150c2aa415f85c6057a04bc593012d16a637185a899cb15248054221855208821eec69107b9313608691e4963f39bc6724007800e0682228c2af08a1098e1418262898b1314626434d8a360d323b4c5930ed108861108b1ea383135c8e047af8a921eba1eec3dd09f1445629e83592229494605b84c71f4542260c490891de501ce15780b300e50a8610980b30541493e24f891ea49b194c33441d194d607441344073899a01ca74ec1891d3930366068d2509ca34aa3b1c52b0ec5492e2728c62a4933fac40952478a821ff2918c7070cd146b67ce891a9cf7129c2528912875707841d547c184a608e4621452d8a8214b21a5c6ab06951ed6469883710a239ec46847af86b606340b38075038515663e085590f5d0d5e26e8157246107c629e815506ae07c22aac1ad23590fa61f485390b4a)) (q (ReplayFast.packedGroup 6 0x3e940d182e30ca2395429081e51c3241643f187d70f9a1a9470a84a5094e39ec45c892500ea0c6a171c8b900d616bc0e387031e223e946868a2300d616bc0e387031e223e9402482ff0fc61f5c3e687d30f6214d468680991c2a38640d180c70dbe0ecc17185030fc61f7c39d87d70f4a1f3429a81c703123b0418d88f51236041c773854907690c6e8eb8e3702960d146c6914485ff01ac0e387030fc61f5c3e685351c2a068c24f88b905c723bc8b7892c834701ac0e387031e2220d41f588450a6a1f8c70a86810fae20e43e68f0c830b0bfc17c814c8303135c84a8f4108661df441f40cb819622fa0acc1a307ea3ba2065c6f5038e06242d6858500d6074c0c0854901960d1c20686d90b36297444784331c22056483184a5014e1f4c3ea831f0ea21eac3458457077e13cc0a58ea50ab6061485884b3138645d482f41859c76027c8d9839082b3071c0c080cb1c2222d2065c8b9038e06040658159030a35643ef873b0fae1f343ea8d870fa638ec035840d03121aa4762889d0fb2229408380c71d763d5431f8f2082b30b8c45a40cb917206146ac87d51b0e1eac3e98e3b0fae14ac26a840d05c601ac0e381890b3e22dc45a91cf0d523b141e283c7113a1f644528105018e032c7aa83a51e961bf42ad86cf1fe6053c0ac41058fbe1cec08242e380d622e46ac87d51b0e10343eb87cd0a563b1444e87d91cc622940fbc67f1e19061637a81f683031bd40358347030206141718e7b063614cc2c285b70fae1f343ea81c70a86135c0e981890b5a22d438180a706961b64737867f0d221a2c447889d08823edc2eb83b111490c6e2c28e7b0b6e1f5c3e687d5038e150c26b81d3031216b44898703014e0d2c36c8e6f0cfe1a44345888f11a2110429a85d71f6e0ec447542e389ae1bd421d8a2d0e0506161a381850b0a1d8c2da87d70f4a22cc45c8805116906160358181081a074c787418180d6074c1a380ef00e6103436c85ad0302223c21981c71cde16142db87d70f9a1f4c3d8818505c622cc44e8533212a0c7c063867f1cae3edc45242e38b5a06041a380ef00d601cc20686d90b36071c2a1916d0b5e13440e9888f086639bc2c285b70fae1f343ea87ab122a247c46a8533014e0c7c22b8b710cfe1aa41718fcf0d7e100c567418580d6074c1a380ef00e6103436c85ad0302223c21981c71cde16142db87d70f9a1f4c3d888b7116622742999095018e395c4528c071f6d06063b18585068e03bc03985b70faa1eac45c8181116e22cc90b88b4830313541a380ef00e610342c285b70fae1f343ea8d870fa601ac3548ec5116e22cc44e8e890fb2398c452867f030a06045498fcf09ce1afc0ad831b078618542a69013103a032c32086cf0b91103637a8702868f01ac37a81c7068e07da0acc64302b10d2e2a184f5241e052c1df8f6483ef071c0fb806b07d644641a543eb906a20dc91e8e348697071c1a58ddd06be486a1a5c34b106a20dc03983ea8697071c8e491cb1bba031c1d288b90e6e1534468834b11d507de0e3806b03ee071c0358703081a1b54417440d8b0a1f6445988b7211622943eb87cd1f3904162c288b7116a127c0538739020a3b7c12a9004881322cc00a8a21116a019c82343b58c26249425f83d2868f20bc0e9818903fa35946ee9085103e1cfc00a8e1906bd07de88c882e839f22e444e8687117901ae45581f70a6a1554035870b0b0a1b2a035c06b039e07dc2d681c71c220d1c2aa8a5d0b361f8c3ea87ab0ea2135c2a481cb0312161478d83b5014e3a941cb814b11c213cc6bf88d4876b0e5c46941f7876a01ae03586b2831f3c34476406b80d6360c38581f680d7360c29a81c7039e152403581cb031216141ad8f8d0f5e1c2c41787e30faa1f7c3a88d870e760e644488409116a029c2528ea50296179c0a6805d020a031c0c788128813161425f88b90812003c0a68eb52305102632284bf1c8e27620e7c6b3039e0ed60e383499cde360a0e7c8b9068e16143b185b50fae1e940e788051165073e0e788b4868f01ac41741cf8ec6073c38585850b6a1f5c3d2806b0736246c42284a70819073e0e781f7917e3ed445241cf8ec616142da87d51b0e22e40e3835b0736073c21d84af117a47e44ec83bf0e823e8489a84e8839f01ac2c285b5105e1f5c3d288b31d8222da0c7c3a51c7a22fa039ce6b1d0901ae0e3807300d63aac0b18077243606240fe90850a8635941a3406b80d60da40c783970e1633f20c7c1c700e607f4035818f0bba073c1b48585076e17741d281fd0312359440f83450a86135c29a85ad0b5e0c8419587750a4e06cc1f38e010e7e159c45a82ad0b661f4c3eb8e3b1e9a247430b8db6839f071c0fe806b00e606246b2881f0bba073c1da835e839f071c03981fd0bba06246b2881f0a860da41db83210eea06cc8b98ff080d7071c0c481fd00e642142a184d71aca16b474f816b1d3a06fc0359049039e39742b381f3022a04340fb8e211d2107de17a8ccc839f166440b4073838e07f40c481cf099a3aac90d850502960d140fb853706be0d2441383b50d6a3c4c4f280731d910d2645c8349113a1a1454c8b031e890d264698f61124d07de0e386d5039f14dc0e788b9038e07f40c788b50a6a16142d782ad0dfd073e29b8349039e052c38588b907361d1a0e7c1c7069214dc0fb81fd1b4e) (ReplayFast.packedGroup 6 0x36ec16982a703850cf60e3829f05610a9e1908d8483bb0a7c0c686b7054e0d0c26b85430762077428d85ad067a257c86c86cb13e50a9e14f81c705620ef419481c70d6e01cc0c6854309ae1c2c1e3852707ee0a9c3968ee907710a9e039818d09ae150c35b81c7077a0ca41e3852707ee1c2c220801503ae0ee4039818d09ae150c35b852707ee00540e38e6f0b3614142e58667088a0a9404a91a90dde0a9a222c1c70ba201cc0c685430b360a5c8a48f9113b207cc0d78e5c878f146c32e86630c210ef614f81c70d6e174c2e58073031a150c26b833f0c1a15b486782b108820abe86d8cb8853f39bc2cd8505038e150c26b86b70ba201cc14f84f51cba0ef437783c70a36166c26b82af14860fae5098890878f0634293856912410ef6091811f1d950a7e0b18e6f0b3614140e385d10b9601cc26b82af053e0f8444886890dde0ef43c18fe511950ef685691d2854f0f84344429f8d6e19743318f77002a089488f4267815e10fc4ec41c7831a150c26b81c7163e099c14f82a720223292153c18d09ae150c1de829f8d6e4282133c1c7163e1adc0c6854309ae099c306860506520c8c2b5856d071e436450c83c704922a52133c1c7163e099c2af889084cf071c58f86b700e606342a1859b09ae3c6c80885270c120fdc3e7807d1b8235f20e3c6b70ba6172c0c685431cde166c26b81c71ae613d434486f302c636ec2b587331e3618341fb8e5b067e46a488282a6838f174c0398e6f053e099c6b0844506460a9c6e280930a86135c0c683b10d6e174422e83eb1c36071a22ec2a70126150c26b818d07621adc6b68e1b08b911161538dc5012615b42a184d7031a0ec435b84450882117615381c70caa28ca0e3c0150a36184433081c7218e256a0e3c51b00b63a440db81c713f911162e8895f07d5099e14f85ab0b5a1adc2e985cb00e606347378267067a0ee46e28e1b21b5099e14f856b0ba2172c0398e6f088a0cc41f5826708b9111635b818d06820a7c73790e71b890a7e03984d70a86063435b852707ee174422282a7053e024c00a8e1b21051116737859b0a090f7603588ba82d305a407980fb175505a65f0810116a501ce26b8e6f0a8606342cd85371fc605a41ee86af1c12328c6688d9d00e61f3c333837399561d0c6e68af880e7124c26b8543031a002c510859b207a3f8c0b483dd09ea1a2c1b98445194614dc3578fe7001a39bc36781ff03fa3824039859b09ae2e5c8ba857b03a607ac88b407380e6356a367c59b031a3f9c36585430b3640f47f187a106e5111622285d70c5e0a92365c71104110dce0b483dd0b36328c26b818d0a861abc6688fe3207a39bc4488b85073a0dca359c24316f51abe2cd818d1fce169c2d6859b0a863f8c81e82090d5e1e0c44846af8b360abc28144458ba20ec422246858d0a0a441478b748d0b2d941498c308c8b487c13a8c588c87190c142829118d1190e611828b186119060468b8e8a6f150c29b461598be095457145dd81323f4c6cb857a814b029441845c996fe2d1465945c7879e12fc214418185fa06022adc7f31965153631086bc8a6f05a48a141d783ae099465c45338b321a22298cd870ea2474489d85308a1307247c38f0085cb304417282e705b22ffa282c5431c163f8c85c86888a073f8c81e82a689ef06348ff82bd1c8a38646d9911b21b513ce6788d3304862ca2268c5c704e1127e3a08468893736443968015071e0b2c7c4447d8a5e0ed2220c1630291103618881450615102625f914087d72324507403d8102237c38e803c878f298452f87fc878b090461c43c39aea407a1dac6a90d024624794434fa1ea0c2a166c2cd206d079691f81e515b20954617434b860240921a3cbed047a2fe219cc5451d190c7e5f88ad304762fb218dc229044e174c17fc01105a10b8e11e8ada84cf003c00590bc83cb48fc124824715cd06867c281a0839f2ff40ed8b78838f267c4f48833140d068e32d90af213a43420c7c05b0029060617d91bd09ed041e34786ae820b39141338265057a3d740828309061605b40b286971bf9041672282651c86084c10a81970671032e008887680d7032c38588bd00d63b1a03ac845073e20da035c1c700ea150c2d78e6f02d61c0c0358e191e223e9468680c70132041432880e11caa041c3f187df0e76102432687571d0e158c4d1410780ea01ac0e38e6f0e061b7c0828f110766385470c8543108a20e429a87e30fae0e843e68f9d1dce224441e861323763fd2082c075038e39bc38185af00d63c447d280c70fc606040c787d70f4a38540b585431d82041c0e380751cde1c0c0358f111c2216bc7d280c70fc61f4c3d886df076606040c7849f0a060412083c7e30fbe1cec3eb87cd0a6a16144758f0d020e19fc728834e831f01d40e38e6f0e0601ac70a88ef0fc61f7c39d87d70f9a06042d78f111f4a031c7ce8107122a384448f418180ea071c73787030b5e01ac7888fa5018e343436f8e1503a605ac2d688451072210429a87e30fa61f5c3d887cd030220f4708883f1e1a125c1d0847d0cfe224431f852d04ce3a1c72a407580ea1c2c0654075839e22e403a806b038e1c0c2d78f111f4a031c0d182e30ca2395429081e50d4a38543f187df0e761f5c3e68535031e23d40838924831f1a0471b818f014e3b7a03ac06b038e062438185af1e22))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3c616404f8092013a49bc8bf114a21cc3a588bc86370cc418d48cd87f601fa0d6c1ad041920f641a883d078220fa1a1c3af06851cce4618835094a12644a242af81f603d455e40f981f20aba383cb5502062d42362c323063511460d7820681e731945b880f317a90ece2198956855f2fac5aa80f1173d099e65c8391075e36aa0aad1531e320eda06ac26701aa131c3629191016e04d450281fd0402037451981552456489c38983b308a1055636280b723220bac13380d5140a0804157826500d605541cd8904855f035426386c5232223241e788cd04ce281410080dd1466489c383871284cf131c36280b70e4a03548c8813501ba23242d6859d04ce2764795856f087a382c2fc86f3119a1d0454b8607055d1b163628733098e035406e88678b3a1e7410d845d20351cce2ce84c70f3a11b422e90cd0de51b16362820122aa144c06a84c7040247b43cd859503e61d0490146c58742055206ec033005a04d206ac4c701aa1b1406e879d08da0444399881f24611b1608786538f3a45aa06ec0d50f3a131c06a80dd08da044450f881f0b961734926415580d624da06ac0d501b2232401d80150ca616643a080b7232216742ca85651c161b54175871302aa45241d9872882ab02dc8c882eb0e26131c31586691ee2184c45c8155126e219c36288f28ca72a4c329919112ae232405b8575087a382c17591490e52454c1d981ef060e131485546539526003406e84c70f3a086c2368f5f0b9617bc08781110cd2194c7894a9381aa03642638015181200ec23646538e0e194a546c30105ea38820cfc17d033d2a261df8a799c4e3652535c3b314a51d5e807826c84e709cc3ab4a6984e634da448c27320d5075e0eb88908bbb09cc2ee41d184e607422adc2730ab5140e281889094cb3fec44844f789ee22422e4c2730b910d3e1a788908937126c4484a61a352224252fcdc91121297660b889092af255c44845418a822242529d1b911210416082889094873d644484a3f84e63dea519d2511121069613981a4945b359c448489984e6226210cc273043128961398dd8944709cc69a4a2184e647ba50fc2731bc528661398df0886310c44484a1384e647da42fc27310bd1e8e13987a2941f09cc58f4a0784e63d8a060c273018116a62d48890940b458c44849dfa23622424e2d17b1121270e86d8890933f36cc44844c5898a2242346c2730d19265e817889093273714448498384e642b24adc2731a75254e1398c0a928709cc68c491f84e6461a48ac2731869244e1398fec91eb09cc52148eb84e633ba228c451112123861398c828b8b09cc2e248dd84e6355246ac273130523461398e80919b3fdc44848cb84e64832464d2151121223e1398ad48fe309cc3f8487784e6399a43ac2731cc121c6139906c90c309cc696485384e64192420c2731fa51fbe3f78890907309cc438483384e639a2418cf491121209e1398874903f09cc4a9481d84e6265a40cc27320d1205e1398d68900b09cc6dc47f9a10e22423f9c2731f711f461398a788f9309cc53547bd84e629923dbc2730fa10bce13982f28f4f09cc6fb47a184e6383a3bec2731be51dd61398d968427084c448421f84e6087a14dc29b112102e605c8890852b0a544484297852e2242058c0b11121086e139821a842f09cc10b426984e609a2061c273018509be139826e842b085444840ad815a2242059c0b3112109961328890816f02dc4484763a2220052357c6af21e51d5e08f81a48e8f0a241458bc08e872dac1458b748e731d0c39c8d288e8709d41458d148e7f1cfc144828b17722f1c2728b608e7f30341498f3a8827104c1408d0919fe1aec68244f389e608fc12b8cf88e730a0468247378a1e148c290910a8e6702d478947038c56175a37fca8914a6354c52a46fd84ea345a209cd290826347a0e2c50b0a32071237ac6f519ce09ec68a46f585220a0465b45698ad20a441498b828dbf1b7c14282911a511b7e673828b19851b46694829317411b3e1408d008d97287c140828b1a051abe0498e4a8d130a441498b808c6b222431a88808cf7298c3d389c68c130a6c6e3456999c60a3c5de453785262dc2298c08d192d11762b29030888b224c6dd867b0de511067ab87bd2265104e35d8d2a87d7114c46143c78a621d621dec3ff166d0bae175889e8763240c47e83c111fd0a9615283ea867b0e948ff42d39ece0f4a157c413083a149a153c59b0d2217b41ec85f6853f166c88e41dd8cba1c520e3c32b064e0e2a02cc059082901ce039818d0a86135c35b81c703ba3c6c2b5856d053e386c15782a70562099400a8225078d0ac61c8832119710a9e1f785d30ba20a9a157c1dd07de071c2e985d1055e0a9e75182a6855f0a7c03981c703ba135c2a1818d1e3615ac70d82b10ada1adc2e985cb055e0cc41e342b187de1adc0c68341044a18148dc82a799ca0ac214fc1dd07de174c2e88ea319ca135c2a1818d1e3616ac2d683b921b2438a0eec5d31cde0a7c0ee82a7067a0b4c06586cb1e390cf619e81dd1cde166c28281c70d6e01cc0c6854309ae1b6470d83b106620df41e382a50a4e02546fd43b18db21adc8dc822507ee0f1c29342a7867a1adc039818d0a86135c2d6852707ee0a9c36c8e1b075e46e2153c073031a135c2a186b70b5a149c1fb829f00fa077473783b10ba6) (ReplayFast.packedGroup 6 0xc425b8f810072143c28985470b7a3d6c7e282711c62056201cc70f00ea00f47c0869d006212dc01c81ff117205cc0e1816d01ea013c4a78c1d16c6040460740f5807a1a747c0870f00ea00e40b6803103fe05cc0e188b901ea12dc2d39239009e253c6008c1513b630746078361064a040c2938e2f15ae0fd4727404f8d52013a0b6c03d006207fc0b985bb096e169c32e816d052a0d9c80c8c01052e3c5c8e28bb082db21044a1848d0a2a0fd469085dc8073455425b8031007a1a747c0807502da3c8c2e085630cba343c0708c5b039e05cc01c90f11f1e0abc1af8f03073e33f20e7cf810d3a073a0b6c16d0126407c90540f580ea00f47c0869d006212dc2d385250a2e14847ad80f50ac6159c2ca85bb092212247e281f52292195432e83af0ebe05b480f84e682db2de464d810118d9056680c914e81eb1a9428b8075007a3e0434e8031096e169c2e081ff117205cc0ac9239009e253c60e8b6301ea04045e48c0f01c234842ee829482b312dc387815922ea40641b083571831056635285cb0b9e1ae40278c01064e3052027c8db06ae40647fc403d806212dc2d384d70b2614fc3888db503fe013c8ad81591eb605b41c481951f8e149c8ba86b10bda1da444d897f04e2395c1c7833d06863834826803d163a353480c832700ea14bc46980a717510e3e81c85f5142d0e263878711006212dc2c9816d00ea05647ad853f009e456c6da81ff09ae169c80c8361209e0e240708d21229207b40f783430a4e0e3c32786768713123c32e81688687122424781ef1d2905b625b81591eb614fc2c98031009e456c6da84d70e1e169c0b6834301320384690914903da07bc75691470c662b4c2938e9522a626b4347904905fa374482c905f07ae00bc8cb907c868712dc387848f0c9e1cc472b834282db12dc29f859313461a5c0b2816d142e41642fa833d091d0d0e02784b71b6a07fc2c984d70e1e169c1a189530cba1cc419e81d3042a0d946c88a4b105e24fc0b4c16917362f7407a8d1a868736d429f84d70b4e123c06f81ed0a4e34f40709146867b254c32e835c82b314fc2c98031009e456c25b8db503fe1c44291852107ea0fb41f981590aea18bc24184431f223d5472b837d045e0cf475691651346175a19ecf6f20320d843da83db012e332433584ac82b30fcc1f683f50a42148c29f8593006212dc6da81ff0e22135c2d38159067a074c1c1857b03f618b46c887750712121c2f68fcd052a3834040834306ca3abc44e852f87b612b630b907c87b70e7c48d433d84e235b43169071091905661f683f50a4600c402784b71b6a07fc2c9853f09ae169c0058013013239749248a51113619741c188190d5a1502027c4b71b6a164c21d8469211e42441ed804f02b218b46c8826b145a09c2027c4b7087642446cd8f5b12860264070914903de126a018c4b7006210ec19e8db5040a12b4007804f245a44e483f86550cba139e91c87ce895b12dc21d854f0b2a11a41ed908f212246dc246862b0bae41fc04980151ada058c0ea8b52867b1c4445e84b70062165421d8469077e1c443878591067a222c91288850a5e139c3dd8e3b1eae18fc1d08aaf145a1ffa19ec591006212dc2ca843b08d20efc38781c9117222fc3a58681073e14bc354839b114a22742738cf311561eec1a282bd01d638ec3828f57074a12b2018c33d117221cc2c9870f0e2200c42a388bd117e1d2c1cd88a511560e840c68fc71d8e05ac7ae89a314c90cf638888bd00621c4438788bf0d521b344178873067a05ec0c688b08c030764877433d8d9a168c340852f09ba22d41cf839b0e96072444e88ab114a1bb43a982bd06b61d64410814b1d260cf4382454f8a46062c8db848a81ef01247f54031840a12dc3888031105e153c687865d01ed153e1028db5117220bc04c8fdf1bae44246a683df055e1a042a788810eaa218a2a7c601137d03de071902101e703cc07b8b4f02022f3a07bc0fb2325038e50a8c6517aa03dc57240318cc6038c56780311fbe1502018c4b70062195424740318caa00c20e1cecf127500c61f685150a42148c287871101c62b3c2a0800b06ba407c01a8031138a12dc38785a71a1e08140e183450ffa0abc45a854f108e20f441a86a919e5153e300854f229622ca300c4a31165153e6918b39047633da157c91b124a469442292332355038e38884b7017e038c420882712860fd48db80f907422112071c0e3096e0abc0168655063f35dc0658a50855f02fc25b882f01f303e40028703055d038e25b809901c601547ad91491e863f7c8a691090bde02fc38885a722ba2adc521809718a617fc53287ff0c022e242b7854f0a8e16f445c817116b2076c18f4ab78a8a3a8c7468ab71b692d4e165814896a319542554b458c422b3622690c2855f0abc5664b298cba123258fcc6518d211346314b039e2a3bf48be4ad3a28e1a5c8b3470795a6349a07cc0f90e0d2bc61b382bd06c92b5656a828b05222bc256acb21050a2bf2569c29119812b3e5bf85c923c600d47824ab7840a20963478824955b2b6c56f823115b12a665de828b173d2a56047805300292a4e39683928e071c0c5f58004929b252c4a6857a94672ab4555857a851b142c146470397d62ada2ffc5ff0e05287e1ce8399119d281615e835b061123ce03588f2908701ac421494596e2)) (q (ReplayFast.packedGroup 6 0x101e1f98b95052634521f9c28104fe2f02147c995051e28721c1c84107060fba1f8c689175e0a3c66943ef9082214c39e826885a7163c0e4845b0dd20b4a1e3c1c9078e3c021f4c1971dd600521edc09f1c950ece02091e2875f1dc4111438f80ba13ca1c6c51b0e6d0dee1ad84f685631b64158436f821e47ca1a7c02722bd0cd62c9888485a712645b742c194260a5a114cf951f4e0e120f6c5651b4505ee2a381ff0312384c1d28b0280cb14fc2c98041099e132433386ad1c9627148ad8b7e808301044178711117a07b42ca817b00ca08a445c858909aa1b342d18e9703920e843df83b30ab908a60bd81ed00ca05f435485950a7e0d642788a1b116507b60f688b923da21ca0f6c711117a05ec03283591d6505ee0bd870f0e2224ea0bdc06500821c3c2ca83a1108e13144648201111605f41ac8a59117214fc1e784f112390196020884d212e20ba020c17b121e213491d84c3008236d4388870f02f6455428988b90f3607b4032839b1b6208a447b8e31121108a645c815722fa0e946ae915683db36d448d891d122e055c1b78fbd22f901062de804103d905560778080808301040aa81eb81de079a0aac04101de1654261815508d240b43ce85c8830302840b6c2750502299a0aac43f10820e22020c71102f6243c1938a2d0a8a060407784c30b4e08a433181550082395c0ca816d03d60b4c14d8345058105b626b8409079e05b2169c17b0e22243c1c742c1858228ec18483d1057e44b2160c70120e644f438e8737085d07ae26185a71faa11b4392856f087a3e4415288af1c660b043588303221501062618545145a08a433181550e2205ec487893f00820fc421383cf071d055600682d2808305ec387890f127e08a43318327145a06042a280ef0b2a130c2d38079085610bc8a883d10a46148428a83ef102600540f583b702aa27440a580410cfe22e47c1858b1ef908a6388817b121e0c9c51685450302165426185a714be0dec6c086190c3608a40f583351cae0d9449f838d02d227441628d93231a0d3c347838e866b169c38884c30b2a05ec387890f03021514516832714be0dec6c086190452186c79583b7066a4844520877f087a25aa19ac90f075d08a679592271abe204c2b985770fba11a4803841f02e2412c1148059066a1ac4749437b82f628b4388870f121e0c9c52f8181098619541bd92270aee401c1d7437b9af6151448780ef0b2a169c0f5837b105a109c1e783af87ae0e3a1c6c365127e26a21bdc01109b601e43138f51085d0d5e3278d711c5e2a6c1e891750ced0d0611b8b0683db05ec388890f0b2a07b2157c3591c4506062ca817b0e22243c0c085bd03db0f5c42688b3071a13c445c41818b7a03bc0bd835709861c44487837b030202e40f781e903da16541d782af069a171c1c742af82f6243c0778345127e165426185a7069a10a4217846116a215ec157851706810ebe0bd890f075e0f5e1ac884c875f05ec2618711121e15d4803838f91720e364268e2311790dee7b388de83030d5c7ea843d09861c940bd8327145a07bc0f480ef0b2a06042a2838d06f63a5439482c5071d0e36331834d085d0dee1ab8fd5087a28b4138889e83030d5c0bd890f064e07bc1d782151faa15bc261846d03d207b42d38eff0e8214fc0c08cd11d2a0dec44f90bb1f990dee7ea8e95098614fc0bd890f064e085421e856f0e4a03bc2ca85a7052a405c1a68d9f06f645dc1c6437b86ca24fc5918b13160a0dec59343af9faa10f426185951e2e05ec4878327145a03bc152917904e23a5416282bd15e20e3c77f835d121e0c9c16b84470cba24fc5978abf15e62cb400f854c871f130c2a28ea307a50d5e0bd81ef03d21c442ca84c306ae03bc3f9846f1bce15d421e906f04da0e421b0c2c3058e0d821abc35701de11ea1c4c2eb1226392a1abc4c3087603bc2ca835720fe00d423443578876165426187f308dd05ee0bd838f01de16541c4803106ae0ebc6b88e4b07b614143a043578986165478b843b09860e3c0188357098610ec84885950c9619746b88e4b0bea1d041eb87a287b70e3c261843b2122165451683af1ae2392c89c85f50e82192c1ebc8250bad0ebe21d84c3145a197489c43898986165478b83891b36143c10291548713023c261838f087616543ff865d006208141c48e4a871f130c2a28d7b07da2d44217910d20fd0e266da849e86af47f4557417b8e2222f407790f906ae05ec439870f117e16442a384c30fea1aa43a588a51156384445c8681073e22743d78e1907120e845164389802a460c416806f077e10bc3098fc082f722cc38780ef21f222dc2c883570a8e03a42ca84c30b4e12744d989b117ca1bac3748be702f6222c0e483e9080e23dc219818d08d217c4668861717c505ee07790f9116e127426180e917ca1bac5f386e9073e0e6c4d889b30a7216441ab85470b2a169c354887308fe07243a5863f080e154c44e88a5115610cc0bd82bd06b63f542348fa10be2427c66890cd0cd10d5e07782050f36020407490f904222b2a19ecc01199205cc0a29050864f1c44192c58711390abe8bc8a948423473441441cf839e28441458a1c839f0a141488a6682db10ac2138f0b0a42363a0acca350dd628e207ac5710ade084451940398e2200e203ac8c30946245a027c9250946246a01cc03d0d3a) (ReplayFast.packedGroup 6 0x11ac012830114ce2a2c08582391469042e28a850b100643ac21640df88d6033410a802505f60c1c180852f07f615cc2b885170a32158414d829501420e4c379810b03b20cfc06f8a8b14f6265451a8371062e239c34c823f084625c20ecc6051a5d037e28b8519067e076413186eb0576037c4c3827913010aee5398a2f04f30dc418b88e884c72a8c06f899a83b3262406f8a80821714542858667084d0336066829308d60094180830705f6042c0b6c5ef0f6d042e235802506020c1c14340cd88d6009418385710ac21bcc08580cd05f60c0429785170a32266c4c38989131a265402186eb014237d419f8981062e23ec226898f0d7619944c8410b819a011e023899505162612023c289008d033629785150a1603340c080bf0c4e048440f842c819b14bc28a850b1d6210b4213812123c5011e1498a6680870a0413f8994804b11ac13c83030a3200946c680cd05fa15cc2b880430c5a4334050839314b6295c34d837110b1010e2358279060614640128d8d0a16145421480cd0b1614940978f72804b09e42f987f1019a009405082950c5a162a012c3fb08d609e4066802d06060bf433f82d70a5e134c08590cd0f72296c4e3894914c6295c53389a5027e00941b885e1011646843bb87851bb61c6c6ea82bb07960f240238043063219bc27084df08920764883410b8ae215cc12d839305ae0fec175816d130e251c4bb898d132a0dc40ec88ff0a4a1134224810b025220ea085c4d71206017426984db23aa2164085806f0e6a00547ec8085160105b60b6825d83b6274a0b6c41901bf1784229826300410336235827906060bf416b85730ae2136c15484910a0202841c9854f0f7205b403680cd084611ac05082fd0a5e037c1b88a7314f6269c53a844d01f620fa06fc46b0ae215cc17e839311550336154816d019a275412989cc819b1ee406680cf14ee08f451340cf8a2a145c28c850b019e26d412989aa819f0dc412e87770f0a37540678253047a28a2067ca87062e28c2066c7b9005a136c28a804d002a033c54f8a77136a00941b880cd1075033e067825314dd033e28a85170a32142c1b8883b04a62a044d58025019b04fc042825d0eee1e1438d8dd5019a033c189887d12021c8c06f454f8a020aa41754501892211ac00e8279060617cc316898912ee26544c6802507f6136428a850b051617842808427131e17fc22689990792170c87b45018846094c4c8449188d6007413c83030ae615c42b78561092218b44c482511299124613c850b0a2a10a421685f30b0d09e62a9862b0a0209e43138125141109e631585010aa618b40508a6d08d609d410a85150a16165431585011546154c31680a114da09d455a85e113b600941fd87b9137609e43bb8ddb07960f242268aa908462ac42a7897304a62a440db84908c57154c29785150a163ac414d842d023e478a280c5010cf615c426b85610de618ac53345018aa618b4050846b0a2a142c2808275042a2a842ef86eb1ac61f9c6f58279135e1ee421485150a161ee42c3842c8c4f136c28a850b0852109c413806c8a0317942a9862d014211ac13a82150a0211cc27286eb0c46189c3dc899d04f228dc3bd462d8a5e29fa280c553006611ac26d918d042a189c036862d08461324319804d21a225cc02685710ac21bcc26c84db0a2e1c4c3848501061a3b54198820914d60b52280c5730ae2135c17a83930a0118ce28a85170cb618be308884a8c5b15c42b784d90a2a142c2138ea30caa18c2036c06d1061189e28a850b0b2b10b42c384288aa711ac2ca85530c4e18b400e81db138d189e4cd801d14d9154e28585150c4e154a316c4d70ac215c437989950c571bac49945958a161454313842d085211ac2ca86650cf516561548595003a266a2cac67b003a1652313c46b0a5e15c426b85610de6162420c86eb126624942ca85710ac21bcc26b8933003a19ec0538699025a211220cc419132917c62e384530bbb1bac55145c78dd6266a2a6c5710ac21bcc2c4854d08e60a4c2cac97709ca26322a6c4d71db911ae2a6923508d516462c889db05ce2a422c8c2e905e227322c5c9c703b626122a6c50b0a2a10b4598846b88d615342b884d70ac21bcc7c0858993b6076c4cd45878cae157630c884a8aa710b433284288a9b145428589590a9a3ac414d87d10859153601985150a1615348b4454f95462ad42f085528a9b14542859161084e0484297803323c602fc05087b9222608742e5854f1c06444c019821d0bb2154c44e82f113ae15344ce454f8ae2158437984d7138e299c8ee867b0a9d154e55a854d1375153e53682f111c5153631185730ac209e43bd87270c6e056411e80f48a5f12fc297454194ce2a2c12889708a5f15bc2b084688a4b25e40ed89bc8a37139c91c808d14051036188840d028a332444e45059ffa227227bc323056d0c3e1878c15113913160b591ea86230c4426244f394aa2272273ca0305222772262cc0111390c2e185889c8987476c6fe44ad8e123ecc42943f187e22e14126825715760a4c57e449f880a10045db449d811a2fea248c9f7137a1394504448798aa09ec616448399c20a446a5447f985a0a4464b418f8a32145426d818e88f711ec1408291196911ee689827b19c5116e577828115f910f65de827f1a2510ce6e78e2b005a0a92204c0370435))) (q (q (ReplayFast.packedGroup 6 0x10c26b80250e8215c42b7856101520bf4379815908e2153414a80a101121624375825d12360f04151408985fa0b5c1b485890c46135c01287410dd6177c1d1891b0f1a1e4c6f58727234218ec04483c113190566043803305360a040508df5012605643f8818f022248e20acc0931bea0a6c01985cd05e609cc0c740a989ae01bc05485f31c7102a62c8889c810f010c26b80250e82136404384730be636ba043c4d709b601b601b82fb02ed010e0218a7b02b201b405084191bea28d412d806f15160c5c14a84d7004a1d0455087bd010e179433680a906d20b6c3c487870ede1f94111861f05e626da12dc4d90bfa17ec5598aab0bde17fa111ca35008a088a054c66d062e20643e48ab3136e17f402283af0c3e09aa036ca7b132a135c0128741154215bc2b084710ae615c412d83710726199c34c8aa512160ffc3318aaa808715bc2b084d7004a1d040ac847100de15cc2b8806d1bea02841c980430152440c3798263011209e43118a73150217741b882d91bc109e62b885731bea0e4c13c426389ae00943a082ba815337d405085710ae60e4c2b7856109ae00943a0847101520c644c640a989ae00943a081db13a60b444e5406d80da15bc2b084d7004a1d040ac84710ae615c4054829501420e4c14386f304c60aee4c689870b8e0dc44864287806e135c26d830702ed098e2b88573052a0e4c05085170a3201bc19f856f0ac2135c012874108e21bcc131827905762a0213cc4530545098e2b88573052a0e4c26b80250e8215bc2b084710de617c415140a980da145c28c806f067e15bc2b084d7004a1d040ac84710ae2098c13c82870f7a0c5c379829309ae00943a0898d0b8e23ec1e088f880db15bc2b084d7004a1d040ac847100de15cc2b880a900da17cc82e80a107260ec412ec25d13190ec618c84530a2e146419f893d03b623b44e0831713950c6626b898705a30dc41d840a98ade158426b80250e820564238806f0ae615c414680a9052a02841c982d1131a26244bb8987129a0dc40cd885c85a305642b7856109ae00943a0847100da19fc03785170a320cfc168831913a625940cd8a808633114c26b91a302ae1f6c47642d18ac20a342b784d7004a1d0423882d108a6218a168c965145e08fc54040a980de0a3428b8519067e15cc2b8856f0ac2098c13c8287062e02a4149897703362532054c4d7004a1d0442b885501522632143c293131109e6149898684c70a4c4c0415982b2033e14d80330ae615c426d85150a320e4c0678df50126173400a87f1111e016a0acc29b021602840ac87bd050207660378eb1050d056608580a11d6201bc26b80250e82056414681d915422a2c4eb8a7b155625c4201819b06e2216a0ecc2810535056614d90cd061a1f42085c29b006637d404989670f9217343f8818e80df01bc14d889105ea00cc10d85cd019e15c42b090cd0de641ba067c5730ae23f941c9406f80de135c26d810b1d32033a085c4d909ae17cc34f40cf89ae00943a0806f0ae615c426c84db00da153438c82d1052a1daa037c30105ea0c0c036c5610ae6135c01287410ae215bc23886f30a9a0a54050839300da1064375858880db135c0128741124a241c8d2837114e5009606780250f3a01bc085830305ea009403684d71f2a15cc2b8856f0ac212fc5ef895723be4634050839302b21bac5548a7d06e220ec08180fb06321ee44dd415994f62a941b8883b020603ec4b887b9136d042e705802480df033c012879d09ae3e5413180b700de42340ac810b041a25444f3825113dd042e01284d700de42343ce8263231a033c03685f5051a440c2a091dd063224440854159804a135c0208f94821708ec0ac406f804a1e7413184d71f2a136c53080b7019e1d14026806f01be03d6020820c81bf27844f3823913dd033e01284d71f2a15bc2b0860917bd033628a85170c5d021e4cd8293156901b603680cd004a17d404386550ab901b606f810b004a00ec26b8f950ade136c28a85170a160764217806d019a03d44ec87b9231a298405880a1009a01bc8899103147a0b5c754893f139a29bc0678a5a80db00943ce80df004a17d426c84d70d42145428581d9085e042c01d8f950ae615c426d85170a3203d413187b900da48e453080b1072601bc75480411b02147c10683b7127607cc43789f284c7009426b8f950ade15845ef41d981be135c0128f95097a130420d846302161464131830703b1098e012810b09b61d3401284d71f2a12f4260841b08c614640eccd8d041a1492085c4d709b241ea07ac4d71f2a15bc2b0829b08dd021e8c6808681bf135c0128f950ae23adc45e40cd8f3a00962b985710a5e11ac012830705f6033406f81d9021603d45318a5723ba24942298985231a02841c98371120d03d6297846b05ae0094180830705f603340ec810b04f215cc2b0826304a6094411c80f502b2181470183198dd625d2131c52f08d60b5c0128301060e0bec06681d9021609e418c918d0142094c128892504c629cc53b895d089a108c53a4319924a094c1288319131a2a7c4b284230d310c662268453131e2644211894a84f32a045488a6f0dd6098c050918d1312114c492426386e20e8c4fa878c83b315c42358025060e3012085c0df08d6009417d83010a2e1464085833f14ce2a2c1298251155643a44b8410b81be) (ReplayFast.packedGroup 6 0x1bc09e867d0d260c241618a6101ea0dfc15e86d908be15ec4e8846102de198c1fb84270102084449f8ae283170fdc29380570c2105be152806f027a1b642ce80cb06120dfc2bd84610cfa398c34989d108be392c1618a6101ea0af434a80b9029a05bc32e8d3882df144c4c58a9508563c94386854a829b198c72540f586fe062c76a81c1037a2744026865d0cc634e2037c6d901960a9405c806f00222a4c16380f506be13ca07ac06f0db20a9405c801115260b1c1af82a500de075436c8e4b072202e40088a93058e06c407a80cb0f660f7207ac6d900de07541c882a5017200445498e63019602dc6d680f509e501be731867f01960a9405b816f00de0534102836714aa214441b887b0eaa235a0a6c06f1cc605bc1528a61019602e405880b71c9606d40a68da103ba151c10481ad056213ca0eec18b03ba0ac40e0804112a907760c585730ada40040ee81c1037e071c6c741dd8b7e25520a6c18b029a38942a4882d0562071c870910e836b01bc73182a514c2032c7258dab197206d41af814c836b398c05c8da1035b199c800406f9cc6032c0d68dab06be01ba0d8c3bb0e1a25520d6c2a51cc6032c0b786d91c9606b40ee82da835b02dc102889d06ce29520b7c6d903a6099a065c04107ba032a0b1c767019f1e441d140cb854a032c53080b70082082405c859d02c605bc067854f060a362c4bd40cf8b3a032c15280b7008208240b1816f1c961c2c75b8e6309b2197433186d70772033c2a9419b990a05de5e98c8718a2137c64540cf854a118c05b846101621ffc05c8e4b05ee0b3c0738dfd07a22df421980cf04960934573416f913a1d340cd8ffc82c7392c15280b70082082406580b90162058c0bb8dbd113a05bc2a182a7035a0b6c13181dc835b0d7c37f4163a3f21c2c10482a90cce11748008eb70f1e29242a788931152460c13d40cb80821c2c06540e7990231f463d8c4f09be2f42065c143028a32e40a084db00220a9405880b70b3a155c2d680cb035a039c6c287e9076e145c10681b1221610340b08163066e1ac434f85eb015106b62ce82a5016e05140a18cb90aae392c26d80cb15361bbc32e830b0956145c0d681610a0906b61088b870ab1032e0a0814309b600440d680cb036a1fa425f903b06ae12aa2acc06b1209155e10483b90aa722a4455454fa43205c22a6c3a30c7a3e6a2a0cefb0db61c4a0dac02b036a01e2299c4e1053514be4208faa8a370bd436244af903e463215bc02d056e172c10d436186c21032232c11f1d621e74215426f84de079c725426f8a4a024c503830f11c20c4413791e3008217144208775070e14bc23284af11aa155c104851b139215ea297c52523c6024c3ba8eb704da1734503830f0b8a0e1c3d088e1062209bc05d8035034a01040f386690e260714419437d840e190a0ecc0411082076462d882f0742013a0ecc041105e076424c88b484d70df4451826a8a4b079c1c2428f851e0a44149897c86173324185436385920d8a21dc7ff087603a2137c32106fa0b542ea826e8a33198c1754517835e0832288c9311252125c4614221848e088465340a9815241f428888d915e514461278cac819f033c613450b9e5628aa0b7c16f0a6605da280c6072201138608f81e689bf1e546f744d98ba6173c77d8eb689a714447d8437986f2175a009c01310820fbc3ba81d50af512f62668429026a00ec7f5443d887a0a4c1408b92893b2cac2008d30871f0e3c002449199b62be2239c879075301ac47989390752241218ec31d161111be1de8b351a7e100c6a143bd877a2ccc2028d40877b10041de446b988a0a2c61c445b88b6091c667445b9a3e092c662444985122b1a20dc28b05262af220cc2751631104e209828b0df90f661ec8c6905122dd21ecc2930e850ec617d8f3885072c541418ac0815341f412680a8874f0f644644341916a3c5c45b41cb8396490219fd0bb1f3e38c47a143198632304c1768cca86330b7c16e8c02850f126414342e5922a0baa16dc6910d1601cc2eb42d9814e163c84d8cd907821562168c3a5203a0e9a15dc4771181066e6b9844482b3066c0ac428d8e0e0a2c1428ce2850f163c053874f149a052c3d4880a84ff00b4897427b90fa20ec47e8109120109e60198a3e84e70b94184889c84c719cc1318fba80b73a3c02d86032309098e039869e84bb1b64430425b88b60a4413d8b18844724ac49141d9874224b20e2c5110a4210a472f40bf817e210a0cdc19b19ea08d459b419b849e0d020c7c24f046e2c320acc15919ad05d627288c282b332a41218af4821700cc43340cf95b2095c61740bfa332129c73f40a98482095c57640a1995e339c1218afc811b0234149828117210236685827f175d022604980c2810f049c8f1406f85ca2272036ccbb1d7e33b2021c02500da010c08f9195246d010e036829b006601bc2b8856100860a3441587bd05f61bcc067906e8087135c036808702460a6c01287410ade15840218281014202fc3338468808701b43808eb1008601bc26b80250e822a845458aab12e2275c201819b10d9021e036829b006601bc26b84db038a021c0ba87bd05f6033c0ec810b0119021e03781c500da0a6c02184d712c21274432406d8086135c012874109ae15bc2b084711186199c34c898d132a11344c7404389ae136c021806d010e)) (q (ReplayFast.packedGroup 6 0x14742c78f7e83e300cc06141d9896e198c38884b9001a1c3c17581d922c204ec10181c383861aa444e8041012e406445e88b9129e3fe20ecc0d701b6099c2f78e5f0c3a3cbc34690912292084c2ba85771fd6050c161921310fd00362f784b70082193430c8ea307da15146df86630caa12242478577088607641758f9103e2044c06d84bd096200340a182cb07ca3abc70541f18caa12dc1f684890cc601043268ea31b7e123c22181d905d63e440188039058a0d0a0ecc033021e02f20eac4a303b106161c9839105920eea0a1d105001a087489882f51e323b9415040e98c2e2cea058c2c51525024686b846e80df1ff43e7405b821a0474687405980fa012418f403b805a343c024807c804b07c44344013802603a40128579008201647d18385097e21dc2fa803b07c617e43894059802600942b685730ace01043ce8e4b00b201bc1be405980261e7402d80130f3a009405885670af200d42078e4b0122016446e86428123074c0fe88ea80b71e84725405980261e7401280e908c615dc05885670af200d4207828d01220104246805902863a4456a813908a2116c148828b17b2331c23b88b680b319a4725856d0ae606140ea872d070e3a44139830f0272016c0dc860500b234f48cf41859c9615b42b9856707dd01be0e983ee80271e740128185012200d405d8663004a061401a80e90af215b42b9856700820efc08f81230e263adc037867f07de0e0c00983870106074c44588870d5214d415f83450d8620246c38d95110a17e427684ef1d960d9a15fc0a904e628642a790ed1f59061615f802481d303a40128185057f199c7d1418581d2079c091879d1d8600d407480250af215b42b98567240236641f78383030a0b0408f872d13ca28644b140e98e1600942b685730ace01043ce83851c96118c04880e90b9a19243348f2f079e43741f7817303a60e1c3db830f08a2190a074c5790ada15cc2b388f4804b00943ce80e9098e1492074c79d004a03a41c281e70082198c1528b8510822484389861711660afc1f884d3014227941948a18857f063c0f342ad8efa02820c7c1290d0902865c280a10522063a050cb8501420a4c3598aba81d31c94012c467004a02c47bb879d01d2048c3ba8ec2839f43fc0cb87fc82ef096c23d84050de903a63ba8e4a81631e7401a85c9006a3664058402581d200940e781e701d205dc012c4d7004a1d020bbc1cf0246139a074c46108ce2a6c2bd813d10ee157c0bb813d10ee16b407490f913720a444d0407780ee22ca108c081116608448e342a783ce0a5213dc42b1165034652680d083370ab40cd42679e5e314c302884884c701ac8f3424b8e1e0f72111c8cb0c8507ee2d28f01078e1d6437384e283f3361c30086ec83bb40ac39641d982ae0b62032c59300ca432a0e8cc6d24962fc20e3c029005a0e120dfc32305fe08ba0dac223094a493a0d8cf9105d506b633f8a88833701ac491407580ea079c17540758e220762027c04f0d0201d20c5c3a11179061635a84ac82e709b4807826f100a22741c28643024a19a4309818520c222840b94185913a0c441a287f7117105de09189c882df2e2c1498cfa82c72f1c1458ba482b3062447540e7873a2272066c0cd08322c82066c28105162c42065c41b164102fe05f8293153102fe6938289177902e60ca81d080df02e403782a5245e392a05cc06f0163010483b804107b901be38580bf1dee03340378e4b054a02e405880b70cce010432e866301960f744aa40cb81963cac0fa40cba1ae10ec0cd40bf8dde033403780cb1c960a9405c80b1016e0104333865d0cc61c54073816f031205dc0ac8d5f03f62abc0b1900104e647c40dc818507a602fa0c2c69507a63e820acc0410b3a07a41a68ef9123236144e78de502c609cc05f835b0752056205fc89d017e0c620bbc1891de607e480081771cfa36842a181be82ef15242558919037d05be07386ef1c96197438a86630cce0104066806f01960a9405c80b1016e1674104843b0aae103c0b1889505f21b147c988ab21aa05da0b1c67502c5039e0738041054a02dc10686ef1c96197438a80cd00de02e4058902902de22a42ac416f8cea05bc16a8dd30d26130a073c041054a02dc10686ef1c96197438a86630cce033403780b9016210ec2ab867502de039c80c893f0d260afc6fe416f85f20d9a0b1c2d51ba61a4c17c84c2819b01bc0208a49019a227403590b6819b1c2c0378e4b076e433c52486630cba032c152816306120c3c710832b06521bbc34980cd14c1058e385806f1c960edc86786630cba032c15282bf06420cc41998a6106221bbc34980cd8e2a35bc0668d39031501be15280b700de01041ee820881eb1fb41d1406f80de398c06580f505f232e41c581d302c6281438583ba82c71b64725806f1cc603d417c838b0cba1c5465c81d30d26032c33e81630e16198c4638d390bad058e731806f01ea0be4152813d0db202e4725871506ca071c3318cb90ae61b64549818b152d03d6731806f0d2a0da406582a50172111c372830905860af453080f5035a0c2416b816f02c630846198c291bbe1fea0b1c2d702c60d3c119893f037a06140268da1187d06b632e8e4a82df2fd463f8c27189e1c847cd40f5819601bc16b83690dca03d44de89dd0a9a280a07ace4b0b3a0a9405b80cb1cc6) (ReplayFast.packedGroup 6 0xe140879056804b12dc6da803b001a00941c2865d007a010e8c88119042d009625b85930e2214fc6da803b0082024c81e86f701860dbc6a881a70972448c02186550bda07642478a511f220fd40b2849b113a0e941cf80251111010e25b8593008200ec049853f207a030c14b800d0e1e19a43e781a3012635b402084b71b6a1bdc6a8912309720dbc0d3853f0b2640f4061870f0aea12040218a17009e1a3c34b8a64809f14fc2c9903d1b7a40d40a083bb066e367a021c4810aea024c6b680410dee354489184b90a7e164c81e800d0e1e0f8477185cf0086227481a88c70679010e29f84d70b4e451c02b8d9f1d4e1054769403b801a12dc0208e4b054a00ec6da81230cc619746a686f706de47ec6a8403b801a0a9425b804100763e9c01a83ed067100ee0068e4b096e12c445987110cc6197401d869d171205dc16b84b11166003472582a5096e01048c8882f00863c9c115861701d20dcc5058afb168a2d1a01dc00d1c96198c38884b1116612dc020803b232220bc02186171696013c59f4043905e019c459403b896222cc006825b001a0a9472584b704de11ec0888123080a1004687865904f9003603f8043116600ec00685970afa1c3c25b80410b7614e403a84b90276020c8c8888b11120cd431a86810c2e0cea03ac82f008622cc03a807f807600342b38563096e01fc246848b0a4616ec32e81f305d604dc018407f8092003401680431166164c2cb857d0e1e010403f807d0c2e478425c92250a3a222c7bf83348087010400685931f2a158c25b83ed0a8a316c32a84268077010400685931f2a158c01d8f79212612c201dc041096e00342b185970e1e22cc01d9093091a18fc02184b9023a020c440888b1112110419a4043808240fc01dc8b3001a01042cb857d0e1e00ec25c8043021e020c440888b11120cd41e086a90d024482021c03b001a158c25b848d0cba12dc00685bb027100ee020803323c602f414d808f096e003441785bb01c50036020803b01b609cc38880db0076003406e80430102353404d8c5a810300ec25b80dd01b620bc0218fdf08ea22cc02c86dd0681010e021800d096e0374334829501b620bc01d80410b4e03840b480f903a606140288df9072215d48488c5b1166025c77f80810c2e16a406b8f81169506166df821082d307fc86540f981b600ec00684b701f2353413f90de81f312dc06d882f008222cc04081ee81bb036c01d80f901c20374020803b090a193c32580db0086169c85d80d7007103e601880dd8cba0baa06dc0430076003425b870f0082169c06d87f923221c4431f864b0c9e12140588113021e080c6a682eb2176070c06bc21504261cb427d40b1897236d46df8091810622cc440888b1112110444240438076010404880d703e2024401d800d096e010c08a81190f3a35342e088b30a1e01ec7ad82f2812300ec00684b7008209e40f3804280f710f420383ff080a0a0c59e40438cd2205c175403b80f6003425b80430cd2010404880b123ea00ec45986170e7102c632584b705d604d409b895304da080c1f6922a812301ec00684b7008619a4325882f01220bac07c895304da0fb48ca4091876601ee00684b7008619a403d8041012212e48da8e57105e0d9449f876502d22c6c01d903e8123003425b80430cd2193c325807b0e1e010404883ed0a8a3de42138f950bea382c2eb8f5d058a0eec74a4091801a12dc021866900f602440588203219502c6388870f0162193c32584b70b4e070c9038215224a36442eb856f0aee0b140c28e9523ea0eec09b91750b7a363a058c4b701ba193c325870f026a04e48fa8203038608546c885d70f1e02c42bb91248123010c048882f116601d625b804100e90246020802d232a02f401882ea80eb1b7445a404380f6003425b820f0e1e0104154809111660a84388804323220a5441780970c2e019c03a81dd0f1e15dc59441dda36a395c0408365127e2caa03ac8b3105e019c30b889d06aa09643b9880f1f0213f2021c4b700860a8c32e848d00ea210421e4043854612dc387807b054202444598043001a169c25c81dd0016185c2038805042f210424641dd8436085c2e688f50f1e15dc0ee42a3896e0a8402180410b4e00cc4c1829a854315d4594407b80f60a8414d871120dd0a86020807b012237b4021800d0542197425b85a707de10f404888b30e1e343c03a84b902520ee486b83bc854301ec04888b30086003425b85a7232220bc30b80670cba123c28785230a421ff4150802d063d0a865a48b3f168e2b4456284a91615024632e8d7880f7003425b870f0cd2192c327809105d61cc4138850f07ea0fb400585c1054212dc25c81ff105e01ec07c42a185d612dc0188135040601fa048c00d0e1e010401d88b31bda185c048903f097204741dc90d7190d024625b87110e1e0a8425c83b901210a86020882f03df1b74151403b806635346df8d75023a02f2006c4b7001a00ec2f7861d2446180c24741d9896e1954246403b8caa003425b81d9105e0a8415f81ef0b82432c331850f1eb645240188e31007624fc1b28e6c83df0afc0ec800d096e00c401c80e103de0b042ba88411f22084c3948a52858317bc848861c857f1464150c1d9008209ce019905483b3003430984b70e1e010425c871103b2043c6da8267810622044459225110a)))) (q (q (q (ReplayFast.packedGroup 6 0x2edc0008b570006006c562802d025a08745dd85cb089a380c5c6807504c1006e14d800116ae000c14a8b950022382c5db8bc10c4609843bb8ddb1bfe00665dd812f16e5000e14a829b172a00045ab808b178200447058bb70bc2188c4178091171a026c02282610eee376c00c8ac50006006c01b871b16be054403383ca80330a6c0488b8d0136004491a8bc505d20bc45d691e916bd000614d80010cce2eea000c29b0022382c00c8bc1176e178414a8b950c46113431c87e70fd637ac6ed8dff158a00b4024805100fa46841fd80010791006608d8115177610ac562849f1165004614d807f171a02440088b5702322dca008c29b00fe2e3416b8295172a2f040458011174e0dc48d087770ef21e143c883a30dd62f148818b5f027e375418990eb044e2b1401f80190e35004614d807f171a084c16b8bc1052a2e5451e8bc50dd600445d9836d1bbe025a008c8150662174c3058227178600446f782d50ef20da4067409b913a01fe109829505362e545e0862300a201fc12f405185360a545ca8bc10c460dc45d38a3d178a1bac2ef8d630fce37ac130805116ad02460f3829b054e2e545e080b117660db404b87790f22026c5d380bd01220e8c10986e50dd6233c6fc8bc4817b2e9c16b80bd178a0ba41788bad16be0c8c88285cf20f102f616b9103147a2d7c7f082e706462eb204dcbc1172a2ecc1b682b301360e2c46782e105be2f148818b5e8163079c14d82a7172a2f0405e8ba706e202c43bb8fdc817b079c18d82d704260242058c7850c46013c5e2910316be0b7c09f8dd5062643ac0628227158a2d5c01f801901161c6a04dc37105ae025c3bb87790f0a1e441d186eb178a0c0c1838bad062a2d7a04bc8ad234e2f0c8528b568123079c14d82a7172a2f0451e8bc50dd6177c0488bb306da0e8c3c987271ac502460f388150662182c0628bc3114e2d5a047c2f5010308fc5d6400383ce0a6c1538b951782087485c85cf0bb22f14375889d1ac60ba417882e10fce2eb483c8ba70eda37ac191831306422e340018bb280ff1de43c887770f0a0b5c1d186eb178a0bf41818307174e2eb45af813f00fd01461b68bb300a22dca03ac623005a1dec3938075246a08745e285d90e5501d63bb878505ae01d43758bc505fa0c0c1838ba7175a2d7c09f837100ff0c5c15a407585ae1de43c8877b0e4e188c31d83a30bbe0dc45e282fd174d01be420846880b7100c459405987da22ca02bc5451165013e17085df0dd603d431b403d82d6179a01cc5e7029605ac8eb88b8806311e4459402b805a380c54e85cb027a0872012c0411169003602084b70e1e0034012802b105e00c48c88385021a016c08e863f0e2200e42458563016100e66da84b907da0242018c4b7005620bc0068025006201045118841070a045459440319c96047c152402b805622cc1f680ef004a003425b8041007a0e141528031007205a432e91d8807b15141f6918b078500e60778025001a010483a901f070a198c006804101de009483a901f070a00ac459854507da12dc213802f21be197418f402b8a720fec0778025001a1c3c25b80410076151c81f8385054a185c01c803103fe05a432e856300b2122401583e71c3a1ecc7c183450d8e203c6d28761094622d201dc3fb02a9009603f88b3004a0034387804100ae14a42a3809711721c441c280a30076184c01e882f097201bc0278889124a21a48d281c9101900f645c8075009e023a01dc03d096e00ec02b850f0e1e193c3988711012e144c31f800d00821f3c2dc85bd016200c419f8a2a809f1634027406f90d6231444581570782449a027c6810d52013a02bc03d0cba00f402b85150a42148c00685a70caa01ba02bc00d012e0e1401e84b70076254c04d80b309720204387864f0e621c44132864b004a169c32a87cf00ae02f434e85f706f102f615e81a30ade3a5419b81ce80af0eec7cf822f0916015c2b78e950a02149a04dc00d012e0e1401e80411e4e195486887ce812f197401e4081807a01fc01280410cba08a203fc03d004a003425b804107da15142588e8d0cbe00d41c2403d804a00ec00684b7008200f401c803100fe05a43888081116619341f68545096238b475d8dbf0c363a8c8a4901514760d8c1a14081807601fc3888025096e00f40188169117220bc387804100ea1aa4047858d0d02185c027407f807600f40188039105e009438784b70082158c2b385970912123462d850f0a460fd404c88b30b7607d41d28081117201fc047c92503aa21a2040c3531e12059c00a407f8a7222e403a8617076901d643581d51189013e7e084eb0782055c431403d807a16ec01e856318b622cc2cb857d09720094387804101061f1c440888b066a147491291330d521efc7e0881b0c2634743fc403d801a12dc01e8575096e00ec006803d10821fe430984b9004a1c3c0208711009e36fc133404f8e2212dc01d800d007a21048c883850166028c3fc86131f2215dc25c80250e1e01042de8203021e410445c8a71091e294429183e7009e1a746d4872902920e940a58075111221a48d1850880eb45f403a404f86c2103474a8345074a013c49d807590d623140fd888a809f13542d186a91e2a1c7c444817d10d100f6244848d0a1e170408c810f0709009600684b7008236d429f8025096238b432a86631d76) (ReplayFast.packedGroup 6 0x100405cc0cb08361122042c08505120a4c69240a5810e209c2f780890b3616747ca80750926165c40f821b05d604d401b86f101ae1cfc28840898b3616740438f9500ea124c2cb882f23c6022445981e701621bc42a480a5104e17bc21483ed0e66102439f40a5905e022445991e309263e540f380b10a92109c1f681b48113129c2518922810f1bc4137859b00020e140098e4b012605ca03ac0870cce01d42ce8087014a133414988b30512185c7a3408780ea028c05f80838002079a03ac59d0106478c03a811f0242034a03ac59d010602248f1807501a6048c05c40758b3a478c2cd8125010e19140438fa7116629fc56a8075008502262ce808323c6022406981250c8a035653f864281a70a3453f86ca811316742cd91e3023e049c091808908563ac423f4089a3c6049c7ca8035011211ea041c5970106034c06a82090cce2dc206ac59707b9034e00080838b3616741c28f95010602165ce828b1771020e2cb859b01a602fc26689410b3a15f413191e70a3a16cc04187d5010a1d440a590b481a720bc2cb80bf016206642cd859d070a3e5437881630cc2034c1558ba281a70e141458b9d17421aec5cd80e705ea0c045cc815f16b5016e215805a817311fc53f8530810b165c2cd80b9010a01ac498408581721bc42cb82070b360e64481839d11ae034c15e808481a7166c2cb870b12dd02e637880b9025e2efc5ae84e50ad21e745da40b98b3616741c28f950e7d02a6101882e81430b4486b408d8b8a2454725408586b60c32028c5491165004e1c28e4b00262b5404980510349004e009818a80db392c1c2809323c6281c2cc80da8027392c0368013008601d445988410f3101d620184010dbe1984146406d870a088c02e83851c96024c061803500861e9c8f18711051a1004459842b0c261df4385806d1d5615243d783bb085232f47cc83ad068a1f8c7c185351de101b62ad805d06fa1f641b2893f044201b2028c11d0c85010e65f828b197e0a1466f40038806014413a828b1a2100068c886630cce02a40508001021e04a45b4400180ea37d48c880a10152199c331800102de000c0948537192d000e21588b300860a4c05c8d4a800301d46fa9191014202a433386630cba03bc00088b304fe10ac10d8129022a17341368085000602345ba844f19250236149808c800702843338663085604a405480a122d6000c0418880811b2d9c5a780d316ed000603a9191108202a4050916b0cce198c32e861700020a4c6a78d49011a113c08a848d05762fa203ad191015202843338663031e2e142b4842b116610141ff8074814346443ce80a9051e1e0c15280130cc6035406c80a107e2286407480e081b302a48c8879d031d03563ce82a5005e0ab2054c6670cc619748c881110152004c06a8035011103568c8865d0cc6199c08880a90f3a48ba054c4e1014610ac45980d50152258403d800081ab138421588b3014603544b08001162e0a0405c40d5885622cc24180b90522124205ccb411a8d02a6054840507fe2bdc1488b3c815302341488cdd19d22bec1c08bda811b2d1c2008d4880f710141ff8b3d05022c5203acac105262cf2021c0010086090c5614043893e0ffc560400380ea03548c8879d00060804091812f02521974331842b021e37d4021807b03360e3a03dc07523221e74001812f024604a4331810f103a046472b81fd06c901d60018123025204648c882a50cc602841f88a190652395c05c400380064644342919100ea0234331800309c204442e280a900f6395c1b2408d91a2286472b819511d501ee8e4815880eb000c7619190800746443ce80d50006049c7588a7f08ca19044594003a3221e7400187d1043221d4333810e800746443ce80750236045403d808d0f920bcc71883650daa22cc7978617000600041498d4b08022d1a046d191022a046c331810e80f7198c03a8115027e06f406c811b23221e74098842b0ba222cc115807b071e1f24718893f0c2e127203ad191011a0c0c0a8812d005a050400c807501f2481a046d191011a17343f881518cce04ca046d191011a17cc3468b68811b04fc8c8830d02a205040464151a322002c1368b68811b1fa4789801900ea0654135893f011905068c88009028104fe8c8879d10be0bec18080370f7a086c0b685cd026204fc0a0c00f0326142c0f98ef720dd04fe3f487bd006e1e7400c80750a2605c4125891f241e1c4a098c11b022a0bcc087c42b00f622ca07cc5230a261e74413842681eb15fc79a40f380261fba074ca25065e0cb492383e081c31df451283e481bb10b445940db935a47ac106864281af205c29740cf8b3a097437940bd8da61bca058c20d07b1026e181834a812f2b8456e8b8715d62ba4048c623009d023e09b80f3105d022e0988ee1105d020645a84a1117501fe22688c080eb062400c40518d9e349201fc4cd1165006e0ab819e80331fa43b1401185de0a72001c0010f3a0a4c6a440018002079c3ce8003024e047c091842b1166004400c84011921006600081e70006049c0918c94802300040f38003023e048c57340038002079c0018ac502522dca001c003172a000410c8003172a37d45c6808f1782000c5ca8df5171a00043ce8bb703ce2e9c040830106062d7c5e286eb06ee113400c400387e6000614d8295172a2f0431180111c16)) (q (ReplayFast.packedGroup 6 0x2363058669009a27fc500807900fa0234095c60d031a43aa094cc7f04a63272093c3cd0cd1042e454838b1155002e00585db2291002e4558c5d0216049c63a800b18e2094c5a68c6e824f43a4085cc5d15c2022c12382991849002e1d288a906d242cc1b5810b052a30941268c6f0016093c570400b93da27ac0268e0321d6381c30782710016000420a81bb00f1042e1b58c5d04a6042c63741259dee0522085c3a511520da4702836b18ba27b44f583a511520da4197832d0ffa09541248ae1184a013470381bb005a25848a488cd00f202340854123990e30a41248c608243257c4f6836b1155047e35a85ab07d1047600180b708d9033601780cc823714f43e68e411f9e27e476d411980ea38a205ec059017a123a08bc03f04f500f62a1803c822b076c5da40d79c52035c33f83bf1ee903be0658e8b019101f6077807c80f303bc03c40e581de0392089c0ef041104460778204821f04ec417410d826620ba085c137105d041e09c882e817f02fc41740bd817a20ba01fc03f105d01de03b882e816f02dc4174105898e20ba07fc4bb105d03e6097882e81eb04a441740f3899e20ba074c117105d039e095882e81c3048441740db840220ba06cc10d105d02b6056882e816702cc417407180e220ba000c001105d035e29580f4800f01ac00340d580060d72069c5ef220901f61fd807c819f0fec1f140cd87f60f7a065c42f1165032621488b2818312cc45940bf898222ca05ec4b5116502ee20888b28173186445940b587aa22ca058c61b116502be20b88b2814b1094459409f883e22ca04ec4231165023621088b280db1074459400780da22944398007113a154434188bf00631c2c45e400790e601b44528369006222f47378007109900c643981c900da22940c186e5126e041c046816b031614d48ac90fb0fa61f5c07587b10f9a3c7c1d2809d1f6618fc328851f116e43e41d38697116a14b4018409d818e14847ce8ee71166184c8698ce521f1001e2d787490fae39043e687d30f16409c0c185851cb20eac0a9882f0192001a046c06d114a21cc2d7884d0e921f5c7208d6b075620ba036c08d117a45643eb8e4110e616bc036889d013a21341d5817d15fe20ba04ec873011a062c45e81c90b0a38541ad88bf020a0e9470f406d8b5e0b5c7df806d109902560c88506811b21cc38588bf0b5e0fe444e8fbf00de2132044c5470e222c0c45e40879166132c4174085899222ca041c6cd247501ee37588bc80eb19fc34088bd00e7167405e406f80da1c4c77688ab0d520d6c8ed818d0fc61f5c3e687d3000614d40f086d906f6386415e83a503ae267c4ef86fb138618fc0f6878f1ae615cc2bb867f0c621afc2eb8613002a0e3435b82250c2101b644e806d0e2601bc03981e10fc606743eb896f0f9a166c6b9867f149e2292039c1e1039611cc3f187d301d63c7c47b81cd11c901be44e806f033a22e2037c06d0e26000c44e81e10b3601cc03786d90d9235cc14f8a650bae19fc2d487e30fae264c1aa800121f213fc87d406f80da1c4c03985430b36227403a806f0cfe483c27a86f3088a3bec2fa88a11ff901d64088e490fc501be036889d0a6a0e5c48483551f9d01b63858324808f04d4417404398ba0b8463640038006020c0218385038e086c0418043070a17cc04180870087011c049800300860692023c0030106071c0218e4b23c602ec3ce843f0f324652009cadf141a03fc5b54003808e010c041807500061abc0098e4b0abe1bbc049817300da13b40604003808e020c03a806f00f6000c2b5813d011a1bca001c04700de020c06680830302010c03a91e307120254041881f0e7215d43ce8799000622ca03dc03300862884044406f808e010c91c4047810601d4023838505d6210453486f30e2217cc037800b013a087c09e857a80df020c1c2807505d629a437987bd1082010c13682690baa02c4507907b037a291c10481d30a19010e0418043070a02d42f9807b00de1334052406f8e2202d40418043070a21c40418043070a209c05a807500f61bbc3de806f05d6011c057813d06061a547ca8085026a035c04f857b03d2081c2a4919c810b133403dc08300860e1403780af116637b4042807b01c2209c0658661017d02d60418043010f021c175407b87fe100c05f812b017101be02180830ca60e12021c0af01060494021806f0216392a037c043015e0494085804301e601d402180af024a01ba021c0af023a0494041807501a601ec049825d14fe030c3d386f300262b5401a8043080222cc63b875680f701d40418e4b00660604057811d12b6022450f813d1306049406986ef103e01ec209809b1f2902be04180af0c8902260418e4b00ea1b646b98089152502be06c80af01060352057c4c7016a020c057801300ea21043ce8468816b020c32240af81b2020c05a80af01ce036c06740e7810601d472582e51ae6287a06dc8390c85036604183d8814b09fc10d408985fa20e2043c07514d21bca03ac0890002166c2ce80871f2a01d405280d901b622cc07083ff010903863a386d081b7167403a80870b363e54052807b0112158c06c83d90226124c3f885cb0b9a370c385924c81b3167403a80870b363e54052807b011229fc08e864480f7124c21588b3019629fc03d8738814b167403a8597014a020445940cb810a) (ReplayFast.packedGroup 6 0x19541758645132e184c38787111b6a010401385c10aca159c84988bd117222fc024847d23861e3c050404991720abc42640278082003438882eb0146029445b88b5117a3cc445c40218cc2002200ac00b0012005400e84af00421984011cab915be043c0808ae480430054004800b003a12bc0108c3916ce03f4330810e804308ec00a80090016007425786610027004c087401d955a006600c82350476308a00cc00b1e6630e200ac00b001200543218019003a143c0528021187a06ec01d800b0012198432a8c41070a31146238c4d016e2f34247908108ee01fc61f402180120074052850f002a190c01081bb0076009c11886610caa0e146188c4d016e013c24783da803b0054321801d0042008c013c009184601243308655070a31a46358621004e111c8408b1e804f002435e85e9004e2fc463181b32102027c01d80b680930b5c176836703662fc2011c009002a00743308643046230b432a8385038e30c46198621004601248408c2b0bc2113487b87e70f96191c23a8477179606d406c4049816e03ec5e5804900fa02bc0f18918809f30cc6169081212630ac5e5848d089a0aea011c655186630c46168db5008200348468c2b2126113415d8bca8043006476c8c26803b002c004801d0cc2310200ec009002a00640058c3d183e278c4f08643070a071c62280930caa311c310801d06ce0d9416b81972022466c5668c3e803b278c4f081b303562fb480882ed0046466c35e844d187d006600580191872091460f4019847208cc61140158016005400e80df0031007600484af22c200b42f780a522fe1744330808f009203dc04c88cd1c3209c200cc009095e00b48b080150bde04f4010801d003203dc330808e803b0024466804b0039008600a800922c212bc413802d013e0274047804901ee006403c83d718be31fc63c8b6d00421e7c3c0401982c2061c0e040158012458401684af0bde034c00a8019011a013c057809d011e012407b8099151a0d940a180771c3215dc07290bb0911013e016804f0356012c466408d83760d92027d161027a17bc00ed01122fd00664f3801d12f100560048661001245841ad82f501a600b489884af011e012407b8099119a06440a480a5015e159c77b811f0b821c4a005c009001600643308014806700a40c6819700f202b200ccde9001100560718106801743a4004c08d0012002c0f280191e9e2d3409180e1038e013472583850126005426d8121024d006611e8231185d002e061804f00320234019800b231a2d34085400b80660234061804f0032002a045ce0704e1002e175804d005a3cf487583290116005413288ab001643441b58c87191a3224645866d0155022e026802d1e7a022c3968e03012a172c882408b865a0ca417588ab00160dac6468c8905c21bac44e88bd06020492019c0c3009e0064004808d00660bac0458099018a383406e85d11c624522019c033231a44c404b8255193a328463a809118ad030e02780090556191444c83d9012619a401981050185013e004804f02520a2c235823d1939013e04680090032013c79e80e9025a04ac63a412d847a30ec095c2e1113904a604680090032013c79e80e906020d1c094823d187631140488c37231a076c5b3409186e20242094cc9d18ea04a48c68c5706e2082c7ee412983b62dca00cc009011a146c0278f3d003203a6624823d1941006604682f500120064362867f05ea382c027802d01d232745b98c910dd6114c45e8f7502522fe427c81748253051483340e9847a2d9c61f8c450dd6051c26e84e507620d1a00cc08d05ea0024019821d0b960064074804f809e095417140e98b9e172c0df404f988608ec57340198012023400c84f7068e0bc444e40198366372a004c08d18ce00248228c39046e308c00c8c4b0c8a3cf46368c690c4603a462e9033009d03a600c8f3d18da31a43758c4b00860bd479e88bd1dee0ac41af404385ea22ac166836d0642318200ccf3d18da00b44b08c6907b22dac37588bd0086006417a86e11c1613e40e88c631eea0faa00cc8ab18da31a437588bd1dee279c4f48c5d06d6318407486f309a21b4c427800f077210c40ca801881d331b437588bd0b3a166c7ca8c6308a622d2021cf3d18da31a437588bd00ba0d146b98e630afa165c2cd8f9518c6114c49188c303a213941d8830103661e5c02188508013279c4f4808d01c231740048329065a042c630836b1156357474d80e903ca0134093d0d1024e0e12074c96118d20f6413280dd01163cf4636807b9ae601ea06ec053214a428c90280ff0cd100260708c5d011a43ac1138765018a0794045800918d603744b0913118d240cc6368621009d038604683230a3643ac0f240dd845a0adc3ce922901ba01441b2408d825202346338c5f04ae2b7c07480e0825304a43e08c7d047a30f2094cc67078a317a074c08d214e00b4026807900fa01444f3802ba1d6063401540e1811a319c62f825715be090461c804d21a219a430b803e811b429c094808d04a608f430a8c3d009a04ac8688669190203a4070810517a22db484c827718f104ae853808d04a61854016823d187a01344f789f100f201f4028812b011a094c11e8c3d1c061852046c129214e31f4128823915ce310c026822b005a182c3348c9f011a03a4070810517ae2dcc84c82771921))) (q (q (ReplayFast.packedGroup 6 0x13542958d590fa61f5c3e6801900462274001851300a206ec00e807514f200844528a4511560e6c01840039176000c00588a51ab21f5c3e69170801722ec1ee88730392001445a8023113a00646ac87d50ea20054426800b014642a476890b48017000c45d83dd10e6072400288b50046227400c8d590faa361c00a884d0016044c70e814b21dd002e00b800f01ce11b2001c8bb07ba21cc0e48005116a008c44e801909ba005442688bd003e052c0018027114a387408980e701ea01dc038811d00160e12013cd590fae1f342958cb1117e07dc039400391760f7443981c9000a22d445e801f029e056c0a580030046227400c8d590fa603ac2958015109a42a405b8e1d114a060c7c58f3707461be43c6401f9ab21f543a88585003e077a011cd590faa1d442c2815d0d0e077c45e801f8146035a00cc3dd117635643ea8d870fa6001445a8015109a21cc00c8113003e008c45f8d57114a1b0437140239ab21f5c3e6852b033a01d444e86c11e1a229200fc019117635643eb87a50f9a001445a8015109a014400e84a700ea399200cc3dd117635643eb87cd0fa614ac26a8005116a167c00a884d10e600642898051033a227400e807514f20efc01088a506b6291400f90b3016d00860c186ab07fa1f1200fc11902960d6c52281bd11560e6c45e859d023a11c407c81b0803b22ec1ee8873002a21346ac87d3117e355c02740199176001445a8019003e22ec45e839f113a35643eb87cd002a213401c801c803f22ec00a884d000a22d400c8d590fae1f3400180b701ae052c0ae889d0bce00767ce88a4803302fc00c80030b3a047405b8725035a1bca00cc0bf117a0e8405b846d117a005e1df8a8e801717d40674005802a21341ee88731176111c0028493094a128424b807700a222dc000805901920efc3f1800b117203bc7ca8a8f006a035445e400b8fa603ac00388ab039a3e2c45f88a50e1600f42aa40058016001402e88bb0b0a0f742db87d51b0e1d4443981c90b3e00544268019117214ac00b8051003a077c71484e90cfe0efc22584531ce61b9c45e80a300a2000401f811701aa011c34c8c1b01621cbc0e28aa705d600dc44b81611fd5007600c88b90a5616142db87d70f9a21cc0a5815d113a179c4528cb1117e1c2c8b888bc802f004c2c285b70faa361c3d5806100be3cb41e08a8503b6053c22c86eb08ae177c21b84390e361c5a007c0010011002e00288bb0b0a0f742db87d30f6203ac43981c90226102c033800b018222da002c8bb0b0a0f742db87df0e760014089800f2015001645d858507ba16dc3ea8d8710e6072400a884d003a002c00c88b90a56007c592801712da001457c896905ba2274351835b0372229487f831d1fad007e45d83dd002a213400c88b90016111c03b90a9019a3cb41e08114803b22ec2c28015109a00fc07f88b70b060f0445c8019800e22ac1a4900c802b066445d806b0e92081c3e980eb10e6409c063806b10e6072400482a90002197403190c10b6222dc55788b48027000c0c54011801a22da005c0130016392c3318019002a002c0098487000227ec4fe801100520074026898b044e08ac03e80510066183200ec0131f25006600c800b0026053200cc0090016004c1528013000200d400c801f003a01f200fc0130032325461689fb13fa01b400f8f93049a089c54e832d18f5007e009801d809a3e4a00cc013185a32541278ae48027002c2988013192a198c00440138012325c14d8b71001631540098375191d004e0048013005a27ec00e8c7b04823104026800100fa01e4036802a8027002414d8b7115ca004c5ea801918f6007c12b8c94803f37a411f8c408033002414d8b71003a00540698018803b002414d8b710bea441400cc1db17ed005664a8ae500b6323a009c0c701e20432005c00b0026023c000801503d60a5200ac00b16e2004c5ea808f000203c45728011992e25145b88c2d003e0004331865d192a326431080111936005435e8f93049a0b74026822718f60c8c6394015992a30b422389bf005e18a45fb82ed1f26093444e804d044e31ec1ad80788023178c37587e10021004e0058b71001e31940008c9705260a543318c95185a02647c9824f00a6031457292051c62022a007c2a90011002e0048297001637d423f400b852e310423f8eb10a6632541218ae48013002400580150c8a003c02e8019003a0084009823b186e3104081810f016622348988c4505ea31240488c3a80270084004800f0032007402e80150026008c44688ab18d20c0c17a8c6d03da01ea011c01518960074007801906d2010c819401d801e002c00e823b04a230f200ec00f001630e411f8c5e801f0054322800b001200840078add003a2b7c56d8023047222345718ae906060bd4575809115c1003e01080150c8a002432a8e4b132e0bac0e385ef027a009c0248c4d008a00ec03c80a5015e02e4007804b1096149c86485410e2a2974743867109b21c4a022c01500160bac32280090c2602dc84088b511762c7c2c080450102125c05e88b6808b14d42da87d70f9a3b9c62a8c41191e326464b8bd5047218942fe85e1008a401435383ae8093009c00486550c2622ec29a8049117a1c2c45f83dd10e632c4027c06f1149012645d85350dca3da438987d70f9a3b9c452839b227e22aa013c0150012) (ReplayFast.packedGroup 5 0x1e1a280150022000c1ad8007117a02143878009035206dc2dd80170032026c9108d9f017644da00ccf83000600340008005003200743a58935124e006c497401d91e223b4477801b89aa0b4a00cc003001a22144408883111638dc2d0808303f2202200bc52106b6015c0d781b70192032c82f88251f2a19e200ac015004a000a00ac00510e6005c154800101a222da008c001000600642c9853f000a00440048111098a05ac4d180150a064822008c2a90002003c00181090021006600288730c2e00040338007117a000c020800b0d022fbc45a400b8006010400688c31f9624a2000c015116a000c38788bf0006007400f86a900020efc005400180060074354801f0002002e50b89ad0cfe052c1ac90e5001d000600f835900061c4445e801b1eae000400f8019086a163c002800b0eb61eb401084548017000c00e800b003d006e001801d003e208c005c11b001d000600d801f0006021c29e8711117a0004005809f0cd20d6431f86eb1685002e001801b010e1aa400f853d000200640058005004e18fc7e6861306b21b1c403880901d61eac21a858f0046028c22b802188ee0082013c003003a1c4445e801f1eae208c00783590235008e02380c700433cfc439401f8006002c054884c803b000c3878003001602a445c884d000a21cc0e48015116a468c00c88bf2476135474b86cd1f51006e00a80190006002c054800510e6213445a817d092a01a429d8617161e445200cc8b7002f0034001400f800a21ca005c00301e600140018db5002a468c43988b51172001c45e800b00ba000c00688b70d02006c42680770c2e0e52005c005002a22d400388bd000636d445c800b01460e8405680b3001a000445b81071e6203b402b805501dd002e000810e800b002c00c8005002e000c38888bd114a003c7f4884c8033002c0798002802f000c06d8db51171005602080028017000c00581ff00ca22e4007c0030e2222f4387839b117e05ec455400b8006010400680050016003c4008a1702960efc42688b5114a22dc24c81a0801f000c02087111e0e001433f80030b2614fc020800d109a22d445288b702fe1264053843506a21aac3ae8ea10f5a44aa005c005000622e442688a502fe0d4452c923a800b002c002884d0006003c45c815707363a5c45587c31c620ae40bc80da801f002c00180150d2e003a00ac0030b2614fc002884d09e2000c50b80b5001f459c8ab400ba476000a003c711000500160ca80030a8e07fc564835b1d3e22e445f9089074a0222001c8bb07ba21cc00188b9000e22ac77688bf0062001c8ab4003800a22d41ee8873039222ec2cf8015109a)) (q (ReplayFast.packedGroup 1 0x3c004800709aa22d416988b68013000c0068001116a0a1c45b40078006003449488c30016126416980d104a22a0a002c0150002001400381110011) (ReplayFast.packedGroup 0 0x83270005000600980030082004400280030e2222f4042800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29015 : (runProg 6 (evenMask 217) (s29015,get4 s29015 0) p29015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h32 h64 h78 h84 h87 h96 h118 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4381 u23 23) u32 32) u87 87) u96 96)
  have u81 := (R (R (R (R Z4382 u23 23) u32 32) u87 87) u96 96)
  have u33 := (R (R (R (R Z4383 u23 23) u32 32) u87 87) u96 96)
  have u97 := (R (R (R (R Z4384 u23 23) u32 32) u87 87) u96 96)
  have u20 := (R (R (R (R (R Z5330 u23 23) u32 32) u84 84) u87 87) u96 96)
  have u60 := (R (R (R (R (R Z5548 u23 23) u32 32) u87 87) u96 96) u124 124)
  have good : Claims4 f s29015 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z812,(R Z6276 u16 16),Z812,Z812⟩,⟨Z1850,Z7192,Z1850,Z1850⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z192 u84 84),(R (R Z5269 u32 32) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u30 Z1104 30),Z6542,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2034,(R Z7359 u16 16),Z2034,Z2034⟩,(R u60 Z2958 60)⟩,⟨⟨Z369,(R (R Z5710 u32 32) u96 96),Z369,Z369⟩,⟨Z1347,Z6791,Z1347,Z1347⟩,⟨(R u43 Z2216 43),Z7571,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u43 Z528 43),Z6046,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1505,Z6936,Z1505,Z1505⟩,(R u45 Z2331 45),Z3550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z6340,Z936,Z936⟩,⟨Z1881,(R Z7294 u16 16),Z1881,Z1881⟩,(R u49 Z2682 49)⟩,⟨⟨Z244,(R (R Z5519 u23 23) u87 87),Z244,Z244⟩,⟨(R Z1144 u118 118),(R Z6638 u118 118),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2060,(R Z7390 u16 16),Z2060,Z2060⟩,Z2997⟩,⟨⟨Z392,(R (R Z5762 u32 32) u96 96),Z392,Z392⟩,⟨Z1387,(R Z6825 u118 118),Z1387,Z1387⟩,⟨(R u107 Z2238 107),(R Z7663 u118 118),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3324⟩,⟨⟨(R Z588 u16 16),Z6112,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 (R u14 Z1539 14) 30),Z6977,(R u30 (R u14 Z1539 14) 30),(R u30 (R u14 Z1539 14) 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3652⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4861 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z998 20),Z6410,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 Z1930 109),(R Z7314 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2801⟩,⟨⟨(R Z297 u78 78),(R (R Z5559 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1284,Z6724,Z1284,Z1284⟩,⟨Z2088,Z7428,Z2088,Z2088⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z5802,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R Z6870 u118 118),Z1411,Z1411⟩,⟨(R u107 Z2270 107),Z7798,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3418⟩,⟨⟨Z614,Z6178,Z614,Z614⟩,⟨Z1742,(R Z7027 u118 118),Z1742,Z1742⟩,Z2483,Z3712⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z5012 u32 32) u96 96),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R (R Z1065 u17 17) u23 23),Z6464,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1976,(R Z7335 u16 16),Z1976,Z1976⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z344,Z5630,Z344,Z344⟩,⟨(R u30 Z1314 30),(R Z6768 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2173,Z7474,Z2173,Z2173⟩,(R u109 Z3150 109)⟩,⟨⟨Z488,Z5992,Z488,Z488⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z6913 u118 118),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u109 Z2314 109),Z3467⟩,⟨⟨Z724,(R Z6238 u16 16),Z724,Z724⟩,⟨(R Z1780 u97 97),Z7131,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u49 Z2528 49),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z6286 u16 16),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1859,Z7227,Z1859,Z1859⟩,(R u113 Z2613 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z5275 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1109 30),Z6552,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2043,(R (R Z7373 u16 16) u118 118),Z2043,Z2043⟩,Z2971⟩,⟨⟨(R Z378 u16 16),(R (R Z5716 u32 32) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1354 u94 94),Z6800,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2225 43),Z7576,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3263⟩,⟨⟨(R u107 Z545 107),Z6062,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1510,Z6944,Z1510,Z1510⟩,(R u45 Z2335 45),Z3561⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4741 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z6362,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨Z1885,(R Z7299 u16 16),Z1885,Z1885⟩,(R u113 Z2719 113)⟩,⟨⟨(R u14 Z267 14),(R (R Z5531 u23 23) u87 87),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1201,Z6666,Z1201,Z1201⟩,⟨(R Z2072 u56 56),Z7403,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z396,(R (R Z5768 u32 32) u96 96),Z396,Z396⟩,⟨Z1391,Z6842,Z1391,Z1391⟩,⟨Z2242,(R Z7678 u118 118),Z2242,Z2242⟩,Z3331⟩,⟨⟨Z597,Z6130,Z597,Z597⟩,⟨Z1585,Z6994,Z1585,Z1585⟩,(R u109 (R u107 Z2419 107) 109),Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1002 20),Z6426,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1949,(R Z7318 u16 16),Z1949,Z1949⟩,(R u120 Z2815 120)⟩,⟨⟨Z302,(R (R Z5576 u23 23) u87 87),Z302,Z302⟩,⟨Z1293,Z6729,Z1293,Z1293⟩,⟨(R u120 Z2092 120),Z7434,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z455,Z5907,Z455,Z455⟩,⟨Z1416,Z6875,Z1416,Z1416⟩,⟨(R u107 Z2277 107),(R Z7823 u118 118),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3436⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z6188,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1754 u33 33),Z7051,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3722⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5019 u32 32) u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1089 u81 81) u87 87),(R Z6480 u118 118),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R Z1990 u118 118),(R (R Z7339 u16 16) u118 118),(R Z1990 u118 118),(R Z1990 u118 118)⟩,(R u120 (R Z2889 u118 118) 120)⟩,⟨⟨(R Z350 u87 87),Z5661,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1320 30),(R (R Z6775 u16 16) u118 118),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2177,Z7480,Z2177,Z2177⟩,(R u30 Z3167 30)⟩,⟨⟨Z500,Z6006,Z500,Z500⟩,⟨Z1466,(R Z6919 u16 16),Z1466,Z1466⟩,(R u109 Z2319 109),Z3495⟩,⟨⟨Z752,(R Z6248 u16 16),Z752,Z752⟩,⟨(R u43 Z1789 43),(R Z7163 u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2532 49),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z908 u17 17),Z6302,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1866,Z7238,Z1866,Z1866⟩,Z2626⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z5421 u23 23) u32 32) u87 87) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1113 30),Z6562,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2048,(R Z7378 u16 16),Z2048,Z2048⟩,Z2989⟩,⟨⟨Z382,Z5741,Z382,Z382⟩,⟨(R Z1359 u94 94),Z6806,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2229 107),(R Z7614 u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u107 Z554 107),Z6082,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1516 u94 94),Z6961,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u45 (R u14 Z2339 14) 45),Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4818 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z990 20),Z6382,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1889,(R (R Z7303 u16 16) u118 118),Z1889,Z1889⟩,(R Z2731 u118 118)⟩,⟨⟨Z283,(R (R Z5541 u23 23) u87 87),Z283,Z283⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),Z6682,(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2080,Z7408,Z2080,Z2080⟩,(R u107 Z3041 107)⟩,⟨⟨Z400,(R (R Z5774 u32 32) u96 96),Z400,Z400⟩,⟨Z1397,Z6846,Z1397,Z1397⟩,⟨(R u43 Z2246 43),Z7749,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3390⟩,⟨⟨Z604,Z6145,Z604,Z604⟩,⟨Z1611,Z6999,Z1611,Z1611⟩,(R Z2456 u64 64),Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4981 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1006 20),(R Z6436 u118 118),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1959,(R Z7324 u16 16),Z1959,Z1959⟩,(R u120 Z2821 120)⟩,⟨⟨Z309,(R (R Z5608 u32 32) u96 96),Z309,Z309⟩,⟨(R Z1304 u81 81),Z6743,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2097,Z7448,Z2097,Z2097⟩,(R u45 Z3121 45)⟩,⟨⟨Z469,(R Z5966 u16 16),Z469,Z469⟩,⟨(R u60 Z1423 60),Z6889,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2301 45),Z3452⟩,⟨⟨(R u109 Z659 109),Z6204,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1769,(R Z7058 u16 16),Z1769,Z1769⟩,(R u113 Z2511 113),Z3756⟩⟩,⟨⟨⟨Z178,(R (R Z5224 u23 23) u87 87),Z178,Z178⟩,⟨(R (R Z1094 u81 81) u87 87),Z6496,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R Z1994 u118 118),(R Z7345 u16 16),(R Z1994 u118 118),(R Z1994 u118 118)⟩,(R u113 Z2921 113)⟩,⟨⟨Z354,(R (R Z5666 u32 32) u96 96),Z354,Z354⟩,⟨(R u30 Z1326 30),Z6781,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2202,Z7525,Z2202,Z2202⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z507 u78 78),(R Z6014 u118 118),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1471 30),(R Z6926 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u109 Z2323 109),Z3506⟩,⟨⟨Z764,(R Z6256 u16 16),Z764,Z764⟩,⟨(R u107 Z1819 107),(R Z7176 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2556 113),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z6320,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1875,Z7255,Z1875,Z1875⟩,(R u120 Z2660 120)⟩,⟨⟨(R u65 Z232 65),Z5475,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,Z6620,Z1127,Z1127⟩,⟨Z2053,(R Z7385 u16 16),Z2053,Z2053⟩,(R Z2993 u124 124)⟩,⟨⟨Z387,(R (R Z5756 u32 32) u96 96),Z387,Z387⟩,⟨Z1364,(R Z6814 u118 118),Z1364,Z1364⟩,⟨(R u107 Z2234 107),Z7633,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3320⟩,⟨⟨Z565,Z6090,Z565,Z565⟩,⟨(R u30 (R u14 Z1527 14) 30),Z6971,(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,(R u109 Z2360 109),Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4839 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z994 20),Z6394,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u45 Z1899 45),(R Z7308 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2757 u56 56)⟩,⟨⟨Z292,(R (R (R (R Z5545 u23 23) u32 32) u87 87) u96 96),Z292,Z292⟩,⟨(R Z1278 u17 17),(R Z6715 u16 16),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2084,(R Z7419 u118 118),Z2084,Z2084⟩,(R Z3047 u124 124)⟩,⟨⟨Z404,(R (R Z5782 u32 32) u96 96),Z404,Z404⟩,⟨Z1407,Z6863,Z1407,Z1407⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7759 u118 118),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3395⟩,⟨⟨Z610,(R Z6156 u118 118),Z610,Z610⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z7018 u118 118),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,(R u128 Z2473 128),Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5002 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1015 20),Z6452,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1966,(R (R Z7328 u16 16) u118 118),Z1966,Z1966⟩,(R u120 Z2873 120)⟩,⟨⟨Z331,(R (R Z5612 u32 32) u96 96),Z331,Z331⟩,⟨(R u30 Z1308 30),(R Z6764 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7464 u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z475,Z5982,Z475,Z475⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6901 u16 16),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u45 Z2310 45),Z3462⟩,⟨⟨(R u30 (R u14 Z677 14) 30),Z6222,(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1774,Z7070,Z1774,Z1774⟩,Z2522,Z3761⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5234 u23 23) u87 87),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1099,Z6516,Z1099,Z1099⟩,⟨Z2017,(R Z7355 u16 16),Z2017,Z2017⟩,(R u113 Z2934 113)⟩,⟨⟨Z360,Z5678,Z360,Z360⟩,⟨Z1337,Z6787,Z1337,Z1337⟩,⟨Z2206,Z7552,Z2206,Z2206⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z511 u78 78),(R Z6038 u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1475 30),(R Z6930 u16 16),(R u30 Z1475 30),(R u30 Z1475 30)⟩,(R u109 Z2327 109),Z3522⟩,⟨⟨Z775,(R Z6269 u16 16),Z775,Z775⟩,⟨(R Z1833 u97 97),(R Z7183 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2576 49),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3848,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z821,(R (R Z6278 u16 16) u118 118),Z821,Z821⟩,⟨Z1853,Z7196,Z1853,Z1853⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z193 u84 84),(R (R Z5270 u32 32) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1105,Z6545,Z1105,Z1105⟩,⟨Z2035,(R Z7360 u16 16),Z2035,Z2035⟩,(R u60 Z2959 60)⟩,⟨⟨Z372,(R (R Z5711 u32 32) u96 96),Z372,Z372⟩,⟨Z1348,Z6794,Z1348,Z1348⟩,⟨(R u43 Z2222 43),Z7572,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u43 Z531 43),Z6050,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1506,Z6940,Z1506,Z1506⟩,(R u45 Z2332 45),Z3553⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z962 u17 17) u23 23),Z6350,(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨Z1882,(R Z7295 u16 16),Z1882,Z1882⟩,(R u49 Z2688 49)⟩,⟨⟨Z247,(R (R Z5521 u23 23) u87 87),Z247,Z247⟩,⟨(R (R Z1145 u94 94) u118 118),Z6646,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z2062,(R (R Z7393 u16 16) u118 118),Z2062,Z2062⟩,(R Z2998 u124 124)⟩,⟨⟨Z393,(R (R Z5763 u32 32) u96 96),Z393,Z393⟩,⟨Z1388,Z6829,Z1388,Z1388⟩,⟨(R u107 Z2239 107),Z7667,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3325⟩,⟨⟨(R Z590 u16 16),Z6118,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u30 Z1541 30) u32 32),(R Z6978 u118 118),(R (R u30 Z1541 30) u32 32),(R (R u30 Z1541 30) u32 32)⟩,(R u45 (R u43 Z2394 43) 45),Z3653⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4863 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z999 20),Z6418,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z1931 109),(R Z7315 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2804⟩,⟨⟨(R Z298 u78 78),(R (R Z5560 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1286,Z6725,Z1286,Z1286⟩,⟨(R u120 Z2089 120),Z7429,(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z437 65),Z5816,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,Z6871,Z1412,Z1412⟩,⟨(R u107 Z2272 107),Z7803,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3432⟩,⟨⟨Z615,Z6180,Z615,Z615⟩,⟨Z1745,Z7028,Z1745,Z1745⟩,(R u49 Z2492 49),Z3715⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5013 u32 32) u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1067 u17 17),Z6466,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1982,(R Z7336 u16 16),Z1982,Z1982⟩,(R u128 (R u120 Z2884 120) 128)⟩,⟨⟨(R Z347 u87 87),Z5641,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1317,(R Z6769 u16 16),Z1317,Z1317⟩,⟨Z2174,(R Z7475 u118 118),Z2174,Z2174⟩,(R u109 Z3151 109)⟩,⟨⟨Z489,Z6000,Z489,Z489⟩,⟨(R (R Z1463 u84 84) u124 124),Z6915,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u109 Z2315 109),Z3488⟩,⟨⟨(R Z746 u16 16),(R Z6240 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1781 u97 97),Z7158,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u49 Z2529 49),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z828 u96 96),Z6296,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1861,Z7228,Z1861,Z1861⟩,(R u113 Z2614 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z5276 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1110 30),(R Z6554 u118 118),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2044,(R Z7374 u16 16),Z2044,Z2044⟩,Z2978⟩,⟨⟨(R Z379 u16 16),Z5717,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1355 u94 94),Z6801,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2226 107),(R Z7593 u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u107 Z547 107),Z6064,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1513 u94 94),Z6953,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 (R u14 Z2336 14) 45),Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4745,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z6364,(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨Z1886,(R Z7300 u16 16),Z1886,Z1886⟩,(R u113 Z2720 113)⟩,⟨⟨Z270,(R (R (R (R Z5532 u23 23) u32 32) u87 87) u96 96),Z270,Z270⟩,⟨(R u20 Z1213 20),(R Z6674 u118 118),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2076,Z7405,Z2076,Z2076⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z397,(R (R Z5769 u32 32) u96 96),Z397,Z397⟩,⟨Z1393,Z6843,Z1393,Z1393⟩,⟨(R u43 Z2243 43),(R Z7683 u118 118),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3339⟩,⟨⟨Z599,Z6132,Z599,Z599⟩,⟨Z1588,Z6995,Z1588,Z1588⟩,(R u109 (R u107 Z2420 107) 109),Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4870,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1003 20),Z6428,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1950,(R Z7320 u16 16),Z1950,Z1950⟩,(R u120 Z2816 120)⟩,⟨⟨Z304,(R (R Z5586 u23 23) u87 87),Z304,Z304⟩,⟨Z1299,(R Z6732 u16 16),Z1299,Z1299⟩,⟨Z2093,Z7438,Z2093,Z2093⟩,Z3105⟩,⟨⟨Z459,Z5954,Z459,Z459⟩,⟨(R u60 Z1417 60),Z6876,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2294 u124 124),(R Z7833 u118 118),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3437⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z6190,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1755 u33 33),(R Z7053 u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2506 113),Z3733⟩⟩,⟨⟨⟨Z172,(R (R Z5020 u32 32) u96 96),Z172,Z172⟩,⟨(R (R Z1090 u81 81) u87 87),Z6484,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1991,(R Z7340 u16 16),Z1991,Z1991⟩,Z2893⟩,⟨⟨(R Z351 u87 87),(R (R Z5663 u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1322,(R Z6777 u16 16),Z1322,Z1322⟩,⟨Z2178,(R Z7484 u118 118),Z2178,Z2178⟩,(R u30 Z3176 30)⟩,⟨⟨Z501,Z6007,Z501,Z501⟩,⟨(R u30 Z1467 30),(R Z6920 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u109 Z2320 109),Z3496⟩,⟨⟨Z753,(R Z6250 u16 16),Z753,Z753⟩,⟨(R u43 Z1802 43),(R Z7173 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2550 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z6304,Z926,Z926⟩,⟨Z1867,Z7242,Z1867,Z1867⟩,Z2628⟩,⟨⟨(R u65 Z226 65),(R (R Z5423 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1115 30),Z6604,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2049,(R (R Z7379 u16 16) u118 118),Z2049,Z2049⟩,Z2990⟩,⟨⟨Z384,(R (R Z5753 u32 32) u96 96),Z384,Z384⟩,⟨Z1360,Z6808,Z1360,Z1360⟩,⟨(R u107 Z2230 107),(R Z7619 u118 118),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩,⟨⟨(R u107 Z556 107),Z6084,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1517 u94 94),Z6965,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2356 109),Z3604⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4819 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z991 20),Z6384,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1890,(R Z7304 u16 16),Z1890,Z1890⟩,Z2742⟩,⟨⟨Z285,(R (R (R (R Z5542 u23 23) u32 32) u87 87) u96 96),Z285,Z285⟩,⟨Z1254,(R Z6690 u118 118),Z1254,Z1254⟩,⟨(R u120 Z2081 120),Z7411,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u107 Z3042 107)⟩,⟨⟨Z401,(R (R Z5777 u32 32) u96 96),Z401,Z401⟩,⟨Z1399,Z6856,Z1399,Z1399⟩,⟨(R u43 Z2247 43),Z7754,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3392⟩,⟨⟨Z605,Z6146,Z605,Z605⟩,⟨Z1614,Z7011,Z1614,Z1614⟩,(R Z2457 u16 16),Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4992 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1007 20),Z6438,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1962,(R Z7325 u16 16),Z1962,Z1962⟩,(R Z2839 u87 87)⟩,⟨⟨(R Z323 u23 23),(R (R Z5609 u32 32) u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1305 u81 81),(R Z6748 u16 16),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2102,(R Z7449 u118 118),Z2102,Z2102⟩,(R u109 Z3134 109)⟩,⟨⟨(R u14 Z470 14),Z5972,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u20 Z1427 20),Z6891,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u45 Z2306 45),Z3454⟩,⟨⟨(R u109 Z660 109),Z6206,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1770,(R Z7060 u16 16),Z1770,Z1770⟩,(R u113 Z2512 113),Z3758⟩⟩,⟨⟨⟨Z180,(R (R (R (R Z5225 u23 23) u32 32) u87 87) u96 96),Z180,Z180⟩,⟨Z1095,Z6506,Z1095,Z1095⟩,⟨(R Z1995 u118 118),(R Z7347 u16 16),(R Z1995 u118 118),(R Z1995 u118 118)⟩,(R u113 Z2924 113)⟩,⟨⟨Z356,(R (R Z5667 u32 32) u96 96),Z356,Z356⟩,⟨Z1327,Z6783,Z1327,Z1327⟩,⟨Z2203,Z7526,Z2203,Z2203⟩,(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R Z508 u78 78),(R Z6016 u118 118),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1472 30),(R Z6927 u16 16),(R u30 Z1472 30),(R u30 Z1472 30)⟩,(R u109 Z2324 109),Z3512⟩,⟨⟨Z772,(R Z6262 u16 16),Z772,Z772⟩,⟨(R u107 Z1827 107),(R Z7177 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2557 113),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z6332,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1876,(R Z7279 u118 118),Z1876,Z1876⟩,(R u120 Z2666 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z5510 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,Z6624,Z1133,Z1133⟩,⟨Z2054,(R Z7386 u16 16),Z2054,Z2054⟩,(R Z2994 u124 124)⟩,⟨⟨Z389,(R (R Z5759 u32 32) u96 96),Z389,Z389⟩,⟨Z1366,Z6819,Z1366,Z1366⟩,⟨(R u107 Z2235 107),Z7646,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3321⟩,⟨⟨Z579,Z6094,Z579,Z579⟩,⟨(R u30 (R u14 Z1529 14) 30),Z6972,(R u30 (R u14 Z1529 14) 30),(R u30 (R u14 Z1529 14) 30)⟩,(R u109 Z2361 109),Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4849 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z995 20),Z6396,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u109 Z1918 109),(R Z7309 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2759⟩,⟨⟨(R Z294 u78 78),(R (R (R (R Z5546 u23 23) u32 32) u87 87) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1279 u17 17),Z6716,(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨(R u120 Z2085 120),Z7424,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u60 Z3067 60)⟩,⟨⟨Z405,(R (R Z5788 u32 32) u96 96),Z405,Z405⟩,⟨Z1408,Z6864,Z1408,Z1408⟩,⟨(R u43 Z2251 43),Z7761,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3399⟩,⟨⟨Z611,Z6162,Z611,Z611⟩,⟨(R (R Z1623 u87 87) u96 96),Z7022,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R u128 Z2477 128),Z3707⟩⟩,⟨⟨⟨Z139,Z5003,Z139,Z139⟩,⟨Z1042,Z6454,Z1042,Z1042⟩,⟨Z1967,(R Z7330 u16 16),Z1967,Z1967⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z333,(R (R Z5615 u32 32) u96 96),Z333,Z333⟩,⟨Z1311,(R Z6765 u16 16),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7468,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u14 Z477 14),Z5984,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1442,Z6905,Z1442,Z1442⟩,(R u45 Z2311 45),Z3463⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z6226,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1775,Z7077,Z1775,Z1775⟩,(R u49 Z2523 49),Z3762⟩⟩,⟨⟨⟨Z189,(R (R Z5237 u32 32) u96 96),Z189,Z189⟩,⟨(R u30 Z1100 30),(R Z6518 u118 118),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2018,(R Z7356 u16 16),Z2018,Z2018⟩,(R u113 Z2937 113)⟩,⟨⟨Z363,Z5685,Z363,Z363⟩,⟨Z1341,Z6788,Z1341,Z1341⟩,⟨(R u43 Z2212 43),(R Z7553 u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3235 u64 64)⟩,⟨⟨Z512,(R Z6040 u16 16),Z512,Z512⟩,⟨Z1477,Z6932,Z1477,Z1477⟩,(R u109 Z2328 109),Z3525⟩,⟨⟨Z776,(R Z6270 u16 16),Z776,Z776⟩,⟨Z1837,(R (R Z7184 u16 16) u118 118),Z1837,Z1837⟩,(R u49 Z2579 49),Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z6280 u16 16) u118 118),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1856,Z7200,Z1856,Z1856⟩,(R u113 Z2605 113)⟩,⟨⟨Z194,(R (R Z5271 u32 32) u96 96),Z194,Z194⟩,⟨(R u30 Z1106 30),Z6546,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2038,(R Z7371 u16 16),Z2038,Z2038⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z375 u16 16),(R (R Z5712 u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1349,Z6796,Z1349,Z1349⟩,⟨(R u43 Z2223 43),Z7573,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u43 Z532 43),Z6054,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1507,Z6941,Z1507,Z1507⟩,(R u45 (R u14 Z2333 14) 45),Z3557⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,Z6356,Z982,Z982⟩,⟨Z1883,(R Z7296 u16 16),Z1883,Z1883⟩,(R u49 Z2694 49)⟩,⟨⟨(R u14 Z261 14),(R (R (R (R Z5522 u23 23) u32 32) u87 87) u96 96),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z6658 u118 118),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z2064,Z7399,Z2064,Z2064⟩,Z2999⟩,⟨⟨Z394,(R (R Z5766 u32 32) u96 96),Z394,Z394⟩,⟨Z1389,Z6833,Z1389,Z1389⟩,⟨(R u107 Z2240 107),(R Z7669 u118 118),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3326⟩,⟨⟨(R Z591 u16 16),Z6122,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,Z6980,Z1572,Z1572⟩,(R u45 (R u43 Z2395 43) 45),Z3654⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4866 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1000 20),Z6420,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1939 u97 97),(R (R Z7316 u16 16) u118 118),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R Z299 u78 78),(R (R Z5565 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1287,Z6726,Z1287,Z1287⟩,⟨Z2090,(R Z7430 u118 118),Z2090,Z2090⟩,(R u60 Z3076 60)⟩,⟨⟨(R u65 Z440 65),Z5838,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z6872,Z1413,Z1413⟩,⟨(R u107 Z2273 107),(R Z7804 u118 118),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3433⟩,⟨⟨Z616,Z6182,Z616,Z616⟩,⟨Z1748,Z7029,Z1748,Z1748⟩,(R u49 Z2495 49),Z3716⟩⟩,⟨⟨⟨Z159,(R (R Z5015 u32 32) u96 96),Z159,Z159⟩,⟨Z1076,Z6476,Z1076,Z1076⟩,⟨Z1984,(R Z7337 u16 16),Z1984,Z1984⟩,(R u120 Z2885 120)⟩,⟨⟨Z348,(R (R Z5653 u32 32) u96 96),Z348,Z348⟩,⟨(R u30 Z1318 30),(R Z6773 u16 16),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2175,Z7477,Z2175,Z2175⟩,Z3158⟩,⟨⟨Z495,Z6002,Z495,Z495⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z6917 u16 16),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,(R u109 Z2316 109),Z3491⟩,⟨⟨(R Z747 u16 16),(R Z6242 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1782 u97 97),(R Z7159 u118 118),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u49 Z2530 49),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z6298,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1862,(R Z7234 u118 118),Z1862,Z1862⟩,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z213 1),(R (R Z5418 u23 23) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1111,(R Z6556 u118 118),Z1111,Z1111⟩,⟨Z2046,(R Z7375 u16 16),Z2046,Z2046⟩,Z2979⟩,⟨⟨Z380,Z5723,Z380,Z380⟩,⟨(R Z1356 u94 94),(R Z6802 u118 118),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2227 107),Z7612,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u107 Z548 107),Z6074,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1514 u94 94),Z6954,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 Z2337 45),Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4770 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z6372,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1887,(R Z7301 u16 16),Z1887,Z1887⟩,(R u113 Z2725 113)⟩,⟨⟨Z276,(R (R Z5536 u23 23) u87 87),Z276,Z276⟩,⟨(R (R (R Z1225 u23 23) u32 32) u56 56),(R Z6676 u118 118),(R (R (R Z1225 u23 23) u32 32) u56 56),(R (R (R Z1225 u23 23) u32 32) u56 56)⟩,⟨Z2077,Z7406,Z2077,Z2077⟩,(R u43 Z3018 43)⟩,⟨⟨Z398,(R (R Z5772 u32 32) u96 96),Z398,Z398⟩,⟨Z1394,(R Z6844 u118 118),Z1394,Z1394⟩,⟨(R u43 Z2244 43),Z7695,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3341⟩,⟨⟨Z602,Z6140,Z602,Z602⟩,⟨Z1591,Z6996,Z1591,Z1591⟩,(R u109 (R u107 Z2421 107) 109),Z3674⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4969 u23 23) u32 32) u87 87) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1004 20),Z6430,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1955,(R Z7321 u16 16),Z1955,Z1955⟩,(R u120 Z2818 120)⟩,⟨⟨Z305,(R (R Z5588 u32 32) u96 96),Z305,Z305⟩,⟨(R Z1301 u81 81),Z6736,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u120 Z2094 120),Z7442,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u14 Z460 14),Z5956,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u20 Z1421 20),(R Z6879 u118 118),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2299 45),(R Z7838 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3439⟩,⟨⟨(R u45 Z634 45),Z6194,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1756 u33 33),(R Z7054 u16 16),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2507 113),Z3735⟩⟩,⟨⟨⟨Z174,Z5023,Z174,Z174⟩,⟨(R (R Z1091 u81 81) u87 87),Z6486,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R Z1992 u118 118),(R Z7341 u16 16),(R Z1992 u118 118),(R Z1992 u118 118)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z352 u87 87),(R (R Z5664 u32 32) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1324 30),Z6779,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2195,Z7502,Z2195,Z2195⟩,(R Z3179 u64 64)⟩,⟨⟨Z505,Z6008,Z505,Z505⟩,⟨(R u30 Z1468 30),(R Z6922 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u109 Z2321 109),Z3498⟩,⟨⟨Z755,(R Z6252 u16 16),Z755,Z755⟩,⟨(R u107 Z1815 107),(R Z7174 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2551 113),Z3814⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3868,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z927,Z6308,Z927,Z927⟩,⟨Z1870,Z7246,Z1870,Z1870⟩,(R u60 Z2636 60)⟩,⟨⟨(R u65 Z227 65),(R (R Z5429 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,Z6612,Z1122,Z1122⟩,⟨Z2050,(R Z7383 u16 16),Z2050,Z2050⟩,Z2991⟩,⟨⟨Z385,(R (R Z5754 u32 32) u96 96),Z385,Z385⟩,⟨Z1361,Z6811,Z1361,Z1361⟩,⟨(R u107 Z2232 107),(R Z7623 u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3317⟩,⟨⟨(R u107 Z557 107),(R Z6086 u118 118),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,Z6966,Z1518,Z1518⟩,(R u109 Z2357 109),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4820 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z992 20),(R Z6386 u118 118),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u45 Z1892 45),(R Z7305 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2754⟩,⟨⟨Z286,(R (R (R (R Z5543 u23 23) u32 32) u87 87) u96 96),Z286,Z286⟩,⟨(R Z1275 u17 17),(R Z6694 u118 118),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2082,Z7417,Z2082,Z2082⟩,(R u107 Z3044 107)⟩,⟨⟨Z402,(R (R Z5778 u32 32) u96 96),Z402,Z402⟩,⟨Z1401,Z6857,Z1401,Z1401⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7755 u118 118),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3393⟩,⟨⟨Z606,Z6150,Z606,Z606⟩,⟨Z1617,Z7016,Z1617,Z1617⟩,(R (R Z2458 u16 16) u64 64),Z3683⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4993,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1008 20),Z6442,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1964,(R Z7326 u16 16),Z1964,Z1964⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z328,(R (R Z5610 u32 32) u96 96),Z328,Z328⟩,⟨(R Z1306 u81 81),Z6758,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7451,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u14 Z471 14),Z5976,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6895,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u45 Z2308 45),Z3458⟩,⟨⟨(R u109 Z663 109),Z6214,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1771,(R Z7062 u16 16),Z1771,Z1771⟩,(R u113 Z2515 113),Z3759⟩⟩,⟨⟨⟨Z182,(R (R Z5229 u23 23) u87 87),Z182,Z182⟩,⟨(R u30 Z1097 30),Z6510,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1996,(R Z7348 u16 16),Z1996,Z1996⟩,(R u113 Z2928 113)⟩,⟨⟨Z357,(R (R Z5670 u32 32) u96 96),Z357,Z357⟩,⟨Z1335,Z6785,Z1335,Z1335⟩,⟨Z2204,Z7541,Z2204,Z2204⟩,Z3211⟩,⟨⟨Z509,Z6022,Z509,Z509⟩,⟨(R u30 Z1473 30),(R (R Z6928 u16 16) u118 118),(R u30 Z1473 30),(R u30 Z1473 30)⟩,(R u109 Z2325 109),Z3517⟩,⟨⟨Z773,(R Z6264 u16 16),Z773,Z773⟩,⟨(R u107 Z1828 107),(R Z7178 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2558 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R Z6334 u118 118),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1878,Z7281,Z1878,Z1878⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5511 u23 23) u32 32) u87 87) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1142 u94 94),Z6630,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2056,(R (R Z7388 u16 16) u118 118),Z2056,Z2056⟩,(R Z2995 u124 124)⟩,⟨⟨Z390,(R (R Z5760 u32 32) u96 96),Z390,Z390⟩,⟨Z1371,Z6823,Z1371,Z1371⟩,⟨(R u107 Z2236 107),Z7647,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3322⟩,⟨⟨(R Z586 u16 16),Z6102,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 (R u14 Z1536 14) 30),Z6975,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,(R u109 Z2363 109),Z3637⟩⟩,⟨⟨⟨Z87,(R (R Z4859 u32 32) u96 96),Z87,Z87⟩,⟨(R u20 Z996 20),Z6402,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u109 Z1924 109),(R Z7310 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2760 u56 56)⟩,⟨⟨(R Z295 u78 78),(R (R (R (R Z5549 u23 23) u32 32) u87 87) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1281,Z6719,Z1281,Z1281⟩,⟨Z2086,Z7426,Z2086,Z2086⟩,(R u60 Z3068 60)⟩,⟨⟨Z406,Z5790,Z406,Z406⟩,⟨Z1409,(R Z6865 u118 118),Z1409,Z1409⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7764 u118 118),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3415⟩,⟨⟨Z612,(R Z6170 u16 16),Z612,Z612⟩,⟨(R Z1624 u87 87),(R Z7023 u118 118),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u128 Z2480 128),Z3708⟩⟩,⟨⟨⟨Z141,Z5004,Z141,Z141⟩,⟨(R (R Z1063 u17 17) u23 23),Z6456,(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z1969,(R Z7332 u16 16),Z1969,Z1969⟩,(R u128 (R u120 Z2875 120) 128)⟩,⟨⟨Z335,(R (R Z5616 u32 32) u96 96),Z335,Z335⟩,⟨(R u30 Z1312 30),(R Z6766 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2155,Z7469,Z2155,Z2155⟩,(R u109 Z3145 109)⟩,⟨⟨(R u14 Z478 14),Z5986,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1460 u84 84) u96 96),Z6911,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,(R u45 Z2312 45),Z3464⟩,⟨⟨(R u30 (R u14 Z691 14) 30),(R Z6234 u16 16),(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨Z1777,Z7108,Z1777,Z1777⟩,(R u49 Z2525 49),Z3763⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5258 u32 32) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1102,Z6526,Z1102,Z1102⟩,⟨Z2020,(R Z7357 u16 16),Z2020,Z2020⟩,Z2942⟩,⟨⟨Z365,(R (R Z5708 u32 32) u96 96),Z365,Z365⟩,⟨Z1342,(R Z6789 u118 118),Z1342,Z1342⟩,⟨(R u43 Z2213 43),Z7558,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u43 Z519 43),Z6042,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1503,Z6933,Z1503,Z1503⟩,Z2329,Z3545⟩,⟨⟨Z808,(R Z6272 u16 16),Z808,Z808⟩,⟨Z1840,(R Z7186 u16 16),Z1840,Z1840⟩,(R u49 Z2588 49),Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3858,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z6284 u16 16),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1858,Z7205,Z1858,Z1858⟩,(R u113 Z2612 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z5272 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,Z6550,Z1107,Z1107⟩,⟨Z2041,(R Z7372 u16 16),Z2041,Z2041⟩,Z2965⟩,⟨⟨(R Z377 u16 16),(R (R Z5715 u32 32) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1353,Z6798,Z1353,Z1353⟩,⟨(R u43 Z2224 43),(R Z7574 u118 118),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u107 Z542 107),Z6058,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1509,(R Z6942 u118 118),Z1509,Z1509⟩,(R u45 Z2334 45),Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z6358,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨Z1884,(R Z7297 u16 16),Z1884,Z1884⟩,(R u113 Z2718 113)⟩,⟨⟨(R u14 Z262 14),(R (R Z5530 u23 23) u87 87),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1147 u94 94) u118 118),(R Z6660 u118 118),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z2067,Z7401,Z2067,Z2067⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z395,(R (R Z5767 u32 32) u96 96),Z395,Z395⟩,⟨Z1390,Z6840,Z1390,Z1390⟩,⟨(R u107 Z2241 107),(R Z7674 u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3328⟩,⟨⟨Z593,Z6126,Z593,Z593⟩,⟨Z1584,Z6987,Z1584,Z1584⟩,(R u109 (R u107 Z2409 107) 109),Z3656⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4867 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1001 20),Z6422,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1943,(R Z7317 u16 16),Z1943,Z1943⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z300,(R (R Z5572 u23 23) u87 87),Z300,Z300⟩,⟨Z1292,(R Z6727 u118 118),Z1292,Z1292⟩,⟨(R u120 Z2091 120),Z7431,(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z449 65),Z5879,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1415 20),(R Z6874 u118 118),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u107 Z2275 107),(R Z7819 u118 118),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3434⟩,⟨⟨Z617,Z6186,Z617,Z617⟩,⟨Z1749,(R Z7032 u118 118),Z1749,Z1749⟩,(R u49 Z2499 49),Z3719⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5016 u32 32) u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1077,(R Z6478 u118 118),Z1077,Z1077⟩,⟨Z1987,(R Z7338 u16 16),Z1987,Z1987⟩,(R u128 (R u120 Z2886 120) 128)⟩,⟨⟨(R Z349 u87 87),Z5655,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1319 30),(R Z6774 u16 16),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2176,(R Z7479 u118 118),Z2176,Z2176⟩,(R u30 Z3165 30)⟩,⟨⟨Z499,Z6005,Z499,Z499⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z6918 u16 16),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,(R u109 Z2317 109),Z3493⟩,⟨⟨(R Z748 u16 16),(R Z6246 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,Z7161,Z1784,Z1784⟩,(R u49 Z2531 49),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z6300,Z883,Z883⟩,⟨Z1863,Z7236,Z1863,Z1863⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z5420 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1112 30),Z6560,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2047,(R Z7377 u16 16),Z2047,Z2047⟩,Z2982⟩,⟨⟨Z381,Z5730,Z381,Z381⟩,⟨(R Z1358 u94 94),Z6803,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2228 107),Z7613,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u107 Z551 107),Z6078,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1515 u94 94),Z6959,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 (R u14 Z2338 14) 45),Z3601⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4816 u23 23) u32 32) u87 87) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z988 u81 81) u87 87),Z6374,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1888,(R Z7302 u16 16),Z1888,Z1888⟩,(R u113 Z2726 113)⟩,⟨⟨Z277,(R (R Z5540 u23 23) u87 87),Z277,Z277⟩,⟨(R u120 Z1243 120),Z6680,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2078 120),(R Z7407 u118 118),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u107 Z3037 107)⟩,⟨⟨Z399,(R (R Z5773 u32 32) u96 96),Z399,Z399⟩,⟨Z1395,Z6845,Z1395,Z1395⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7748,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3378⟩,⟨⟨Z603,Z6142,Z603,Z603⟩,⟨Z1610,(R Z6997 u118 118),Z1610,Z1610⟩,Z2435,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4970 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1005 20),(R Z6434 u118 118),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1956,(R Z7322 u16 16),Z1956,Z1956⟩,(R u120 Z2819 120)⟩,⟨⟨Z307,(R (R Z5598 u32 32) u96 96),Z307,Z307⟩,⟨(R Z1302 u81 81),Z6742,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u120 Z2095 120),Z7447,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u14 Z466 14),Z5962,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z6885 u16 16),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2300 45),(R Z7843 u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3451⟩,⟨⟨(R u109 Z657 109),Z6202,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,(R Z7056 u16 16),Z1768,Z1768⟩,(R u113 Z2508 113),Z3737⟩⟩,⟨⟨⟨Z176,(R (R Z5223 u23 23) u87 87),Z176,Z176⟩,⟨(R Z1093 u81 81),Z6494,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1993 u118 118),(R Z7343 u16 16),(R Z1993 u118 118),(R Z1993 u118 118)⟩,(R u49 Z2911 49)⟩,⟨⟨Z353,(R (R Z5665 u32 32) u96 96),Z353,Z353⟩,⟨(R u30 Z1325 30),Z6780,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2201,Z7507,Z2201,Z2201⟩,(R u128 Z3185 128)⟩,⟨⟨(R Z506 u78 78),Z6012,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1470 30),(R Z6925 u16 16),(R u30 Z1470 30),(R u30 Z1470 30)⟩,(R u109 Z2322 109),Z3503⟩,⟨⟨Z758,(R Z6254 u16 16),Z758,Z758⟩,⟨(R u107 Z1818 107),(R Z7175 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2552 113),Z3816⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R (R Z930 u81 81) u84 84),Z6312,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1873,Z7252,Z1873,Z1873⟩,(R u60 (R u20 Z2648 20) 60)⟩,⟨⟨(R u65 Z231 65),Z5441,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,(R Z6616 u118 118),Z1124,Z1124⟩,⟨Z2051,(R (R Z7384 u16 16) u118 118),Z2051,Z2051⟩,Z2992⟩,⟨⟨Z386,(R (R Z5755 u32 32) u96 96),Z386,Z386⟩,⟨Z1362,Z6812,Z1362,Z1362⟩,⟨(R u107 Z2233 107),(R Z7628 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3318⟩,⟨⟨(R u107 Z558 107),(R Z6088 u118 118),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 (R u14 Z1525 14) 30),(R Z6967 u118 118),(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,(R u109 Z2358 109),Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4828 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z993 20),Z6392,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u45 Z1898 45),(R Z7307 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2756 u56 56)⟩,⟨⟨Z289,(R (R (R (R Z5544 u23 23) u32 32) u87 87) u96 96),Z289,Z289⟩,⟨(R Z1276 u17 17),Z6713,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u120 Z2083 120),Z7418,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u107 Z3045 107)⟩,⟨⟨Z403,(R (R Z5781 u32 32) u96 96),Z403,Z403⟩,⟨Z1404,Z6858,Z1404,Z1404⟩,⟨(R u43 Z2249 43),Z7757,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3394⟩,⟨⟨Z608,(R Z6154 u118 118),Z608,Z608⟩,⟨(R (R Z1620 u87 87) u96 96),Z7017,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,(R (R Z2459 u16 16) u64 64),Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4994,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1009 20),Z6450,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1965,(R Z7327 u16 16),Z1965,Z1965⟩,(R u120 Z2872 120)⟩,⟨⟨Z330,(R (R Z5611 u32 32) u96 96),Z330,Z330⟩,⟨Z1307,Z6762,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7463,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u14 Z472 14),Z5978,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 Z1429 60),Z6896,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2309 45),Z3460⟩,⟨⟨(R u109 Z664 109),(R Z6218 u118 118),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1772,(R Z7063 u16 16),Z1772,Z1772⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3760⟩⟩,⟨⟨⟨Z185,(R (R Z5233 u23 23) u87 87),Z185,Z185⟩,⟨Z1098,Z6514,Z1098,Z1098⟩,⟨Z2006,(R Z7351 u16 16),Z2006,Z2006⟩,(R u113 Z2930 113)⟩,⟨⟨Z359,(R (R Z5671 u32 32) u96 96),Z359,Z359⟩,⟨Z1336,Z6786,Z1336,Z1336⟩,⟨Z2205,Z7546,Z2205,Z2205⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z510 u78 78),Z6034,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1474 30),(R Z6929 u16 16),(R u30 Z1474 30),(R u30 Z1474 30)⟩,(R u109 Z2326 109),Z3521⟩,⟨⟨Z774,(R Z6266 u16 16),Z774,Z774⟩,⟨(R u107 Z1830 107),(R Z7182 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2574 u118 118),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z934 u81 81),(R Z6336 u118 118),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1879,(R Z7293 u16 16),Z1879,Z1879⟩,Z2681⟩,⟨⟨(R u65 Z239 65),(R (R Z5513 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1143 u94 94) u118 118),Z6634,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z2058,(R Z7389 u16 16),Z2058,Z2058⟩,(R Z2996 u124 124)⟩,⟨⟨Z391,(R (R Z5761 u32 32) u96 96),Z391,Z391⟩,⟨Z1384,Z6824,Z1384,Z1384⟩,⟨(R u107 Z2237 107),(R Z7648 u118 118),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3323⟩,⟨⟨(R Z587 u16 16),(R Z6108 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 (R u14 Z1538 14) 30),Z6976,(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,(R u45 (R u43 Z2383 43) 45),Z3639⟩⟩,⟨⟨⟨Z88,(R (R Z4860 u32 32) u96 96),Z88,Z88⟩,⟨(R u20 Z997 20),Z6406,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 Z1925 109),(R Z7313 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2787⟩,⟨⟨Z296,(R (R (R (R Z5550 u23 23) u32 32) u87 87) u96 96),Z296,Z296⟩,⟨Z1283,Z6721,Z1283,Z1283⟩,⟨(R u120 Z2087 120),Z7427,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u1 Z414 1),Z5794,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,Z6869,Z1410,Z1410⟩,⟨(R u107 Z2269 107),Z7797,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3417⟩,⟨⟨Z613,Z6174,Z613,Z613⟩,⟨Z1731,Z7025,Z1731,Z1731⟩,(R u128 Z2481 128),Z3710⟩⟩,⟨⟨⟨(R u20 Z151 20),Z5006,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R (R Z1064 u17 17) u23 23),Z6462,(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨Z1973,(R Z7333 u16 16),Z1973,Z1973⟩,(R u120 Z2876 120)⟩,⟨⟨Z341,Z5617,Z341,Z341⟩,⟨(R u30 Z1313 30),(R Z6767 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2170,(R Z7470 u118 118),Z2170,Z2170⟩,(R u109 Z3147 109)⟩,⟨⟨Z483,Z5988,Z483,Z483⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z6912,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,(R u109 Z2313 109),Z3465⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z6236 u16 16),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R Z1779 u97 97),Z7112,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u49 Z2527 49),Z3764⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5268 u32 32) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1103 30),Z6540,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2021,(R (R Z7358 u16 16) u118 118),Z2021,Z2021⟩,Z2946⟩,⟨⟨Z366,(R (R Z5709 u32 32) u96 96),Z366,Z366⟩,⟨Z1343,Z6790,Z1343,Z1343⟩,⟨(R u43 Z2214 43),Z7568,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u43 Z522 43),Z6044,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1504,Z6934,Z1504,Z1504⟩,(R u45 Z2330 45),Z3546⟩,⟨⟨Z810,(R Z6274 u16 16),Z810,Z810⟩,⟨Z1849,Z7191,Z1849,Z1849⟩,(R u113 Z2602 113),Z3845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29015 ok29015)
