import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s25680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 9150368770466037219352) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691405495) (lf 140751649374268) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040927463) (lf 882795691481989156) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001325703) (lf 107212047613968) (lf 92919001325703) (lf 92919001325703)) (node (lf 3959808043) (lf 7379454321087469649950) (lf 3959808043) (lf 3959808043)) (node (lf 57729259986953) (lf 74770817679368) (lf 57729259986953) (lf 57729259986953)) (node (lf 8657903665) (lf 8781695107665167712298) (lf 8657903665) (lf 8657903665))) (node (node (lf 6420178585566483398790) (lf 107215270035502) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719401) (lf 9150485876150976970798) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 7674611223571009454092) (lf 14027399313) (lf 14027399313)) (node (lf 8523833403) (lf 9445777908613570691140) (lf 8523833403) (lf 8523833403))) (node (node (lf 3691192343) (lf 1116971880478375952) (lf 3691192343) (lf 3691192343)) (node (lf 31339772698647) (lf 950363984375562252) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007691) (lf 129751902027790) (lf 1007691) (lf 1007691)) (lf 3293455))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 96218610196615) (lf 954868684320047128) (lf 96218610196615) (lf 96218610196615)) (node (lf 105015642808479) (lf 6493884492663606050824) (lf 105015642808479) (lf 105015642808479)) (node (lf 136904835915945) (lf 1099008062457282596) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1138699) (lf 1116971880478695440) (lf 1138699) (lf 1138699)) (node (lf 4094042149) (lf 927847086958428190) (lf 4094042149) (lf 4094042149)) (node (lf 128107668971721) (lf 8560226073697495678984) (lf 128107668971721) (lf 128107668971721)) (node (lf 13724918087124272316468) (lf 1062977067220271152) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 26939175837705) (lf 105565599850554) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439284441139) (lf 900825490804768822) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704738771141) (lf 8560090967907697573900) (lf 134704738771141) (lf 134704738771141)) (lf 17181917420)) (node (node (lf 84628054252196339615170568) (lf 864790094165737488) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136297) (lf 950356288330924052) (lf 66524279136297) (lf 66524279136297)) (node (lf 778271) (lf 9002812830075578630164) (lf 778271) (lf 778271)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061863) (lf 900812289282998300) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 1062930885046861832) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 1153012772662378534) (lf 15906726059) (lf 15906726059))) (node (node (lf 1946296333) (lf 1144021517937393688) (lf 1946296333) (lf 1946296333)) (node (lf 61026049810447) (lf 864790095776350248) (lf 61026049810447) (lf 61026049810447)) (node (lf 1495245659191197764) (lf 6272559594774731063308) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 8121147447) (lf 130849266171960) (lf 8121147447) (lf 8121147447))) (node (node (lf 792713258540826760) (lf 116561320345684) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638579237) (lf 927851487286640712) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777875) (lf 8560145011103226118156) (lf 1777875) (lf 1777875)) (lf 2105473)) (node (node (lf 837756402512576650) (lf 9371900831738748370960) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 950357389318963242) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925351) (lf 6494001601647080685604) (lf 1925351) (lf 1925351)) (lf 3277107))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 954865381221548060) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (node (lf 140203773485231) (lf 1153014971685601322) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81605370723245044590043142) (lf 878304192522305566) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403519221903) (lf 6863008546213539004462) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656526) (lf 7674584201973245181964) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 113643749955258445950943320) (lf 1044949469739221052) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 83418980840616371454885892) (lf 684626310076760080) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299813) (lf 9372062998708729348180) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973286937) (lf 9445804899425009385484) (lf 5973286937) (lf 5973286937)) (lf 3252619)) (node (node (lf 855771350710796430) (lf 7379409281792660979736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074909) (lf 1044951123838697520) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 9445498667844487168036) (lf 7852564517) (lf 7852564517)) (lf 3162431)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682362613922) (lf 7379508360984463310872) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115691372719) (lf 129756533653572) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911047) (lf 1071946878650122276) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325701) (lf 878297594512916496) (lf 92919001325701) (lf 92919001325701)) (node (lf 129205167055019) (lf 6862972508620426952734) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259970569) (lf 855758700152324104) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657385142991847472) (lf 96761050234928) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7600842271574581174406) (lf 1144021519413788718) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 401425) (lf 9371873826633658515502) (lf 401425) (lf 401425)) (node (lf 942163) (lf 9445498654650347634700) (lf 942163) (lf 942163)) (node (lf 2056379) (lf 1071986467645800528) (lf 2056379) (lf 2056379))) (node (node (lf 10268893319) (lf 7822131135164449013776) (lf 10268893319) (lf 10268893319)) (node (lf 93696104703966975552176150) (lf 1044912086343999500) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 6567779561946705330196) (lf 1728715) (lf 1728715)) (lf 3326229))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 9150485864056349065240) (lf 100617059360903) (lf 100617059360903)) (node (lf 7084410014100092207262) (lf 7674476113383164837896) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136904835670185) (lf 765703200144965670) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9597722763) (lf 107212584484888) (lf 9597722763) (lf 9597722763)) (node (lf 1351112876781551628) (lf 7822320294045380313118) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 7969930299079227113608) (lf 9445669789237164769288) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443662549) (lf 1153051258791133232) (lf 16443662549) (lf 16443662549))) (node (node (lf 3288473609) (lf 1116999922454822970) (lf 3288473609) (lf 3288473609)) (node (lf 92487031301390908245950482) (lf 1144019870683217974) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098997070630109332) (lf 129751767777292) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 70927023726655)) (node (node (lf 972861642219094152) (lf 7822239221555506102288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511025036863824265240) (lf 1098994317488193556) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2097368) (lf 1153002877057695764) (lf 2097368) (lf 2097368)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 837765192095219740) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 738665109437841416) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 792726996664057898) (lf 15772246187) (lf 15772246187))) (node (node (lf 79174300680324) (lf 98966985670684) (lf 79174300680324) (lf 79174300680324)) (node (lf 61027123585039) (lf 7379535391378320605224) (lf 61027123585039) (lf 61027123585039)) (node (lf 1495245659191148556) (lf 7231790286609372577804) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16712130791) (lf 1071984262045827128) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 139650862964862) (lf 1204243) (lf 1204243)) (node (lf 33538661834773) (lf 954876383585796174) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728711) (lf 1062957273594757132) (lf 1728711) (lf 1728711)) (lf 17249067201)) (node (node (lf 33537050976269) (lf 810731499300290584) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001528610987) (lf 950367284923760682) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289447) (lf 136352327729180) (lf 128104984289447) (lf 128104984289447)) (node (lf 6912860231) (lf 7674611221371986198536) (lf 6912860231) (lf 6912860231)) (node (lf 1144045712696983758) (lf 1044928579018129450) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 87420906365063) (lf 900827138461597726) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105904783) (lf 9150404811357684154414) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465225) (lf 9445471633052583362572) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445145505848) (lf 129757942186044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117110136283283) (lf 6641512492847125954576) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 936823494854443016) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885013) (lf 1062939681542668302) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 1946361873) (lf 864783497632743448) (lf 1946361873) (lf 1946361873)) (node (lf 34638576148511) (lf 116010422599730) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638241477) (lf 8560081973902582349860) (lf 15638241477) (lf 15638241477)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 7822239225953552613400) (lf 1368103) (lf 1368103)) (node (lf 140200686117039) (lf 1153049056546455647) (lf 140200686117039) (lf 140200686117039)) (node (lf 9076870068535266164902) (lf 1062957275205369892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261177481) (lf 837748700024881168) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053944578863022218) (lf 864790095105261598) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877768) (lf 129751499374600) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255348851) (lf 882802288551755824) (lf 8255348851) (lf 8255348851))) (node (node (lf 26939175854093) (lf 107215270084660) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751783057) (lf 864793395116589108) (lf 106114751783057) (lf 106114751783057)) (node (lf 1990867) (lf 7231916387398939181068) (lf 1990867) (lf 1990867)) (lf 16846315707)) (node (node (lf 12282224791) (lf 9371702673355143708688) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161190) (lf 950352989393338382) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1663131) (lf 9002749779680795328532) (lf 1663131) (lf 1663131)) (lf 3440925))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 9371900836136794882072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9371810785588483047582) (lf 9445363544462503018504) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9150634525732254580904) (lf 1044926379994841126) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403045515) (lf 810737553325326360) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060971) (lf 9150539910550412492830) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443753096) (lf 6272532573176966791180) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712114357) (lf 129754317946930) (lf 16712114357) (lf 16712114357))) (node (node (lf 114908697059469) (lf 109964049014856) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213615283) (lf 954868686601748538) (lf 133603213615283) (lf 133603213615283)) (node (lf 729159) (lf 882782497342455820) (lf 729159) (lf 729159)) (lf 115457138711701987074490430)) (node (node (lf 2080612379) (lf 9150422809263519252496) (lf 2080612379) (lf 2080612379)) (node (lf 1531963) (lf 1044951123033391140) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 129752304680980) (lf 942181) (lf 942181)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3228021) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 1116988373152940060) (lf 57727649128485) (lf 57727649128485)) (node (lf 4899512325) (lf 8560027915313891016712) (lf 4899512325) (lf 4899512325)) (node (lf 7449960495) (lf 8560081977201117233194) (lf 7449960495) (lf 7449960495))) (node (node (lf 9664831620) (lf 13087801372) (lf 9664831620) (lf 9664831620)) (node (lf 105015240155307) (lf 954868685393788968) (lf 105015240155307) (lf 105015240155307)) (node (lf 100948774286038799349235726) (lf 9445399575458545303564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114783927) (lf 129755123269692) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013756563) (lf 1117002671837872200) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 1144030866470584404) (lf 64324987412501) (lf 64324987412501)) (node (lf 1630359) (lf 1062963870664622092) (lf 1630359) (lf 1630359)) (lf 17249018049)) (node (node (lf 86441664369572064459407374) (lf 900803493189877784) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004372998078634) (lf 129756533440554) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990819) (lf 6567806592340562624548) (lf 1990819) (lf 1990819)) (lf 3178809))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 1144024264971190300) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 792708305234821128) (lf 13490512007) (lf 13490512007)) (node (lf 1144045712428351662) (lf 1153014971685634090) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 113811198713999) (lf 1144021518340046878) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384938639) (lf 9150422825756193669166) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465169) (lf 8781397853597086302220) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315284712) (lf 134156257230908) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 810731505810817156) (lf 7822104113566684741648) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517749035156) (lf 950340894631034892) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777817) (lf 8781415869095107444750) (lf 1777817) (lf 1777817)) (lf 3211529)) (node (node (lf 352291) (lf 9371702677753190219800) (lf 352291) (lf 352291)) (node (lf 69823216705567) (lf 127550328823864) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 801730897652367396) (lf 15906676901) (lf 15906676901)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 7822257240352062128152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866551) (lf 5239505895649074839560) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047028777) (lf 8781695104366632828964) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454313395251101828) (lf 900799095143686160) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288686605) (lf 7600896314765679738910) (lf 3288686605) (lf 3288686605)) (node (lf 114912455614601) (lf 7674701293364533772296) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528306159701) (lf 1071953475719888944) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 44531361898505) (lf 837769597188259894) (lf 44531361898505) (lf 44531361898505)) (node (lf 105564995960976) (lf 1116998272784728116) (lf 105564995960976) (lf 105564995960976)) (node (lf 102762974726248130400632900) (lf 8781442889593360089100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846332141)) (node (node (lf 1677893641) (lf 7379481334988652527632) (lf 1677893641) (lf 1677893641)) (node (lf 31339772813353) (lf 1044913185855528974) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820701) (lf 765693304540315668) (lf 6241820701) (lf 6241820701)) (lf 3473695))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 954849988058529820) (lf 26940786663461) (lf 26940786663461)) (node (lf 17181450430) (lf 9445372551661757775880) (lf 17181450430) (lf 17181450430)) (node (lf 7449960491) (lf 1044926379994873894) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 107215269855256) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060943) (lf 6862972514117985091624) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893197963) (lf 1062927586780364812) (lf 13893197963) (lf 13893197963)) (node (lf 16443416757) (lf 107756703416376) (lf 16443416757) (lf 16443416757))) (node (node (lf 97316510998665) (lf 113262583898190) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061900174174208146) (lf 9150485882748046737466) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974931) (lf 1071933684510588940) (lf 974931) (lf 974931)) (lf 1153061709118619838)) (node (node (lf 10671579275) (lf 1116998270368808976) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 950356289538883622) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925349) (lf 8560172037099036901396) (lf 1925349) (lf 1925349)) (lf 3506477))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061833) (lf 105565330522140) (lf 31339370061833) (lf 31339370061833)) (node (lf 954873085387358340) (lf 747672308961034248) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449731119) (lf 1062947380003225642) (lf 7449731119) (lf 7449731119))) (node (node (lf 43432789794823) (lf 116561319460892) (lf 43432789794823) (lf 43432789794823)) (node (lf 97318524477583) (lf 9371873823335123632168) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 738667308461096972) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926621122665) (lf 1044942872669356092) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46731190542357) (lf 1144027568137027662) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 9150539933640156676168) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385289) (lf 9445777877827245113356) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 87421510402190) (lf 1143997876691763224) (lf 87421510402190) (lf 87421510402190)) (node (lf 9224227823600260169882) (lf 950357389721616432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 7674611236765148987428) (lf 7852597349) (lf 7852597349)) (lf 3359035))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 1144030862041055260) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486430125394151096454) (lf 8781442887394336833544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657952849) (lf 7674728333653995716650) (lf 8657952849) (lf 8657952849))) (node (node (lf 96217938911367) (lf 810743601377476654) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 1116998272382074926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 765688906225369100) (lf 5436416017) (lf 5436416017)) (node (lf 1153058410180968664) (lf 9445804926912800079934) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 954862087049461892) (lf 810727101253779472) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134152566636692) (lf 950356287794053132) (lf 134152566636692) (lf 134152566636692)) (node (lf 761931) (lf 78069352562702) (lf 761931) (lf 761931)) (lf 3326217)) (node (node (lf 1400995) (lf 864786796167675928) (lf 1400995) (lf 1400995)) (node (lf 69823216607263) (lf 127557509644348) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892455) (lf 129753378390052) (lf 1892455) (lf 1892455)) (lf 3375437))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 99517145063557) (lf 9371729699350954491928) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691405487) (lf 1044939574134595646) (lf 106115691405487) (lf 106115691405487)) (node (lf 16577798375) (lf 936838887815741476) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370119) (lf 711647910458277904) (lf 110511187370119) (lf 110511187370119)) (node (lf 7181131819) (lf 7600815249972386922526) (lf 7181131819) (lf 7181131819)) (node (lf 57729796874309) (lf 936823494652919816) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047094321) (lf 9445777894319919530026) (lf 7047094321) (lf 7047094321))) (node (node (lf 7600770206283894702214) (lf 900827139535339566) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719377) (lf 9371846805035894243374) (lf 3288719377) (lf 3288719377)) (node (lf 114912791167120) (lf 8560054939110678544396) (lf 114912791167120) (lf 114912791167120)) (node (lf 2089211) (lf 1099008064604766276) (lf 2089211) (lf 2089211))) (node (node (lf 3691241495) (lf 1143993478645252112) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508519) (lf 950367282910494732) (lf 65424767508519) (lf 65424767508519)) (node (lf 614427) (lf 1071934784022216718) (lf 614427) (lf 614427)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 1116998270905679896) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551833775) (lf 630578718380752904) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608430249) (lf 1153051257985826852) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1006739467) (lf 1116999919636250640) (lf 1006739467) (lf 1006739467)) (node (lf 3288637453) (lf 954868684722700318) (lf 3288637453) (lf 3288637453)) (node (lf 128107132035209) (lf 1062963870396186632) (lf 128107132035209) (lf 128107132035209)) (node (lf 112434528969722038816768052) (lf 8781695110963702595632) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44531361882121) (lf 107215270133818) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225878470707) (lf 927847088569040950) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470204565) (lf 8781451896792614846476) (lf 134704470204565) (lf 134704470204565)) (lf 16779215084)) (node (node (lf 84122707067016) (lf 7822230214356251344912) (lf 84122707067016) (lf 84122707067016)) (node (lf 66524279136281) (lf 116008409333780) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248755921) (lf 81367887446036) (lf 17248755921) (lf 17248755921)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 927833887449874460) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 6125057697579801018376) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 8560226090190170095654) (lf 16040943819) (lf 16040943819))) (node (node (lf 139277) (lf 107212987154460) (lf 139277) (lf 139277)) (node (lf 34637770711055) (lf 864791195287994408) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052440094292082700) (lf 6493920523659648335884) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8523800691) (lf 134148203708472) (lf 8523800691) (lf 8523800691))) (node (node (lf 936828446616682632) (lf 136352328081528) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638579221) (lf 954873085050912840) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777863) (lf 1062953975059824652) (lf 1777863) (lf 1777863)) (lf 8658083961)) (node (node (lf 1946329101) (lf 711652306021744664) (lf 1946329101) (lf 1946329101)) (node (lf 105015911276715) (lf 116009885696042) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990887) (lf 747687701855387684) (lf 1990887) (lf 1990887)) (lf 3309875))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 109964048269340) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 765686707202113544) (lf 5302198343) (lf 5302198343)) (node (lf 140203773452463) (lf 855777391849996330) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87420906365067) (lf 105564056305694) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105904807) (lf 864791195690647598) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071971074416623758) (lf 8560027917512914272268) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 113643749955258445950943288) (lf 129756331376700) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840616371656237060) (lf 5829855753602429288464) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325524299797) (lf 950352988990685192) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901657) (lf 666610814203101198) (lf 8120901657) (lf 8120901657)) (lf 3285391)) (node (node (lf 2080612377) (lf 7822131139562495524888) (lf 2080612377) (lf 2080612377)) (node (lf 1423171021246464028) (lf 129756533489712) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 6778560549) (lf 792723698129174564) (lf 6778560549) (lf 6778560549)) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 1026913085091496068) (lf 9150395792063801491480) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691372703) (lf 129757943062632) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911015) (lf 1098968476816998436) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111941) (lf 810737552788455440) (lf 110512261111941) (lf 110512261111941)) (node (lf 837765199679471754) (lf 864786796570329118) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57729796874249) (lf 882780298319200264) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657395038999150640) (lf 1044931877552980016) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 1187857) (lf 819754099167117364) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 9150539919346505515054) (lf 3288670225) (lf 3288670225)) (node (lf 679955) (lf 792710503989641228) (lf 679955) (lf 679955)) (node (lf 17114816755) (lf 9445804950002544263272) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282175639) (lf 9150296708473952649232) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 129756533194764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 738671706507608084) (lf 2056403) (lf 2056403)) (lf 3375385))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 7822347312344609701912) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588751548590) (lf 8559919828922833928200) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1117020816129425608) (lf 792724797909237798) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403029131) (lf 878288798956634136) (lf 10403029131) (lf 10403029131)) (node (lf 1351112876781502476) (lf 9150485867354883948574) (lf 1351112876781502476) (lf 1351112876781502476)) (node (lf 8560226109437932765320) (lf 1062977064535916552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443662517) (lf 97860561862706) (lf 16443662517) (lf 16443662517))) (node (node (lf 5435957257) (lf 1144016570873266234) (lf 5435957257) (lf 5435957257)) (node (lf 92487031319405306755432466) (lf 7822347328837284118582) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9002984002601856041108) (lf 1071933684510556172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 115457138711704186634747998)) (node (node (lf 118757524684936) (lf 9150404794865009737744) (lf 118757524684936) (lf 118757524684936)) (node (lf 11511308765289750364200) (lf 950352990869733412) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2097360) (lf 882786895388966932) (lf 2097360) (lf 2097360)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 900815587817930780) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 738665109706276872) (lf 1613893) (lf 1613893)) (node (lf 15906717924) (lf 792726996932493354) (lf 15906717924) (lf 15906717924))) (node (node (lf 79174300680324) (lf 102265520603164) (lf 79174300680324) (lf 79174300680324)) (node (lf 91277957943850287122169870) (lf 9371783751342576058408) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 8559955859918876213260) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 134156257230904) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 139650862661699) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299827) (lf 1117005970171428942) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023635) (lf 8781532961585907662860) (lf 2023635) (lf 2023635)) (lf 17249067257)) (node (node (lf 85837127663780156267462668) (lf 819738698689249304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102816351084699) (lf 950373881993625642) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 1062940782530707492) (lf 1925315) (lf 1925315)) (lf 3408183))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 139650862661660) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302181895) (lf 8560054936911655288840) (lf 5302181895) (lf 5302181895)) (node (lf 1144045712696983726) (lf 129753781076010) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96216999387271) (lf 927848736225869854) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458746027) (lf 864793394713935918) (lf 131404458746027) (lf 131404458746027)) (node (lf 663631) (lf 747674507715854348) (lf 663631) (lf 663631)) (node (lf 113643749955257345633878072) (lf 1071984262045827132) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99516071190661) (lf 6715299469142098378768) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 950373879711924232) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368537) (lf 8781388847497343172622) (lf 14564368537) (lf 14564368537)) (lf 3514795)) (node (node (lf 158331687862288) (lf 7379454317788934766616) (lf 158331687862288) (lf 158331687862288)) (node (lf 69823216705591) (lf 129756533506098) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241445) (lf 1062946280088928292) (lf 15638241445) (lf 15638241445)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 864793393237540888) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117023) (lf 130857723125870) (lf 140200686117023) (lf 140200686117023)) (node (lf 1908841) (lf 8560226089090658467876) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 105564056190992) (lf 110512261243017) (lf 110512261243017)) (node (lf 8633913991695749628042) (lf 864791194616905758) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485861384) (lf 1071931485487333384) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852679219) (lf 936845484885508144) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898509) (lf 927848737702264884) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751733905) (lf 900825490670551092) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728659) (lf 7674638245168773726220) (lf 1728659) (lf 1728659)) (lf 16846250171)) (node (node (lf 12282159239) (lf 6715398548333900709904) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220161174) (lf 950356287928270862) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056347) (lf 747678906030800916) (lf 2056347) (lf 2056347)) (lf 3473693))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 9372062965723380514840) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371806279240076607646) (lf 6493893499862860808200) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1117020816129196200) (lf 129753512607782) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11476787339) (lf 878301993096364056) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 9371900839435329765406) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 6493893502061884063756) (lf 1663051) (lf 1663051)) (node (lf 136905641205941) (lf 1098976173398392882) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 97316511015049) (lf 109964048269379) (lf 97316511015049) (lf 97316511015049)) (node (lf 133603213631667) (lf 1116998273187381306) (lf 133603213631667) (lf 133603213631667)) (node (lf 974937) (lf 936825693676208140) (lf 974937) (lf 974937)) (lf 115457101795695841518534718)) (node (node (lf 3959660571) (lf 900825488254631952) (lf 3959660571) (lf 3959660571)) (node (lf 34638710399027) (lf 129756533391396) (lf 34638710399027) (lf 34638710399027)) (node (lf 942183) (lf 1071938082557100052) (lf 942183) (lf 942183)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 1144009971319816220) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 1062939681140015112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927759) (lf 1062946280491581482) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 109964249595932) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 1116998271979421736) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 6272631652368769122316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781943) (lf 1071961172301299772) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1144024269602144328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 1144050657679884408) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023575) (lf 1062977064804352012) (lf 2023575) (lf 2023575)) (lf 2105537)) (node (node (lf 87421577519247) (lf 927825091356753944) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126004372998078618) (lf 1071972721200316458) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1597603) (lf 765702100364902436) (lf 1597603) (lf 1597603)) (lf 3211577))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 954876376337989660) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503843527) (lf 7674638242969750470664) (lf 15503843527) (lf 15503843527)) (node (lf 8657952873) (lf 7674701312056231444522) (lf 8657952873) (lf 8657952873))) (node (node (lf 96217938911371) (lf 810740302842593320) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 900825490267897902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 663625) (lf 9445480640251838119948) (lf 663625) (lf 663625)) (node (lf 1153058410315284696) (lf 140753327095868) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 954846693886673028) (lf 9150269686876188377104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134152566751396) (lf 950349690724188172) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711885001) (lf 792711603769704462) (lf 16711885001) (lf 16711885001)) (lf 3227913)) (node (node (lf 417827) (lf 6641611576436974796824) (lf 417827) (lf 417827)) (node (lf 34638307647519) (lf 15839420472) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443547845) (lf 9002812838871671652388) (lf 16443547845) (lf 16443547845)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 9371783742546483036184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911243935) (lf 5460866824533992112136) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500509225) (lf 9003056033251550101540) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454317793297612932) (lf 927820693310562320) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4093992997) (lf 7822257243650597011486) (lf 4093992997) (lf 4093992997)) (node (lf 128107132035269) (lf 7674728314962298044424) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528306045013) (lf 1153018270220517424) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3288473615) (lf 105565331415094) (lf 3288473615) (lf 3288473615)) (node (lf 864788446912512144) (lf 1144019870549000244) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 102762089264516544363790356) (lf 9445525676248111906828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248985325)) (node (node (lf 3825410069) (lf 7822203192758487072784) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813337) (lf 129756533211150) (lf 31339772813337) (lf 31339772813337)) (node (lf 761885) (lf 1062942980480253972) (lf 761885) (lf 761885)) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 1116979577059786780) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922736) (lf 6272559592575707807752) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040960235) (lf 129753512640550) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 900827138058944536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770743847) (lf 864786797241417768) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772246155) (lf 8781289767206029213708) (lf 15772246155) (lf 15772246155)) (node (lf 9150688575524852891828) (lf 114354578489400) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 114908697043081) (lf 113262583201859) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061901273685835922) (lf 7822347331036307374138) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974919) (lf 1098955282677465100) (lf 974919) (lf 974919)) (lf 1153061709118554302)) (node (node (lf 12550660251) (lf 1144019868133081104) (lf 12550660251) (lf 12550660251)) (node (lf 67624193450027) (lf 116009617293350) (lf 67624193450027) (lf 67624193450027)) (node (lf 1990885) (lf 8781695095570539806740) (lf 1990885) (lf 1990885)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 57728186064937) (lf 900819985864507420) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026930679425286276) (lf 7674593206973476683784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438094895) (lf 93462515351594) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 136352529055772) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221927) (lf 9150539916047970631720) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 738667308729532428) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926621122617) (lf 129755525972028) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 46732801155093) (lf 1117009268907638868) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 9371900862525073948744) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120901717) (lf 1071986463082397708) (lf 8120901717) (lf 8120901717)) (lf 3195139)) (node (node (lf 104464276209814) (lf 6198817661073102192664) (lf 104464276209814) (lf 104464276209814)) (node (lf 4094124085) (lf 116010288349232) (lf 4094124085) (lf 4094124085)) (node (lf 7047258181) (lf 8560054952304818077732) (lf 7047258181) (lf 7047258181)) (lf 3391803))) (node (node (node (lf 79791760605869319544422404) (lf 684626312694005776) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044931881915957384) (lf 6420223629252828135454) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1646665) (lf 9445525674049088651272) (lf 1646665) (lf 1646665)) (node (lf 8657952817) (lf 8560226092389193351210) (lf 8657952817) (lf 8657952817))) (node (node (lf 113810124955783) (lf 819750794189783086) (lf 113810124955783) (lf 113810124955783)) (node (lf 1450033) (lf 1144019870146347054) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 765688906493804556) (lf 14027448521) (lf 14027448521)) (node (lf 2056315) (lf 8560226106682844512324) (lf 2056315) (lf 2056315))) (node (node (lf 954862087250813060) (lf 837748699420655632) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499191) (lf 950357387305697292) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 882783596854083598) (lf 1007709) (lf 1007709)) (lf 3162383)) (node (node (lf 1466531) (lf 7379481339386699038744) (lf 1466531) (lf 1466531)) (node (lf 11732412989545260630046) (lf 15839420476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7449944167) (lf 1098968476816965668) (lf 7449944167) (lf 7449944167)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 6862999526919656341528) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691405471) (lf 1044951124778221630) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638257863) (lf 1044925280483246116) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111943) (lf 878288798419763216) (lf 110512261111943) (lf 110512261111943)) (node (lf 90068884532267569981440010) (lf 9150341752166807830558) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 1044909887320424456) (lf 44535120437257) (lf 44535120437257)) (node (lf 8657707057) (lf 1153051258388480042) (lf 8657707057) (lf 8657707057))) (node (node (lf 7600842263877932630150) (lf 954870335063883822) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288670225) (lf 7822347324439237607470) (lf 3288670225) (lf 3288670225)) (node (lf 696403) (lf 1062942979943383052) (lf 696403) (lf 696403)) (node (lf 2056435) (lf 1062977069367754832) (lf 2056435) (lf 2056435))) (node (node (lf 10268893331) (lf 6198817656675055681552) (lf 10268893331) (lf 10268893331)) (node (lf 34638307680295) (lf 1044912086343901196) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007643) (lf 1062977064938569742) (lf 1007643) (lf 1007643)) (lf 3195157))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 1144019868669952024) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551833759) (lf 630578718649188360) (lf 140200551833759) (lf 140200551833759)) (node (lf 136904835899561) (lf 9445804912619148918820) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885787659) (lf 1143993478645571600) (lf 2885787659) (lf 2885787659)) (node (lf 4094042125) (lf 1116998271308333086) (lf 4094042125) (lf 4094042125)) (node (lf 128107668906121) (lf 8781587002582412951560) (lf 128107668906121) (lf 128107668906121)) (node (lf 13724918087123332661300) (lf 9003056039848619868208) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 3288473613) (lf 927848738104918074) (lf 3288473613) (lf 3288473613)) (node (lf 92484965266054652776169490) (lf 954868686333313078) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1098997070630109380) (lf 76969840934924) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17181868268)) (node (node (lf 972861642219094152) (lf 9150395787665754980368) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279119913) (lf 950373880517230612) (lf 66524279119913) (lf 66524279119913)) (node (lf 17181638864) (lf 129752304648212) (lf 17181638864) (lf 17181638864)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 1116985074618007580) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 6272631650169745866760) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 8781695105466144456742) (lf 16040943787) (lf 16040943787))) (node (node (lf 237581) (lf 107213658325020) (lf 237581) (lf 237581)) (node (lf 61027123585063) (lf 9150404808059149271080) (lf 61027123585063) (lf 61027123585063)) (node (lf 1495239061718728716) (lf 666609714423037964) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 8523800631) (lf 140746078781496) (lf 8523800631) (lf 8523800631))) (node (node (lf 936845489248256136) (lf 136352529645688) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325255864371) (lf 1117002671636545608) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023641) (lf 7674728317161321299980) (lf 2023641) (lf 2023641)) (lf 17249067257)) (node (node (lf 4093878293) (lf 756688302966538264) (lf 4093878293) (lf 4093878293)) (node (lf 105015911276699) (lf 116009885728810) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892547) (lf 747687702123823140) (lf 1892547) (lf 1892547)) (lf 3326259))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 113262583201820) (lf 128104447402149) (lf 128104447402149)) (node (lf 6912811079) (lf 765686707470549000) (lf 6912811079) (lf 6912811079)) (node (lf 131407143362735) (lf 882798990016872490) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 96216999387275) (lf 105563720015902) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 7379517380278345973806) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071970524325265550) (lf 1062939681408450572) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 113643749955258445950812216) (lf 1071971067906097212) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516071190675) (lf 6198790635077291409424) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 950356287525617672) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777877) (lf 6272631653468280750094) (lf 1777877) (lf 1777877)) (lf 3293443)) (node (node (lf 2080612369) (lf 9150296712871999160344) (lf 2080612369) (lf 2080612369)) (node (lf 1564735) (lf 1071972721602969648) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 792723698397610020) (lf 15906709733) (lf 15906709733)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 9371756720948718764056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200686117047) (lf 1071984262045827155) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577781927) (lf 1153011673150750756) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001391241) (lf 810727102260609040) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053944579064422562) (lf 7379481342685233922078) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99135754527527676485877828) (lf 936823494652952584) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13577380159482652917808) (lf 1098975073886732336) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 9346855575561) (lf 837768497676632116) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751783081) (lf 9371900848231422787630) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745107) (lf 792710504258076684) (lf 1745107) (lf 1745107)) (lf 17114816747)) (node (node (lf 10671546515) (lf 864783497095872528) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 1071933684510777356) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728667) (lf 738671706776043540) (lf 1728667) (lf 1728667)) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 9150512885654113337368) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9371810785588751548574) (lf 1062926487000285192) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1117020816129425576) (lf 801731997163995174) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 878294296514854936) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 7822347315643144585246) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 8781695088973470040072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712114405) (lf 1098976173398360114) (lf 16712114405) (lf 16712114405))) (node (node (lf 79724190736521) (lf 1144021520219095098) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619602099) (lf 900825491073204282) (lf 102816619602099) (lf 102816619602099)) (node (lf 1098995421161226388) (lf 1098955282677432332) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 115457138711704186634616894)) (node (node (lf 118757524668552) (lf 864793392700669968) (lf 118757524668552) (lf 118757524668552)) (node (lf 94300641405253634983526424) (lf 950356289404665892) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 17181638864) (lf 936830091722719252) (lf 17181638864) (lf 17181638864)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 927837185984806940) (lf 31339370061861) (lf 31339370061861)) (node (lf 5704851525) (lf 7231862342004387381256) (lf 5704851525) (lf 5704851525)) (node (lf 1957999) (lf 7010555475006696325162) (lf 1957999) (lf 1957999))) (node (node (lf 9664831626) (lf 107214866432028) (lf 9664831626) (lf 9664831626)) (node (lf 91277957943850287122137102) (lf 900825489865244712) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 1062930885315297292) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114783987) (lf 1153052355081388088) (lf 17114783987) (lf 17114783987))) (node (node (lf 10403094675) (lf 139651064529022) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 1144027567935701070) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728663) (lf 9445615748240659480588) (lf 1728663) (lf 1728663)) (lf 17249067201)) (node (node (lf 1302559) (lf 837753097467166744) (lf 1302559) (lf 1302559)) (node (lf 138001260109995) (lf 1044928579018317866) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 9445480653445977653284) (lf 1925283) (lf 1925283)) (lf 3424567))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121808009) (lf 954873077803057180) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893181639) (lf 1062942979674947592) (lf 13893181639) (lf 13893181639)) (node (lf 1076488969238724782) (lf 1071950177185005610) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 96217938927759) (lf 954870333990141982) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 7379535394676855488558) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465225) (lf 747674507984289804) (lf 5436465225) (lf 5436465225)) (node (lf 141303956283625) (lf 1153049056546455612) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 117108257235077) (lf 6862873421732043227152) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 936823495659749384) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777865) (lf 747675607495917582) (lf 1777865) (lf 1777865)) (lf 3547567)) (node (node (lf 303139) (lf 7822176175558769311768) (lf 303139) (lf 303139)) (node (lf 34638576082975) (lf 14160461880) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443613413) (lf 9445525689442251440164) (lf 16443613413) (lf 16443613413)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 7379535382582227583000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 134156258009204) (lf 105015911309487) (lf 105015911309487)) (node (lf 8121032777) (lf 1062963872275234852) (lf 8121032777) (lf 8121032777))) (node (node (lf 6198790635083801870468) (lf 105562780491792) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288686629) (lf 7822239229252087496734) (lf 3288686629) (lf 3288686629)) (node (lf 114912455614661) (lf 1098953083654209544) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443662515) (lf 1044931877553012784) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973577) (lf 1116991674574110772) (lf 1140973577) (lf 1140973577)) (node (lf 105564995961000) (lf 927847088434823220) (lf 105564995961000) (lf 105564995961000)) (node (lf 1744981) (lf 8560081960708442816524) (lf 1744981) (lf 1744981)) (lf 17249034485)) (node (node (lf 1253401) (lf 6862972500923845558288) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 116008006680590) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 137453047988378) (lf 6494019607249497178132) (lf 137453047988378) (lf 137453047988378)) (lf 3522845))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 756691601501437980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744817) (lf 639585917903945736) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117020815994978472) (lf 882796790993616934) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13624270987) (lf 878304192119652376) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 6641611585233067819048) (lf 26941189316623) (lf 26941189316623)) (node (lf 647243) (lf 639588116927201292) (lf 647243) (lf 647243)) (node (lf 16443547861) (lf 1062953977609961522) (lf 16443547861) (lf 16443547861))) (node (node (lf 114908697059465) (lf 109964250579016) (lf 114908697059465) (lf 114908697059465)) (node (lf 6863008549520194945170) (lf 1144019870951653434) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729111) (lf 1044912086343712780) (lf 729111) (lf 729111)) (lf 141304358887615)) (node (node (lf 3959676955) (lf 927847086018904080) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399019) (lf 1071972720797663268) (lf 34638710399019) (lf 34638710399019)) (node (lf 106994141370981130044981282) (lf 1098959680723976212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3342709) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999397) (lf 819754091852234780) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111478853765) (lf 9445471630853560107016) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523735119) (lf 9445525692740786323498) (lf 8523735119) (lf 8523735119))) (node (node (lf 43433863553039) (lf 113262784528412) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221931) (lf 1144019869743693864) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929432590) (lf 6493992581253686394892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372063017957968363702) (lf 1153025966801928252) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1220629) (lf 954876383787122766) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 7822347338732888768584) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004269683425430) (lf 8781695091172493295628) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17249018049)) (node (node (lf 105014032031887) (lf 954846689523630104) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004372998013082) (lf 1098994318964588586) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8929278100447367282850) (lf 765702100633337892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277113))) (node (node (node (lf 79790579942186610048679940) (lf 3473791) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 1144027563506122780) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893165191) (lf 8560081958509419560968) (lf 13893165191) (lf 13893165191)) (node (lf 7449944145) (lf 1062953977073090602) (lf 7449944145) (lf 7449944145))) (node (node (lf 113810124955787) (lf 837761900606865448) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651750) (lf 927847088032170030) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436416017) (lf 6494019602851450667020) (lf 5436416017) (lf 5436416017)) (node (lf 1121531563521933528) (lf 1153052355081388092) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 954862087250813074) (lf 9371630615761105649680) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134152566751380) (lf 950350790235832332) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564270233) (lf 8781442890692871716878) (lf 14564270233) (lf 14564270233)) (lf 3260681)) (node (node (lf 1351843) (lf 6715398552731947221016) (lf 1351843) (lf 1351843)) (node (lf 69823216672815) (lf 116011227922492) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443547813) (lf 90163980468260) (lf 16443547813) (lf 16443547813)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 900825488791502872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551866543) (lf 6051162634893771505672) (lf 140200551866543) (lf 140200551866543)) (node (lf 108807751456828358694338600) (lf 9445777891021384646692) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454317793767399558) (lf 954852740864573456) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2885984269) (lf 9371783745845017919518) (lf 2885984269) (lf 2885984269)) (node (lf 114912455598217) (lf 8560172030501967134728) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528306044981) (lf 1062953977475743792) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5435957263) (lf 107215270101046) (lf 5435957263) (lf 5435957263)) (node (lf 105564995911824) (lf 9150485879449511854132) (lf 105564995911824) (lf 105564995911824)) (node (lf 102762974726248130400632852) (lf 801717703244398604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140754267570412)) (node (node (lf 31337759285257) (lf 9150368766067990708240) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136309) (lf 950349691261059092) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1062946279015186452) (lf 778319) (lf 778319)) (lf 3277089))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 783718697226534940) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922736) (lf 666607515668217864) (lf 140750441922736) (lf 140750441922736)) (node (lf 16846266603) (lf 1071947978161750054) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 927848735823216664) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 7379481348182792060968) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053955576127045770) (lf 9445372553860781031436) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147507) (lf 127550328635448) (lf 8121147507) (lf 8121147507))) (node (node (lf 114910844559501) (lf 113262785462350) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 9150539925943575281722) (lf 1482805) (lf 1482805)) (node (lf 581655) (lf 1152998479011217420) (lf 581655) (lf 581655)) (lf 1153061708850118846)) (node (node (lf 12550627475) (lf 9150485859658302554128) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 129756533407782) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 9445777882225291624468) (lf 1876163) (lf 1876163)) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 954863182198259740) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 8560036922513145774088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 110621361574202983892762670) (lf 1044928579018096682) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81604190059559036492267526) (lf 139651063988252) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 9372062974519473537064) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416656582) (lf 7010501415318493364236) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 66528306077753) (lf 1071964470836232252) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 1144030866671910996) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 9150539936938691559502) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385241) (lf 1099008060846669836) (lf 5973385241) (lf 5973385241)) (lf 3219847)) (node (node (lf 104464276209806) (lf 6641539518842936737816) (lf 104464276209806) (lf 104464276209806)) (node (lf 33539064504349) (lf 116010288382000) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 1062942981553995812) (lf 7047258149) (lf 7047258149)) (lf 3178813))) (node (node (node (lf 84122371432583) (lf 878285499884830736) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044931881915941000) (lf 6862945487022662680606) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729259987013) (lf 801715504489578504) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449747505) (lf 1062963872677888042) (lf 7449747505) (lf 7449747505))) (node (node (lf 113811198697607) (lf 837765199141748782) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288719377) (lf 7600959373956556062766) (lf 3288719377) (lf 3288719377)) (node (lf 114912858284177) (lf 7010528436916257636364) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523833459) (lf 1062963874422718532) (lf 8523833459) (lf 8523833459))) (node (node (lf 1237015) (lf 105562780172304) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 116007872430092) (lf 31339772796967) (lf 31339772796967)) (node (lf 680011) (lf 936826793187835918) (lf 680011) (lf 680011)) (lf 3244303)) (node (node (lf 1351717) (lf 7600842268271616311320) (lf 1351717) (lf 1351717)) (node (lf 11732696719070832476190) (lf 130856044576828) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7047274535) (lf 1153011673150717988) (lf 7047274535) (lf 7047274535)) (lf 3457357))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 810740302977712260) (lf 864790094702608408) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 140200686117051) (lf 129756533604414) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638257831) (lf 129753378422820) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432581) (lf 783705504496336912) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816082649227) (lf 9371702681051725103134) (lf 102816082649227) (lf 102816082649227)) (node (lf 57730333745221) (lf 129751499341832) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657395038999347280) (lf 801737494722134064) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 7600842271574581174410) (lf 1116999921649516590) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 401449) (lf 9150512897748741242926) (lf 401449) (lf 401449)) (node (lf 680003) (lf 8781415867995595816972) (lf 680003) (lf 680003)) (node (lf 2056427) (lf 9445777915210640457808) (lf 2056427) (lf 2056427))) (node (node (lf 10671562903) (lf 864777999537651728) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123407855638) (lf 1044951121422778380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 6272631656766815633428) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227925))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 7822320290746845429784) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551768223) (lf 7231754255613330292744) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108474212521) (lf 765703199876530214) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885804043) (lf 83567380234264) (lf 2885804043) (lf 2885804043)) (node (lf 4093943821) (lf 1144019869072605214) (lf 4093943821) (lf 4093943821)) (node (lf 8560262142083443769540) (lf 9002947931467330224136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712114419) (lf 1099008063262588976) (lf 16712114419) (lf 16712114419))) (node (node (lf 5435957261) (lf 954870335869190202) (lf 5435957261) (lf 5435957261)) (node (lf 92487031319406406334308386) (lf 1116998272918945846) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 972894631594852500) (lf 1044912086343680012) (lf 972894631594852500) (lf 972894631594852500)) (lf 2089087)) (node (node (lf 118757524684948) (lf 864791193677381648) (lf 118757524684948) (lf 118757524684948)) (node (lf 66524279119897) (lf 129756533260308) (lf 66524279119897) (lf 66524279119897)) (node (lf 1769680) (lf 1098959680723943444) (lf 1769680) (lf 1769680)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 1144006672784883740) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 6493992579054663139336) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 9445804913718660546598) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174300680324) (lf 107214061027356) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026049777679) (lf 864793394311282728) (lf 61026049777679) (lf 61026049777679)) (node (lf 1495245659191197708) (lf 666609714691473420) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16712130803) (lf 1153025966801928248) (lf 16712130803) (lf 16712130803))) (node (node (lf 936845489248239752) (lf 139650862661667) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 33538661834789) (lf 1144024269400817736) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777815) (lf 8560172032700990390284) (lf 1777815) (lf 1777815)) (lf 2105599)) (node (node (lf 4093878285) (lf 783709901133414424) (lf 4093878285) (lf 4093878285)) (node (lf 105015911211163) (lf 950363986388828202) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892515) (lf 7674593222366639472676) (lf 1892515) (lf 1892515)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 116561118134300) (lf 97318121824393) (lf 97318121824393)) (node (lf 4899528711) (lf 7231889363602151653384) (lf 4899528711) (lf 4899528711)) (node (lf 140203773255855) (lf 936842186350624810) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113809185431691) (lf 107215269904414) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403384971431) (lf 7600878309163263246382) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 8781388846397831544844) (lf 1712209) (lf 1712209)) (node (lf 113643491687329514818043960) (lf 1098992666072973372) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 117108257235091) (lf 6420151563962208682000) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 116007604027400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564368585) (lf 738668408241160206) (lf 14564368585) (lf 14564368585)) (lf 3350935)) (node (node (lf 2080579601) (lf 9371657641756916432920) (lf 2080579601) (lf 2080579601)) (node (lf 34638576148527) (lf 1098994319367241776) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443580645) (lf 7674638258362913259556) (lf 16443580645) (lf 16443580645)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 7379517368183718068248) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691307167) (lf 1153049056546455635) (lf 106115691307167) (lf 106115691307167)) (node (lf 15503777959) (lf 1062953976670437412) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187435657) (lf 819734301515366416) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053937981793255562) (lf 7600842271570151194654) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99135164195684672269221896) (lf 1044909887320457224) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1657395038596497456) (lf 855780690384879664) (lf 1657395038596497456) (lf 1657395038596497456))) (node (node (lf 1140973581) (lf 105565197197364) (lf 1140973581) (lf 1140973581)) (node (lf 97318524493969) (lf 864791196093300788) (lf 97318524493969) (lf 97318524493969)) (node (lf 1728707) (lf 7010555458514021908492) (lf 1728707) (lf 1728707)) (lf 17114816699)) (node (node (lf 10671546503) (lf 7379454313390888255504) (lf 10671546503) (lf 10671546503)) (node (lf 855784546461073558) (lf 1098994316951322636) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056395) (lf 7231862348601457147924) (lf 2056395) (lf 2056395)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 9150539907251877609496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9371810785588751483038) (lf 8781280757807751200776) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1049465172316979368) (lf 91263492096038) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 878297595049787416) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349391) (lf 9371873817837565493278) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769480) (lf 6051171644292049518604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712114389) (lf 855781789896507442) (lf 16712114389) (lf 16712114389))) (node (node (lf 97316511015053) (lf 109964048269347) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816485367955) (lf 927847088837476410) (lf 102816485367955) (lf 102816485367955)) (node (lf 778329) (lf 855760899175579660) (lf 778329) (lf 778329)) (lf 115457138711704186097745982)) (node (node (lf 1269787) (lf 7822257235954015617040) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 116009483075620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 843877) (lf 1044916484390223892) (lf 843877) (lf 843877)) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3195253) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 954858784151683100) (lf 26940786647049) (lf 26940786647049)) (node (lf 6778593349) (lf 7674584199774221926408) (lf 6778593349) (lf 6778593349)) (node (lf 7449960527) (lf 7231916403891613597738) (lf 7449960527) (lf 7449960527))) (node (node (lf 9463480452) (lf 12886237212) (lf 9463480452) (lf 9463480452)) (node (lf 97318524510375) (lf 927847087629516840) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465414) (lf 8781316788803793485836) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114783975) (lf 1044939574134423612) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 927851487487967304) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 1117009268706312276) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023623) (lf 8560226075896518934540) (lf 2023623) (lf 2023623)) (lf 2105593)) (node (node (lf 4228112399) (lf 105563317043224) (lf 4228112399) (lf 4228112399)) (node (lf 855786745484361882) (lf 1044951123436044330) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990851) (lf 6494019616045590200356) (lf 1990851) (lf 1990851)) (lf 3522871))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289445) (lf 1117002666804314140) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 792708304966385672) (lf 15503794375) (lf 15503794375)) (node (lf 1144045712696787118) (lf 1098971775351881770) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 113810124972175) (lf 1116999920575774750) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458746023) (lf 7822257252446690033710) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523123217) (lf 8560036924712169029644) (lf 44535523123217) (lf 44535523123217)) (node (lf 9445854497302812360920) (lf 130857722298428) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 117110136316053) (lf 864774701002719248) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 129756533161992) (lf 134702322458773) (lf 134702322458773)) (node (lf 2040025) (lf 765690006005432334) (lf 2040025) (lf 2040025)) (lf 3178761)) (node (node (lf 319523) (lf 9150341748868272947224) (lf 319523) (lf 319523)) (node (lf 69823216705583) (lf 116012436029496) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906676933) (lf 801730897383931940) (lf 15906676933) (lf 15906676933)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 7600896311467144855576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015911309471) (lf 1153052355081388115) (lf 105015911309471) (lf 105015911309471)) (node (lf 8121032745) (lf 1062977066414964772) (lf 8121032745) (lf 8121032745))) (node (node (lf 7379382255801213173892) (lf 107215269789712) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094042155) (lf 864793393640194078) (lf 4094042155) (lf 4094042155)) (node (lf 128107132035271) (lf 1152996279987961864) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007157) (lf 129754183729200) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 1144013272338382900) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318457376912) (lf 954868686199095348) (lf 97318457376912) (lf 97318457376912)) (node (lf 64327135043605) (lf 1062946278478315532) (lf 64327135043605) (lf 64327135043605)) (lf 17249034477)) (node (node (lf 31337759301641) (lf 864786795630805008) (lf 31337759301641) (lf 31337759301641)) (node (lf 1107989974220062870) (lf 950363984509779982) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761941) (lf 765693304271880212) (lf 761941) (lf 761941)) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3260777) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 105563719712796) (lf 1384489) (lf 1384489)) (node (lf 140750441922736) (lf 7674485120582419595272) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925227) (lf 936839987327369254) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 105564056256536) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060967) (lf 6715398561528040243240) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772278987) (lf 8559928838321111941132) (lf 15772278987) (lf 15772278987)) (node (lf 16443547829) (lf 8781505960878864318514) (lf 16443547829) (lf 16443547829))) (node (node (lf 114910844559503) (lf 113262583201827) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929043885775664726162) (lf 7822320309438543102010) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 680007) (lf 129751767810060) (lf 680007) (lf 680007)) (lf 1153061709118619886)) (node (node (lf 10671579283) (lf 954868683783176208) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487979) (lf 950352991003951142) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1153002877057728532) (lf 1892581) (lf 1892581)) (lf 3375405))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 105565196288028) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276696404162) (lf 6494001586253917896712) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523735087) (lf 801734196187250730) (lf 8523735087) (lf 8523735087))) (node (node (lf 43432789794827) (lf 116559171977244) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015240155303) (lf 9150485872852442087464) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300615) (lf 6567779557548658819084) (lf 114912858300615) (lf 114912858300615)) (node (lf 2039929) (lf 936856480001851452) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 1117005970372755534) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524332597) (lf 9371873840927309676616) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777753) (lf 9003056020057410568204) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 105014031999119) (lf 1116976278524887064) (lf 105014031999119) (lf 105014031999119)) (node (lf 1126002723126591642) (lf 1153037514493132842) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 7010528450110397169700) (lf 1876069) (lf 1876069)) (lf 3326265))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560081976655523119240) (lf 1117009263874179100) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503777927) (lf 1062946278209880072) (lf 15503777927) (lf 15503777927)) (node (lf 7449944113) (lf 8781505956480817807402) (lf 7449944113) (lf 7449944113))) (node (node (lf 113811198697611) (lf 107215269986344) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 954868685796442158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 663569) (lf 6567806579146423091212) (lf 663569) (lf 663569)) (node (lf 1153058410315186392) (lf 1062977068159795262) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 7822230218758660702340) (lf 756683904920027152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 950352989259120652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778333) (lf 9445525677347623534606) (lf 778333) (lf 778333)) (lf 3293449)) (node (node (lf 1368227) (lf 6862972505321892069400) (lf 1368227) (lf 1368227)) (node (lf 69823216672799) (lf 116011630624828) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369543845) (lf 1044925280483213348) (lf 15369543845) (lf 15369543845)) (lf 3490121)))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 927847086555775000) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866527) (lf 6272523563778688778248) (lf 140200551866527) (lf 140200551866527)) (node (lf 136904835915977) (lf 1071986464693010468) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454317793767399556) (lf 954870333050617872) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4093992973) (lf 900825489194156062) (lf 4093992973) (lf 4093992973)) (node (lf 128106595131529) (lf 8781532959386884407304) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528305913909) (lf 1062957276010676272) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140957193) (lf 927848737836482614) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 864793395250806838) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 801717703512834060) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17181917428)) (node (node (lf 3825410057) (lf 9371729694952907980816) (lf 3825410057) (lf 3825410057)) (node (lf 31339772715033) (lf 950352989795991572) (lf 31339772715033) (lf 31339772715033)) (node (lf 1040479) (lf 801722101559345172) (lf 1040479) (lf 1040479)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 105564390883356) (lf 57727112241189) (lf 57727112241189)) (node (lf 17181450416) (lf 7674512142180183867400) (lf 17181450416) (lf 17181450416)) (node (lf 15906726091) (lf 1098969576328626214) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946296333) (lf 1116999920173121560) (lf 1946296333) (lf 1946296333)) (node (lf 61026049810471) (lf 9371729708147047514152) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436383245) (lf 6051198665889813790732) (lf 5436383245) (lf 5436383245)) (node (lf 8523817079) (lf 15838183480) (lf 8523817079) (lf 8523817079))) (node (node (lf 114910844559497) (lf 116561118781524) (lf 114910844559497) (lf 114910844559497)) (node (lf 33538930286643) (lf 9371900854828492554298) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038938879508502) (lf 7674701295563557027852) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1148555360443678910)) (node (node (lf 12550627467) (lf 9150539902853831098384) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 950356289807319082) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 9445804903823055896596) (lf 1876131) (lf 1876131)) (lf 3195187))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 105565598990364) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276495052932) (lf 1062940780651659272) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773485263) (lf 129753781043242) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81605370723237347941498886) (lf 810737553727979550) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 7379508373079091216430) (lf 131404458762415) (lf 131404458762415)) (node (lf 936862535504150670) (lf 7231862344203410636812) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 70926621024313) (lf 1153029265336860732) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 83417800140907063963435012) (lf 1144050657881211000) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 9371900865823608832078) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901705) (lf 1153051256375214092) (lf 8120901705) (lf 8120901705)) (lf 3227907)) (node (node (lf 104464276177038) (lf 864778000074522648) (lf 104464276177038) (lf 104464276177038)) (node (lf 4094124061) (lf 950367285326413872) (lf 4094124061) (lf 4094124061)) (node (lf 7852564549) (lf 8781415881189735350308) (lf 7852564549) (lf 7852564549)) (lf 3244349))) (node (node (node (lf 92918464454791) (lf 79169333723152) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 864783498035396638) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 7674647250169005228040) (lf 40136939708425) (lf 40136939708425)) (node (lf 8657903697) (lf 1062977066817617962) (lf 8657903697) (lf 8657903697))) (node (node (lf 113811198828687) (lf 105564793757742) (lf 113811198828687) (lf 113811198828687)) (node (lf 401455) (lf 7822320302841473335342) (lf 401455) (lf 401455)) (node (lf 14027448465) (lf 7231889365801174908940) (lf 14027448465) (lf 14027448465)) (node (lf 8523833451) (lf 1062977068562448452) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080579607) (lf 954842291477118992) (lf 2080579607) (lf 2080579607)) (node (lf 34638441930791) (lf 116007872462860) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007699) (lf 1044913185855340558) (lf 1007699) (lf 1007699)) (lf 3260687)) (node (node (lf 3557105701) (lf 7822203197156533583896) (lf 3557105701) (lf 3557105701)) (node (lf 11732696719070564040734) (lf 134154579509308) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7449927719) (lf 855774093315112996) (lf 7449927719) (lf 7449927719)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p25680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31a41528c290fdb011c3dec0ad019d1e3643387bc8edb1db43c647e98c0218b23efc7ed107e214a22fc44508bd1f7603082308f8307d47a447ad8b6a1eac434882a8f3b219c3d4476183ea013c2fb820c8ebb1d843d647598b6a1d9c4184487907e1e721f1c63d0c7e16521c1c4490b290e060fa85f50d2a083c007833680a3320c7b08c3f1e960e043df8c6904c20e0c64c82d703ea0144105804718520a7c646438387021d741c140519ec230fc2fa8ca7070209847a885eb09563dac6418ca10dba175c2db87bf18d2121c64d8039088207d4117823100a2018461b80a707061d6464c838d18fe052c34980090d460f8c3ab47bf84c207d416787bf041616dc2dc8f5e890f098424381f503e207cc6348c7f059e1efc10585b70b7208bc19684b08f7f002c00682310b820a3a3aec26103ea0ec43ac8c69059e12c414585b9001a082a3acc3b5191912c6167828c890f07d47a9820887070e0413081f50706011c7a9820a87c7219c426438398523d8461f838104c23d4464d8383194e145c2ef8c83191a328c0e485f107c61f7c3b088510d4a1b5c36e8ca10c0e18b21c1c38104c207d42fa820b001a011c6148c8d053e328c6348641059e0a3a1c0cc8d070632641c08ca70bea07d424383b1076631fc1b58f46890f07d462d838319321fa463487bf19060dfc0f78f61187e1d7461481c9090e20f416a82d3194a30dc2ff8057043a1ea43ac87dd07c5121e62d8c83070632641bf8381194e17d40f78f61187e07d400680b30416083c61b823704de0dac02b8ca118fe12c40a584868ec71d8c3e0483d83ea0a3c3208ca28f7f0ab416282c31e851d7662d8c83070632641bf8381194e17d40f78f61187e07d402380ad0416083c11b826f06d6328463f85fd02960c943df875d0f56085c15682c5051e191465247e999060e0c64c8c5b06fe0e0465385f503de3d8461f81f505760ed414f8c29008e082c107823704de0dac6508c7f0bfa052c10b84879eca0c921c1cca3191a0e0465385f503ea2dac2438c69053e30a4023820b046e0e0465381f50bea0a7c6148047041e0dac63f83b718b607bc641837d1ec230fc0a583250f7e1d743d5820b04de32842fe87e90dbe32a421a83831e891fa61c08ca70bea316c0f78f61187e320c0fa829f1852011c107836b18fe052c1be83b7064a0eac3b4c7bd10ce1f42243c64105a20a341478719078e2a021c0cc5b03ea1fa41c08ca104de17ac10580471ed230a21c1c2dd063204bc14f8c288703320c12485fd0dba17647b08c3f14ba187423d8f6b0d4a21343ac87a919061b742ec82490bfa297430e847b07060e041bf8b6d16d21a4464d8441090d1a46222804f0bee116a243c48708fa14fc40d8769100a21cc651883d105217f42ec81ef16da17c432586370c7619042da8ca518d22a1434886731e7a1cb432e84b509a13dae28a851719363c46222804f0bee117252ecc830dba17647b08c3f106a1d7442786a50a2a145c64d8837888a013c2fb845e8fd3316c7b08c3f19061fa411b826f1942176436e85fd1e22145428b8c9b088a013c2fb845d08f6187441b87630faa2972788cc5b1ec21fa41378ca119061b742ec823714ba1f4c3ae884f0d4929767888c828fd33d8461f8c831ea2326c2ef85170fd2328436e86a50492213c3ae87d307551fa66518f5119363d8461f85170bd61fa463f81f50412082c0238c29191a0724006869716d6297414f8c688f6b219c3da4a5d8c820a44196852d14b93da6646829f194631a47b3c6410c951fa60f78f61187e320c0a5869306fa0ca43de87590fd221347b38f51193611042ef80390a2e1a8c22986d70dba11ec3198ca09ecf320c1be81ef0d263d8461f814b06521ef43ac87d1046e09bc65086dd1e233c441d64f6183ea012c65185f10416083c137833d06d20dbc6508c7f194e17647b04f658f563d8e43487be9ec31a4c0f98c83046e09841378c5b19420df436e86a1109a1d643d487bd0962001c1944f5f84623d7600a828e9eb7151c1cb4f598ace14a27abc69506713d56168828a9ea717c46514f5183ea013c2fb820a9e9f011c0634f4d8c9202e41484f4b86aa32327a4c5f51e8f1a5419c800f041d3d1679e8c369e8730dc65280b31e8319141474f3f8aca169a79ec1f100ae0af410c479790de1e5a084c5ef0e39041e08380150211327e02a85fd04312aae13d82750bd618aa540c0b90b2918d631a8a810c2e2aaa3fac8490fe9319e2b685010b4d27864f0861513c92a1654282bf194a120c64f4a8598d2120c63346358c32185454246338c6a16dc3194f3b85ce3ce6322866c97032e042aa4f378c8e0a3a79ac3d70e231c4c38885d49e3f3c7c0f08f3383720092258c5fd043512ae258854309553cc62ba81a89e5f15d40d54f2d90d62032795c1b901753ca6407885f0f21202625c84e48ed71dac4044f2789f63c9623684e29e4711b427d84de9e431c3c39d46718e121c8a337c64505250f4633885c10cdd06b60d983dd0779068e0d6854703450f3e1e88593079d3c7e0c681b703c13c762f3862a9e3706ec0ed4f1986420e1a78bc09309593c562b183a30dc915de33a8ee88a5f141429785770a393c4e5118b2707362c62788cc3f0336320a787c0ab015e1652626c14f066d309e6268033005a309a626ccdf00523132786c0450191) (q (ReplayFast.packedGroup 6 0x20be0fc8ca8905b07e464148278496327a258c1f7096108560f78214865307cc194432783e60c9a195c1f306550c960f98324843307bc10c421d83de087210bc1ef042d0a160f8828488a71104229451f8a0a147a268c59d09a11476282851c8a33141428c472d8b3e1cb20e8c5a103a11cbe2cf872e8e57167c39547338b3e1cca26ac59d09a9133e2ce84ce89a71674269420183da080240cc82710311fde41387f68013215c004478790ae1e1a3b9c8570ee5207e434881e8eb721a43ad482b90d2213a3f5c8690fd51e1643487848f4321a43d047fd90921ff240dc85f103520a642f885c903b21ac40e47fb90d61fea3e3c86b0f8d161e43785868fb321bc3ec47e58fca2102412c7e510751fbe3f287ee8f0320943c04777904a1dda3f1c83f0fc51f5641f87d49047219c411475790ce1d5a3f0c8670fc11dee433877a8b6b20b42da4823905216d2410c82f0b69207e41585b48b0f20842c3481d9046161a29fc81d0a7d206e40d853e9033207c29f475f903214fa004c75f0011404e2fe821b83de086a808c3c3051a1724145900f80360ce27e8c18703b51cc62cf87309e2b1b0478a409f83f6027a62dc1f918b51f760fb87dc9e8307e47a04f5783f63d5a3e0c36b0f810e061b583809e77182c79d4f3783f23cda337c1f90cdd083e0fa820e841b07d41064457888a115a22ec44508b9054e2898152841307d4104420b83ea082a103c1f5040d08ce0fb8232846b07dc11a428b83f20a2a118c1f7046108be0fb822e845b07dc116452d8a1a14b2293c50d0a4d14ae286852a897b112425e4459888a116222dc44508b511e62238478852707e4149428d83f20a32148c1f905210a3e0fc828e989f0144627433983f60ce219dc1fb06750cde0fd8336866b07ec19a4c4d83f63132206c40d1fa13d160fc8f44956f07dc55b4f4d83f23d32806c1850349402e2b685a8a01315bc2d4500788de1552802c01702ed400e0718024a00303b47ffc1bb083607727b6c03d01291b3e3678f6c9ebb1c0c7ae4ffd86ba0d946fa4ffb8a2e2f9a3ffc8270ffd3dd67ba87fa9ff320342464f9b83ea3e6a3f9c7070e0a17523f3c85f0fe51e563f3879490db1ba442c886f0b3e21b43964ff78d963fd635886f29ee31c042cf83eb0d8a1cb23edcf710fb506b638083eb03593fce3a38fe09fe30e847f7c6c10dd13e8e2b58fa29ebb10947ae451b8a0a146a7f6c44d1e013fae23184908ad31a3c42e885f108914a62b485289fd307d41b94fe7889a12327f2c3731fca0dd23b2c009104a1d927d1c6b91f453f96025820a9fc715440d24fd58dd219547ea88609027209c4094fe18ae216a2400c86f10013f7e38486b10e3d3e163848f849fbb167c35f8fdc9eff07e47bf4fdd8cae1a343988fdb9efa210a294c50d0a513f6629a853307153f5e282855b02ba1a7c2cc851c9fab1a34423c849108d3d6628686b91eb11abe20f8f648a531abc2944fa38a1a3e8a7e9c8750f7721243dd43919f8e1b921c7c38f0aa60e427e8c6d11f993f3e0c5856b034d3f363a48fb49f97143435c85289f93136c0834fc79e5a216a7e2c08700fa00927e1c575034d1f2e3e58fc190d61f6a7dfc03d01951f2643787c88cc319843664fbd9efa21627ddc463102f21bc40b853e8d9b1b3436785d49f730c7c1c34fb790ea201e42488069f6b1c0c39c4fb38d721c7a7d8c69706e93ebe18f8181070d3c66360839d1e313eb62b88fab8ea616a20d6c32103593ea633e8e969f4f107c78d4fa58e8e16a27d1c16f0a513e862af86150dd13e7e303862e9f3b3c3c0124f9b8bd608227ccc4051e353e5e0dc81d88f9b217c3e646c78d921b1c2ea4f958e121c7a7c9c4130e72164c0ed4f91808a05c400d80ce9f1f0b0474c4f8d8a1a14a2292c50d0a493e2e31d8f48813f053c19a409d813a002c04f4f898bca18ba331c6610cc617527c3c32d079d3e1619683d29f070e6c1c34f81881606440ed40e38372038c0ec47cf8fce1f3a7bfc641051d3df6437886c9ef7167c36283f70e593de623684ae9eef124c406c80d1eeb21ac3f8480f90be203a7b9c41703223c6a7b8c86b10e13da62b78f689edf061c0d34f6d8c021cda7b5c18b034d1a9e35386ad0ba91e6e413879a8f1f21ac3c74f698e9e16a27b2c1871e3512ee0df84bb0b293d8625c8f229e8302b41738f408f5301e4307c7a910ce1dba306c60f0c1a15527afc6450cd53d7636887389eab01140674f53815a031a7a5c5e50c593d262f2864a9e8f04bc0634f458c8202b414842c586fe17fc1624f43816e1652654c2d10c820a3252ec0ad1ea903460fd8a5c819b033400680d0994f05cc0ca83ae994b15cc2aa4c838c1619147ae8234957307ec64146098c12137a55bc2d90c0e09a43ee4ab5956e2ad41968ab89937078c53f4c9983ca273a641c14f06da3d5a162c1ed04760b1410b4c5b8166316a63fc605095131ce78780ce98b70b4c1474c3f8f3a1e7a61bc23f18b52db60a7804502e12dae2fe861c96d311c40124a858882145c2294a8183f617042e48235002e0cea52ec015003608d42e1833a90ab159c2aa4767809a148c0bc46f98ece2152378c6f10a8a1be2429c1bf037a00923abc757001121461728061051e170411a483d837a0f4a418c1ef06fa0c9a3adc75b0011075e0eb810080a332340288c73052e) (ReplayFast.packedGroup 6 0x190462d513785da0a3a3e5c39b0f953fd63a88ff4a26b1afc3a1872aa1e31a5419b50958b9643c484a8668a26700f40969050a2631934272512f893e17a4021845ca00b1564802512d829a02c401250458e024112895c65510ba1b1482d51298ad6021c0b681a4a24f1a4c41851258c82448e2f8864aa24318544694e3185aa0a3a6e4cc5d1bee37241238c5098bb38c411d825318b938c6642823d1c61447e23d862a9b8317bc2f9872498af185c5204c4398ae0944122825d1885315e6e08257047e315a6e0cdc1188d399e6f682a71a3537666ec8e691c0a0a5474a4dd99bb20a5c1508dda9bb337a414d8e509ba319148514cf799ee381469a82a31d2933de67b8d150542338a67bc2a7054a37a266bccd71ba2395c1538cf69ba30a6c14e8d1e99af37446f8829f19ad34ce6ec8e03053a34ca6ecc29f05363382680ce671a020a9c6ec511d86f2053c19d511b9a6e381c14e8e6aa233446414f82a71bb94466682829b19c9445e006801b02e54456005801702e5444e11f82451bc9444610286b706e5443e2f8820aa21b00dc01d80331991442e69286df1a7908262fa8208a213380c69982a31d25441e0238206a20b0ee46974dc38022031a675cdc31c66437c67541098d6a0424292510385aa4406322828c9b83092c6e050ff84da081a7e6cfcd0a8a3eaa87ec5f1041143ee0228178a1f3166c06281caa1ef15942d4501d8d7e407287ac04920a143ce025804f0a4d43c62e285cb0cd943be300862b21db16e433650eb83f607e41e7890c899f160426750e78a4a439c7c650e99f1a14940a790e7809a05c2111c2230c21439600580c8a1c712e401250e18b8218aa799c0450092149a6cac1991b2914fe403853e8e7b43540ef81dd031e3cca075c6cd0e79039607280eb0049437e02390b8a1bb02a408246618e72198439d50db8376077286cc5470aa212b286bc5c90d7543560db818d03b53a1e14a8e868fb71ddc41c41ad835a1f6c7b850d3896a134a816c18f2059217627984b508c6217281bc4f3096a40da868c1e31561433e27f85aa9f77060c7dd50a78306118c1f990a69f271d347c950cd96be196458650cb881e03b40ef4f938b5215142a38f929033206437450c98ada140425750c78ada14042d650c58b92192a853c0db210b429c0e850058b2e11348424dcf8a8e16a266accd5200a373c72582a719e9401614a82a3054233ea6e7c29b053a343266ad0051bca335414f8dcea00b401466982a51ba9430e14a82a11cd5430614d8e96a00b0a6414b8cda9df3170c35d4865801640123c5c04b0edb17d410744818e86195c77c447d8c2a21220d0c50508fa202c40a8f2d102e1db442d81a109021b9a297c0d303a1147e38287208943013422f447d8a0a14bc28f84a103421e2c3b6881710ca11f2250c47f0912205c42c86e6892f128424b85548c0b18143018554a17f13cc7bb50bd8b2e131c81a851ca153179c85450bb85360a8472a50b98be2083a85bc69f0b2e0e4243cc44d0a351f3e3e78878a16b3ef47b847cb83020c841f586c5035a1f2c1c3417b8126062c797417582f6003c0ba50b3801a025a858c559206d42be32b8730a15b02cc01250ab810a009241dc0b3107542a62f28724a14f1e6426a50a58e020fbc39650a3815a0a3a850c05b1ed911f623e86e6a13f100c21b509d8a861372822c3ef2089426e0dd8f84a133011c10746238c46189c2ea50978c76175284ac4110e71424e186843685130a241ea50918c0e002c119508f8bde116a846c02501eb06e407a81d8a11718542af86bf0b3e12d42318655099e2014403886310ea15fc395508982ba36da843c571034d421628c90350991213e42784c6a107146483ecfc70dc1218e3f3881b092205f483e48199032218a372c39d0dc94206387873ea0ff153c257507d80d606aa83dc6051e3941e623684dca0ef062c0d550758b02131a839c2ed1e7141c60248458a0df118c64c506d83c241ae07980f9004941a630d8ff0a0cf02340d1506582aa01ac0d15063811a06aa7f1c5431fc5189631285d4a0c3061c0d5505f8c76192a82ec44b0d2e14927aec7471eb9415e82b8730a0b7201c43a87309eef11342cb8f770a350e461c8851ca0b3012422d505781a60f940ee50558b3e0604362881910ee1caa829c4cf1f6e1caa828c0a90195413e2b685a6a09b010c04b504b8da2109439f50438d7e410a824c41f208f1c3c39c4799900e1e62822c6570e5d410e32a872aa0831604395503f850e0f5281ec01b02e1203640685189fdf0e8c7f7503b808611627b0c0e71ec140e62b7874f0b4940de226851b098240d63fe8810a06706646434ff98b2e11347fc851aa06315947d2502f899e1a1c3b5c76b10953dd62468f75098140b60c68024a057077c814c1d9037610aa813c5f308b540960698142a0473f1c28c50218cb2135280fc7030e7520863b288209f9715947e5501d8e021cb27eec7471fb9406e2f4845aa033087c1cb4ca999521b8280bc615092540563ab87829ffb013c2fb820e9fbb1b447da4ca98a76123264fc7030e6d326625a84ce99070da4132839490df0cb41c7486b9002133a434c04d08b5219e32b83f50e61217e10f838e90bb19542674857807e010c29348518982133c427c8010ff121263a18fdc9083079c64c483f86c63ff241dc1f910a1))) (q (q (ReplayFast.packedGroup 6 0x7443cc90aa8b0f12d44008587246714dc64c51d38c2a474a918c14709b60502917cec306be37ea916d0d9034947ae2e285cf0daa47aa915c5bd0b8a18aa462c5c5088e172c22488c48723156c1c844c38b02130a914c26d2415489e30a8feca44b066c0cf8f769b83370422b52238d7e1c041f8886ca443012c106521f8bda3d9a90ec6bf215d486e02590b8a23b44741b952198152040290bc14f067148462df85cd0c95483e30a920ea18b1594813cf8d204e46f26d2c3090186345a2ddc5bb218915e63208290899309f43119210898b13142bc84c8988331046d252158e924802909c5450a8e0e52908c27d04ea181c78e51f98e9a47e2907c3031091406e24d901aa41b1e7410a44d989b21652112c5470a8a0e548d4822488e311c404284aca41717d48c14c418336067c6205033833636c26d2d0331b494826320828ca40f17d410652059ce239541508de0a40711d427252018e061c828ffc0f109c1473e1d391cea047186c2cb844d204508961128024a3fb03f401251fb880e3c827dcc7cd1f7147e62038438a3ef0fc480e44a18bde1282372c6c10dc947d6133805b0131435e2dc90d686e307d41b851f388223f32869c281077d215e42b81a4931f185430b898ea157196486950758016003408045698ad21ba22bdc57b20e93f762b684fb08da129c2578043215521be20a886e8847108c7ee50838c2a157c2cb844d0d3e420a7dac7471f6947c625a846323b147be2d3854309c547b66f58fef1ca53ad636086bf1651396672c8e751d6a0edc7684e59a3da39ac1d98e58a3db0ee41da8eb0a3d7111c2878554a01b15ac0b3900ca047156c81151e99e9617948bb51e785b60b5c39f51e3865e478a8f2c5410a9a06928f1c18502a547862a0854d034d477e0c48068a35307ec0fb83949fab11c4034408f811e46b48d44c57895e12a42f4845e91b300f404c48d78a0a165c40e486b91ae2364012480d8c2a315a34dc6550d361a34298886b10851b8e3b5868c8d371afc7ea45b5901a1232195c69b0d320cac3b185b4889f13cc22784c08a671b8c29986ea9eef13cc30a8f769f6f1afc32a87311f6e434a811d0230dd5418e0c59062a3b716a42a291daa3bb106c78d4dcf9b9e077a8edc703084e1ce28ebc4f323ad476635f87010caa414a8ebc597089a158c7d0861510b6218479687f50a36066424951d5896a474e231902ea3a315b427d85a6a39f158c0ad90b6a39b064421081dea3971eb410c51c98b3e3df440b857f2371471e27f85a70a86151c26f859103b147162cb8878a387171c0fb81f90b9a19a417a51c18c2e18544f550bf8ab242fa7bbc5591eed3fe62ac8ff8a36f158c8db513b827e45d2637c25518dd449e1a2912690cf1b14433418d831a0762860c35d22753fbe14a90c08be7158c7f7445d8be61172850c267214138c63228e30a1ff010487f509b882e426a52ec1f914b920b6173882ca37f061c7cc51bd8aca149a3c5c36f0f1546ee32a84cf0e5d46e635f872ca1c7138c270847521c52156286885490a312d442851b78d820e8c37351b5837607628d9c1870356038c7e251b18ea643da8d7c7511d971ac43924e219c423b2c1ab83611bf13b2e75f8ef106b6381a710cecb1c420d4c77851ad8b8a16f431651ab8aca1492484c4490b96111c2e284ff1212137a84ac445088e17142de856d0a02129c25480910c5938660f288da921303c433584dc918b19ac27248ad84da082a2c9c5930e4122063a98fe10b5621f427f91ad1f5615b42a28f690026172c2e285bd003218ac46289090cd210fc1898311027e22b41058231110124262e28703212a1cda462c8bb03c646aa45dc8bf0c2a22ea456c8ad03c62312440c8810cb219544844881995a391411e8e1890fb21f445481e7110121f60f181e510f946b646a81e3117946ae89088daa35311142238575095934ce86c8f2e9a0334cc680511b8536307a88cd11922350f1e1e3859489eb13d480251a78e121c82743ce871be1468636891a0a34b09bc7f251a384de46128d0c18b0aa940de226894098bb02b414840e781ce12e426f4c438b3615840ac90368a47310c62e85231bee0964628452398ba37a222ec52308b9411e20e90468c4b188431251378166191489b50b58ac642d47f743898ac61b040c08fef074621643e48388a33f002c00a80caa33b01248cdc5ef08bd466632a8b4aa32f181c13085eb0416002c118519586d20f4a8c9cb530cb62d2a8c8c0ad1efd209e0f78826987f30fc10050a1827242828c7c05b012946360fc82910b9600928c5c011019d4626023910ea30f02b414551858bd6460e023820aa303181c117517f8bd609c48bec041041545ee3d2877700e945e603c87770f4945de2e0864aa2eb09cc18e51738c0e3d2a8b8c4a3013145be0f188b8a2db181c119516b9546113454f516983ca26ea8a7d14f154d459e1f88b1e8b6316c4194422d80c208b28b2c3f91669458e02d8230a2c3016c116515f8c0e08c28aec05300f1456e086805300e9456661f9146a2af0fc456a515587ee0fac54b5153839e03728a8c0552285453e1f48b34a29b182c118514b86fe085a8a4c0550435451e02b82c7228545160cf8074a28717fc10c5141954e0794535513f92de261c0f1897ca27b015c2fe8218a2770d541ac8e0a98df094412b8c6ea273) (ReplayFast.packedGroup 6 0x1bda497c62504f9187e30f86f691af1e2c90d8722906b144c28883368ffb1cc429d91ba8f5b195458346ff9576036c56746fd8aa20e5a374c44d202d1b960238f528d3b15d4916469b87da2c7a1c1c50f0705161e14f8e548a6f16f42e786ba86e307ec1b845339f4626da298c5751e2d088611091de8a5f0b3c1e740f781ee47f2261c7eb106911ae184868e88cf1024849444f8d3e3f5c7e38532877f3284709823d1c850cae1df887081af41f428e407d80fa035c29784670ae23fcc2d38eb509ce13fc195908324b22d42195c52f0ae201f47f985a709ce13fc8eb859b08ce3ad42af80d70c2a0cac235844f21162d245919067089a0fdc0aa91c5018a130a227cb51169a113c833432b8c2a14c48458b49126e2c8c49d832a8a633ad42af85a116a22ca45a6850503060e843fe446780fa035c29785711fe6169c83184e709fe119c30a908b169211a683b8f6b00d6055485f446796a22b545a68f6b0c36113e23181551ff1021e34f851880fb035c29785a10ae23fcc63385a7168e24d44988b4309ce13fc35f855b1682298c32a84b5036201f4590818307ee1e647db873115e6034c43888731e5a235c4148fd70df61c044368b13165a2b340de808d24ce0c3c0d581410a9a06247ce407d8b2e156c35f9063159a185c03e8b131aee40ba03ec65509ce41dc043807d089e210c343444f926224d47be85870e621c041f28b2d10a63e1206bc4690abe1a6c297905b0ad63fcc79f8eb509ce13fc8eb859b08ce08dc29b885910b621843e48f7d0ff61fd406b908b126e2c8c49d8183073a0fdc4338f7b23920e2c39885810dfe1bf422740d790023ad42af894b128e2d34298861508c612d406b45379e7e139c7f98eb50ad63e8c29b8fa121160e7459145379d6a495c7d044679d6a157c235861b0dd2218442384668a6316845948fbb169911ae2af85a11586060c3d644698d3614bc82d85a11fe6319c79f8eb5168e24bc4998b2109ce13fc1fb8a6303060e745a0903f1f6e06c42cd8655096a14c429b846908d6036c398887110e6207441487cd0dfe1bf4372886d07161a748e5469b8a5e15ac0c591290d3611ec813815520b642dc79f84e709fe475c0d8908110b61e3c87c484986022122840c52f20b615ac831869b1e7e13fc273855f21021afc374908b159d4206297856b0d36062c23d90b720b6418c894902702aa3cfc27384ff23ae06c47d190810dd61e4487c51d78a5e29ac8458a64a3ab11cc2aa50f987c243e285bcff30a5d1a6e297856b20c63e8c7f98c671e7e2d1c27384ff168212d45668d770c2e0c1c34d505b8ad63e8c7f98c671e7e2c6c58984e709fe422c58a46e98c360e94374503f8caa416c64c502f82ba42da195c3f707420caa7f8c7010a15123e40287e7091d21de429903f004921b630b8ff08f37195453246cf82b21472297c6cf0362319c4368a1d09e618542af91d5144a40bc50f84ff1e7e169c5108543089a146434b852f142619c492a8ed7038e07142629035238914be226855f0b420fc438091b910e221cc43b88d70fce1e6c259848d09be14f4297502f8c2a13cc25a84630caa40ba8eacc67143a185427987030e8e3e942d5854509fe1cdc50f864d23a921b60f186ce8f5b2b5456786bf0afd1b3e4e7856302fe16843678a6b0d7e319c531857f14ca13fc79f8a670e3b48948eb457f89e6217432a84b508c62014829857f10351b3e4e7856318ce1d1c53190f70b5618542798a6709fe165c2268a65096a118c7ba43bf9f820efa233c3070d1d1196367923d1e3a1c72227c46708ca113c3d646538ae2418a22ec04d08b9142e35f886c837b05940de4509883a13467d285451f691146121915081b307ec0fc83ce81af41bc26885090a16113c24686530c9e035c06c8450891f118c274848ea01b4034012526d8bde17b4292476b8cb21daa810c04502e52086276846301b64082228c451104149ae1f68afaa447060c0e8508590e6408e41486e0a0430fb432c908490f3118c810432b8b2e156c28281830d82168430d902320d2488c40c885910b611943e48f7d1e5a0e1c8dc88790dfe0caa934c059004941a62af90688f5b1eb48a1428585820a128f1c02d040106f60de91e2a4cf02240b581a2a4cb018408052639e660322837c4e920dd498630a91d4a4bf201426a525d8a023cfa92dc5710b4d1dae346876b09a91bae30a855f10521bac29d8fa08a3313cc28c524f874a493a92cd08b1691459e1fb9166a4af2c6c1ce8b28a1032c6c1d28ad49aef2c4c1d28acc9593185c30a8acc8657052c195481196420e8456647fd88c6206228cc597089a185428c472d8c2e2b22261c80b10223df43fe84c30e5931ee68d8c7b021a35da803c6d3200d10663688419210149562f784568a33157c28c4c5788da13f462b525381263cc235bc6b70d561752928c6bf036a0fc43809223237221c44398fc110521b841ab834507793f9e2798fe6995315b427d85a48a3314644088f2d0fea216c654524f8c2e14ca926c3d52497192425e45f38c2a17ca924c5b70cd93e362b28f8ca48f15b423684fb09512da62238b68a0bb087c43746eb90521f9c375905d0919491629b881ca4871b4439b524189fe3cfa91fc2951c1948f62f2862aa47712d446b5239904e01543d452378eca1ec291ac61509e61a323ccc4eb01b6)) (q (ReplayFast.packedGroup 6 0x3eac2a38f98883f107c268500581824012232c70308c9039607282f69fef1d3c2b78ff6899f118c2768655099e44d27c1c4211f5d1f3e3e7818106423e0a93ec2e1063149ee06081caa48b4914438527981fe3ffa93bc56d1f55060e0c187989b1313fc6c452498c76492482f50f3a1e61db22dac559089a13a423185b4a4eb0b4c840436d8d2a0db20c4c189035546968d28372a4e725c462c5271809a1162937c01f004607041c1526583d2074292cc697202d495e0f281d0a45f43f41048724a45b1d047f051bb868a46ea912c2bd00ae3cf4910c0dd0f021ec290ec1d50162363e6c78106a3fb04f406651e38ede01d28a6c2db2299476e0ce802b00f5475e2b58524a02b405489651cb904a1872542c039150921be0a5886ea3931e7442651c780aa17f4125821a875b0df41d64f9f84d23e7a7a3c0a91e8d46fe16f8c9e8d47145435148ad808222b2869c0c521a51f6e30e87db00f5456606180c51301434e06189609cab39540ec50bda0d63c7a846c18724ce37cc0d581a70a0602040b2908ca1270b649324ff19fe20e32842c0ed23993f663e68fd8a0b72f6c5ec837d17713dbe2b88f6ea053106c7b2451b82b2146a804c3ef0df53fc6405880120dd1b3e2cc86ce8b07160c85e4fef8ea616aa3aac75520113fae04481a89f8f0fbc4388fc10df5190e32184bc9597392c21a8e708e670fbc32d87010e6529f626d83d087db29f41f683ef150d29f653e83f915953ebe0c38fea9e5f17d482d4ec783f607dc1c74eab83761c3c20f83d49cf316cc10d4dc79cf2371c12583be9cf307f412b83be98d339e42448c68984f00bc6134e418ade16b2705cef51ce20afc72043ad868a0eb21c8c69f072137ce0498f2e9bdf3d343208f43052136a6383864a9b1702ac06443d983f607e41ec4cb38c6609cc0d1476b81aa1daa652c9b906062be263ccd19023e31e264cc5c9067526f608a810f184111e630c89bc80bb126402e8478986717848f149c19866047c65943e995d62a2c1f48ae289b3075426c49bf8c5e18b43658ca4936f17bc8478457009a43dc38d8f8c935f3bbc4d4c5771dc5268e70390c31fde392a4cdc6bf210a47da4c4c00f067525c612982471b8920fe6c5883f245d0d861b08dee86970d2c75647698ed20d141ad8df08ed337d41a78eaa8d6709bc7cd43ad875a1da48dd44c380561764244851708a6130c30e4585830e46d229dcc990a761caa0e8cf69137e1acc4db89a3080e27043a18f69137e16144b889b70d66268c20089a90746101c4e0840313360f944c481d110b23c5434b8f94934726dc21c89898ea626da4bfc753087d227e1d18fa0913b15142d446b3913a227c4db89a30d6626fc4bf8da91d8e26224bfc9a3136e227c44e897f137e1ace2b78755235e1ac4359860292ff26dc3a98fad12e226bc4bf83df03c6262481f8ec5074626a24d1cf69137e268c4c48da98b0a37cc4b849a39c1626dc44f889d0322102c7d78feb12fe268c4db897102ea0e9c0ab87531b513ebe4db8ec79f261d0c4e04e0b8b0a25c470589a912e2268c4d7897f136e1f2c7c989c08df706cc1ef90d28b0b3eb44db41d19efa3fc43e489b70d7e46e485287310b0a1bec4d78ec7135207444c491bf080a06ec4b88faf07a53b1e4db84011d8d07463e4879703063f1c16381d09fe326dc3a48751138248744df4feb8ae21bce8498da68c071c7c37886f30c061fca041c18901063cba759c7e7033e3faa705c9891be7078c4bf46b38d6636862f286f09b3f0fbc7f847dd85ca181c3ee47df8bbe1f7a6c4c5710b591f7e28b8a850fbe1a9224bc4970c6510c62e0862e86c74564100435fa05210c21a6c4e50a050d260f28a62813300540068098868f0d241a6835f06c20d1c6d043499b120d2470583511be10d261a483631be536266c48d8d069636421afc34d1b3e0d3c6da434d86ca0d7c1a68eb2a38b00540068094a3771a4c19451b38bc20d9401b8200a16f1774100486f86fa42da297c23b040110de200886f065a14bc21b47fd9efa200432a84d5039e1ff20dbc187035646cc09a81b703b1452e0c480e903b144b60a5815ea253325c2448ede86db0db4626510d896e13927dbc4eb1f6d42fe0fa81f704e91d863b0820d0bd612b285bc79d0f1a4524855c5b30651424e0ed90838356069c02c803f2259389e02085eb041933ae7178e2705360a7c675508181660a2a83ec5130a1a05e242bc56b02da215a82dc36f244140be0298029021a01e2672d02f19c914d629a853d092141061f5850a9d8709048a546478c8e0a42756cec31be63acc1a98eac9d87410470583411d85410619f83471bf513564008f7d09a940fe2058438859b084c1664d8f89ba138423a810099bf015c15a8218997f44346c78cbf0072337a6c7c031006a363a817d02f05420a8c69b502f9a2e0a9c74b4ce59bd633941528e06a02f1c0c3a3871e9f8f1b141c54fbb8c8e0a327adc1872052369a26ac4d509a614ec8204f5381de471a6d3c18703bd362e6d18da706c2362a78bc15d07c2331a72ac1b72365390e2b7874b0b511926324828e8327064c1c94d778caa2cd2650c74723b52a0627590aa871b15648e2418d836e0632068c38d05c60f0c0688a810525218e2af8862834315840d0494b89d6422a4a3cf5b0ded24de134831a8ccb199427249338d92) (ReplayFast.packedGroup 6 0x23b21dcc6690e860ee2451c8c308461b5c0d0808f11c222ec45e88e9212a22140608013003e032428a85cb004617147d691f9115605cc33488a2917b3fc40ac8fad115522ee32688bb0caa23c245dc74d23f5228e0ac8cce88473da4211472f84b60954623448f8622427a211c423011e24a42b8848f11de061c7b986af23d5123e44089448847068424784228c371c6c672448f91b622fc84a8951188605c44ad44239146108c39788be8847228c2118e1911dd108e0478929003e00642c290290209023e0d08f690c36023c21188ef1f26257c32a8fad0ea63eac87b88bf0ada256c24789508e5f07a446d45758aea111422384a70952024c8d6465b8e02410a30dc08f0342186c7d6874121ee1d0c3a083b105262304805872e8c37023c0098023003e006430d8fad0cb605c4435465b8342023c30d8fad0026172c01185c50cb619a445d817312ba1d4c32a8dbf038a3bd245dc08f10333eb40b8465b811e0ec4149461b811e3da432d80130a2a008c30d8173011e3da41d881a10b9617143a982930cd249dc1dcd22b1032056446088bb077120666de8dbf0c2a19544a9465b8ea649dc222922b11a644847f6461b9f5a023a149cf930525108e440808e877319547854171888a004c01191bd23561ae40b843898a1e111c2b591a0811f0e247f9808f11aa225a1c4c08f117a225a11ac1e511a1023e11a8f69011e1d1c47b8945088a004c2e285bd00323f8486390f7117224d4318809b206e186c0398c9c811f3da44a2894d0e8606847b48945129a0e2435f8701046a0ee404781870ae224d48f5846309d212d484290530cb624021dcc1a11ed225144a6823511ee004c2e585c50b7a006445c90950c5a19a430b8655126a026c0398cac8713239c03e88e711a21d047f0916e846b3da44758897046a22e44a285710ca63f843a0807d11ce061c7f991ea846b23ac44b8f69128a0ec411a88e700fa1d0c4a682938e0649ba11acf69128a108c48e83a303021b041d889110ac623ac44b81a10b3a172c00f893d245624d42318235052603b448983b917e2206211ac1a111d6225c7b489450ac62444211891d074624f449a8463245606042ce8235120203b4187891305e608441c483b98e82373a1c4c3a303021b042b1881907122f341dc8c0292270f94213894d0e021d0c2854235928a247436081a10b96171400c82ad046a19b4489493d9ed24252489c6590b3a48ac49a8e811c8a303423184ed057a206c92f4423922223ac44b8f69128a0ec40d085cb003e1714489847b2456108c8428901052619b432c82811d01108e473817f10422404211894d124b1d0c03e491fa37a1e2c8d54821836a2082489c9351ed223ac84a8896922323ac44b8f69128a185484a893491d722f47f988d5917207a446848bd83423da44a2894d0caa1c0489a88710b961714334810b0b3a004c00f88d10366032425a80c10b362e3440e47cf87ba2442178c2f102090d8675687cf06c21da23e7cead06ae1da2397c8dd12ba310c4a9448f889a15747f8906f0332123a2e7c7010caa1cba0d0c1a1127914de384838383760e0a0d0c1a10e123eb445e838311aa06ec0f188ea834306844ac8f93132506867b489571f5a22f4492891f03020e8c3a9853712261b0401185cf0676004c2cf88d50f9e43dc805895502e6253c7d881a0924b3eb445e88d50ea6078c81f88ea8a6f14dc8d889548a6f24947b4833d0a2a14dc4ab869f0026008c46a817902ba0f746da499584e2389a4c9c88111d51f3e222815502b246f44aa46db969a196457d46d98f9e1b6436d8e8b1bee0a8c69347cf8f9e264c36f8dfb054634b24c9ce1b0546355a3e7cea50dbe3a3232ec35b186514fe31c865c88d7012c1054387a4ee0f944ca846b0826103c581853f0e86407443987cd1052102c57286c51f5a3eac3a989fb0aae06041d187cf1e2a21b41c38adf0d2e2af418f87250e3e44446d4453f881e11ac3aa9277160111ae207841308d614fc4cf8fad140511ae2358f691f5a103c3a1853f133a27dc500446b9492265429f840b081e0f94235899309f215647b48fad15d227d480e806f10e61f9c374446b932a3dc443988290d8a11ac44f88711e5a29242ac840f1ed211342cb851b14a111ae4ca8f7110ea211c4388f2d149214fc2078af115de18544b384f908d52bc67d68f6914012bbe0c3838d02aa421a524d1b10a7e103c0e88a491f5a27fa524c1e9149d280e50181e914a527de0f48a50932b1014207853f132a3eac2b889f703d22922576cc7115cf046c61a47ad8152439486e453fa50a103c209853f1ea63eac584856d0aca2c0c5868c4314a514fe3d68741218e43dc7a992850816103c7b48fab0aae167c3a18ae916022c1c58581810d8a118c42e85050a7d1eb694284050816103c3d68ae10d8a3da47d58af10ada1594576871d15dd1eb67b48f530e024a14205840f08260f445738413081e0f442058ae9160e1eb47d58753182e155c2b6905508c62c02573c3e5237221cc43a8829100e1d4c8638ecd15ce17cc57e4ecd8caa217457283a31d994a167d68405081e104c4fb8a031ea627f47b48fab0ea628042b685ab13f61d0c27391f09fcb3fa47f2528383de17fc3ac52819896090c6e24da3a502368c0cf8c3ca503066c0cc8c80a4ff071c0e28cca8f9f1b143e78f709f33)))) (q (q (ReplayFast.packedGroup 6 0x8a419281ed0bba42dc191879e92bb1ca4212893b0c9a08a40038bb70b16152c8b191610c0e2f3c12a88ff0e7e412c21a8a7e927719341148007176e162c2a5854117ae1cdc49d91630c0e2f3c37b82550dbe2b7249dc64d0b16152c39b822916c6094c47fcad90cb22afa212c007176e09a45e784250ca319cc5eb4425800e2edc1348bcf046e0c941338b63005a42dc3cf85dd0e52193411481ed0b1a162c2c4854b0a9a15040d5819f064610d439f88bb13cd0c8e2fd864d0b161444289854b0db61cfc3288af511fe2a2c3278823084a3aac571833b06462baa328c64d0a96162c39f85110a26194432c893b1542208c2128eab16460cec597832386462f024acc65916991ca6394864d0452001c5db85890a9215342a0895909ca137409b831b04ce2d8c0d5819f0cae27e24acc7290cae19541148af491b31d043a8c5410b511ca63948bc70a822572394c64d045216342c5854d07ca0f540ed872907de1d4432a8a8e8ea32f140038bb70b12152427284dd026e424c05482a716ed1ca632b8a888453001c5db858d0b1616242a4854b0a9a0b6c8f382d905ae13945c88bc703c20f5411481cf1532257c54e4229800e2edc16b82d9178e2e440e78007176e14442c6858b05ae0f542898bc5178e0ecc5e0833b045608a44ac830d0a9a0b640f085490b120b6c2728bd30a96479c46c8a83155e09544a88729179e3d2c3a88bd691b32564188830d0a9a001c5db82d90b1a0b5c0f08b9105b62f4c2a5858b23ce2f142668bcb12be2a1c12a8253054e2f3c5b18b77094623624afc007176e0b6c32a8bd292b3001c5db82d7178e16342c5854d05b207845c885490b120b6c2728bd30a96479c0e78aa10caa2a9a4abc13d0b4d241e0cf892e8d5f04ec06645e188f612248388bc88a5f014c08b807886a7122456b4327822a01d2003c007064b0d4c5e240078476143429787a50eee001c2f185e10bba2f245e88bd5179e46748978b7716c600cc02a811f00f201d423d819d08ba2e7a003c52f0f4a1ddc003823b0a820c9c5e4803b064a2ddc357837d178207ec4ac895516c60154483895705ba0c644aec4350b51255e29787a50eee0c9c5e4803b064a2ddc357837d178207ec4ac895516c601544ab8129177d256611d852f064e2f2401d8b9106c62f4c00386af06f62f144ac895b85422efa4acc54d0a8216a41afc2df086a1cd41af495784764512483c10b026201e42428bca8d5f0c945bb852f0f461f5411d850d0a261abc1d48b9f032a408241ac44d14b5116601f907c864f1e9c41287a50eee08ec2868513106a2ddc019895708b22d8c02a811f120e01d41938b9e88b314348978bcf0bfa25645e5845908f6187433f86dd17ae2f4438d8bd488b3143422c49598a1a127422c4957808601345b18b9f00aa047c48348358a1a255a297c50d106a14bc01d803317922ddc4abd19d17a120d62868834800f143400388358bc62f245e8919d16ee0c961538bc4800f001c3d787d50f561e842a5854d04220e5c1928bc706fe08ec28685130a5e009c01b8b9f07520c9e0ca8172800f152c2a68211072e0c945e3837f04761434003878d0f3e0c9c809821b179e16bc297803b005a2f248978b62864f08ec286800100aa14bc85b8b630bc62f3c8978bc8864b0cf41a088351781001e5e28bc706fe152c2a68211072e08ec2c6858b0a22144c1a983d506762f041d98325064e001c73c4955807a143c28980a924d1254e36f8bd692a30a6c5e8494f974606745b3494b974206745b2493d8a821652483c23d005a0d640ce917b0a5d24163078074920721bc3b74901899a231e8a3883f8f621e0406f4769852e34da1e4cd171ca60a7c74b436185462eca1adc5b70b7219aa080c019003e04021abc83f06ae43046c6835b1b690d2e1a587691d59005e00b801b02010d2e1a5836086af20fc860835306ae36421e3c3c9078d230613388c0915f053c0b94889918e023c222801300323da47d287471fe6241c8e8856508ca16ac4578903120a13fc30a844d1112025c0378c9c918f24244448901115e07a446349019f5a2402229c48919450bc6244845280c302a409884db00c20bc23efc0390fbd1ba627986e891ef1d0c47b492f8052456a440c12b1101196e3a1865a852747e414945b58b2e16d2110c0810441146e2ae851a925b1d3c7ef465d84a61972494c06b184d1b3e2ae86ce924f177c54248c5918a023a484c909011d249605c924a8c9302e4324491d8b2e1302264c92f099115fe2cf857e92271d0c4a546e98ab61ba206bc55b01ad24463a191d891ef13ac8f848f18e863eda475c59721612386115839691ab00f482848cd833a01ea460c05b229922ee2ca854d03b5228e0fc800d003e02cc39e41dda1020a2c0dc81dc910304a408f8d128d5f066c1d44423a45a01f20d0c6bf2045023e0d0808f0846220446844238342108c44081e5129a249444b408f811e172c2e285091f4a1d1c33683b98a8a327a047c08f124622040d0c4230dae023c0d080130b96008c2e288a30d5e22ec46688c1125a05c4493817311aa402c1dc48d5811e22ec3a9892291833e4c49148bb8a6e228a357c8a308461b5c0c388c10d5e15c445d46af91461abc460c08f1f5a248a45fc80510e6133a45ec6c10302205a45dcf7323d522ae82485531f4d228e47388a31032) (q (ReplayFast.packedGroup 6 0x5dc000836f17aa082428681a9233a2f242ef844102be0da45e0869303e602545df81f504ca08a45db8bd30bfe0fb43d5881f0c6e448a194c15f000e2eac0bb800106de2f54104850d035246745e485df08820da45e0869303e60cf40fa85110a1e152c2a086d70dea18943508265045218dc4268bb717a617fc41141a9800e2eac0bb800106de19420afc007175608248c48bd081cb001c5d5817700020dbc5ea836917821a4c5e1858b067a02545df81f501ca45fc1328b63176e20c43b187230f5e08a41f68bd281cb08dc0038bab02ee00045e1836f17aa0da45e086930412011c19e850d0a262f3c2ec86dd0d421be43eb8ca680032f4410480071756462400081770a9615345e180e506d62f040af917f04c62f3c5db839506fa1ac438d8953164d057e5cf8007175605dc072836b1782052c2c5858d07ae00041048bc5178614348ce8bc90072462411b833d0a9a15045b181a9033a284c1ef86b10e36057c5118bd70f061b7c4378bcf04ca2eda072cbc3041214348ce8bc9000e2eac8c48001173e15342a08bd50652145c2ef8a21075206a2000cb9f000e2eac104804702ee02545df81f50a1e1434289854b0a9a15045e1800106d62f5419483531792145c2ef839b23120ea40d48ff5145e1b745e782ff0612099411489ff01ca07421d4c237041205dc19e8095177e001c5d581f512aa45fc1318b91179e2edc36e85e123921a921cdc007175605dc000836b0ca10d4e0038bab067f143441b4001973e0004194c19b178500061a98237067e2e7c5e0814b178605dc19e839b176e0df41d487d10fa61e743c68785065244b42d9800104350e6e1a9833f0412001c5d5854d0a82098c1328b63035211645e7832513a10d4e0bb800717560dd42fa918304110cfe2288b9e841302545df8bc5054a2dda0bbc00717561434289854d0a8208240bb850d0a2601040bc4209978a144c288858b0b1a08241eb833707aa10041cd8b7717862e7c1aa81c914ad0ce62a68541035508262888513067208241cd8bc316ee2f045e280071756152c2a6833f072a0d4c5b1804104c6081a104c20907362dda22cc50d0a92150441b84ac8737001c5d590df17a10826288851306722f045e28007175608245b18041040e098c5db8bc306fa0cfc5e28459173e072452a42098a22144c19c8bc1178a08241a9c06b178a001c5d5854d0a822f0c1a98b9f035207240ce89c886a71434289854d0a8205de02581ab02ed082619f8bc2812b02545b18007175616342c5854d0a820d4c3c585f5173e0e6c105920b0412002c5e28b7706d607245e083d7178606a40ce89c5139a091c12f83b3176e2f3c4e78bc7232e10248b6439b812a2d8c0038bab06a61e2c5cf802b046e09841378bb717862f3c02a85fd07362f2424488cd0ede1e7410d837b06fa0e045e0439b80aa001c5d5878b173e00ac2868f111ffa11ec19e836b119a240c5e04353812a001c5d5850d0a9615045ea84c306a608dc130826f176e2f0c5e786f50bb21b7441b8bcf0bfa2d8c02a8007175615242a08bc9095a00bc244861d106620e43ce8777043601ec1cd837d163a0da45e04353800e2eac0258bd516c615242a585411ea2082c5e48bc30bd62f3c37a84ad0dba097c1a944c3978602545b18b9f0056001c5d5850d0a9a15040ce81a90dfe08dc130826f176e2f3c02a85fd0bb21b742618bc91e2211ec3ed46ff812a2d8c0ce80071756162c2c4850d0a92152c7a88bc90a2e27b4123825f176e2f3c8cb8ab705b6479c5e984e5146219545154095800e2eac136858b012a3cbc45685f10e4519462c58722812b2e7c5e1800717560104136850d0a961504456917f1ea217d45e78bc917aa1bd428b86dd15b609245db91e1012917862fe8cde88a307145e2442586ca0d8a1f6c2b708a108a63008228800f001c5e14393827e169a193c54112ad0c9628685e0812b143c28981f700b600942c685892142025409980ba800f2f14003895a8453144428785e5212d001e1928007176e07dc288850f04522f4c30588c116c600b412983270c7617542eb85e50bda08045e78bd50f461b743ea819f075d0c9e4a88bc48647162c390422d8c7619b2114c229000e2edc116832706462adc5e783930cea2f2a1c9c13706350c8e193822d064619341148007176e16242a48b9109ca0e4c5e7860722c62d8c12986fe872715242c4864d09ca2e44193822d064608a412a86fe864f08b41148325000e2edc11b826704d22d8c5e7802d216e1e9433a877717960e4c5c88053033e0c9a1c9c137063108b62128323039a19341148bc5064a001c5db858d0b16152c2a68541086a2f1c39f83d5039e2e4455b8bcf04aa08b4133831316c606ac849819f01522ddc0e3811f12c108b60e6854b0a9a08b41f6837b07262afc1f88ab4884b23645eb43238c9a001c5db85890a920c8c2728ab7179e19442a485890c9a0c8c27284dd026e1ca4114858b0a96109439f8435063110960038bb7045215242c484e509ba2adc5e78255084a099c09b831916c616342c585890a9a150421a81ab1176067c4f34425826e16342c5854b045a0c6c21a8f810e7e2a1a191c729045210944ae8b6304a623fc4ae8b6304a61ca4212893b0c9a08a40038bb70b16152c39f843506462f3c8c0904b14f61964541432392ba2d8c129802d0e52) (ReplayFast.packedGroup 6 0x1d4c3aa90c70b422bfc4f545a19f56155c3a990c70eaa10347e691f307720f943cc864d20de201441481e3152a2ac41d186c10c2a4964373440b8ea616847c98fab1ed23fbc805855709ce102c50c8b3f167a2cdc35f92651ea62cec30a8197917e15fc41487e70a6a065c7d0440b9fde139c3a9900b1ed23e4c2058a27146228bc47b8a2b1ea607442408ad713fd120620780ff1b9d102e0d9859b24ca3eac2a3875320163da47c98f5321960f442f98b5516be2d74582861507de120485a840b165517ce7f784e70ea6167425a85f30e02195460b853b903a200c438853a8be712d47f784e70ea6402c7b48b0d16b62d8432c91d28b432a6c54c87530b3617cc4f185a10b9f28ac8678ad88b43168425a84eb030628c438086550b9e28464388875103a201c9194183881a3f348f98a1107ca060c4ff45f3a4ca1d4c3aa90c7219e17cc5838aff83c62ac447b8aa88be71d4c8678b070ea6431c3aa89eb077210347e691f30c9a0f943cc906f100a20a40f18a950be62ac23cccaa915fe05fc3cc4b0783c62ab254dc1b103662a6a581c58f0b220f4a54ac1e315292bf62c7871e95e303142634aef870e373a571cae3145d2ba63a18b3c95cb1d0c5af4ae38e8628c256fd0d1145d2b6656c81d095bb3f1c822476b86061daa4a9ca79149e0c0c53b8a6d149e13e44a94adb89f2483a56cc1e703ca275256bc3ef241d077e86a906b03bd2afe2e680248df70f9c37d487981b621e255acf7315452ace2f585f50de92abe272808e953b03fc0474a999536078c50c4a8f946247e450c4a8983c62a8a543c08d20c127ae0f18ab2905b20b44f54a859aa6385c1538ee88afb414c2be90548b9f0fc42e749118cb612d49228910834b15c40d2450f83f207ec20183ce82b7143c0ad89ce8d4f1a9c3924a838a1a3ccc6394a7ba1721db43924a5b801600540674a559cda0ae46b74a49998630840ce8d0a946b1c241eb4a039d22344414f8e4e93ef1b7c72d49f593ea39c41528d0893eb0a6414b8d3c934748144d1923f1d35268e85d82971bd91376223844909ba023a41ec9a3107a37ac14b8ddc907b430c8f6432f865e20f24f6c0ad1e8a191c39049c9815a2722354c7050d521c7a4edc9db1cce0a841528ce893b734f470682a31d35273600e918a8ed3167491d43c98792273414c8768939b39ac1528d0491f7006c47d49c9807a033a4cfc50d0b29264e008802102f126460ae8fd71e5243e24c2c6571ced257e835873c92bb1a7c06b495b8ad61492262c4f3089a13124abc93d1f55254e1f7847c92a325440cc819b18c5254661d819f1b2d24ee0d9832a92070a2c84080b703b10cae380828107de0cac85245259ffa43cc29248ff82a2070247dc00f019d23668078290919b17d484c48af896a23aa434c5eb0c590ee61dc85a8820f1ddc497410580b2041c08281b91fa24712117c0d51501064e11782310da2064a426c753087120ce4f881e9132120c6418883313b520c6418883312c920c60f38830906720cc0f381e312ed20ce4c281e9146920c60f289c4905b11344f647db8fb6094c12c8de88fb73a2c1278df68faf15c483047d38e9a10fa0d2c18703491a1e7ed86868dd3419437446f182ea22bc1b9469b851e192414681bf0b290fce8f991f905190fa61f4869b07ce0fcc54b469b8d362a4a312c6250de11f468d588691f191e36176805909b604d43c647a386d6481a3c6c0b302091e1626d85028c1f01d430791508f070a7414f8bae8e5316dc8bb470b826e169a37fc0292471075e02f81d68df317ac137862c8d4b42742d346a189fe47fa331c2e5028103ae385870d0cc603aa2f0c56521cd0bd60fb81f905e90d4e1a98c588b6743dc0ba450f82ba055c51044c3801a40f222cd13f03d207944ef445183ca26e21d4c1872296400a0adc15b14cd0e6e2f485e70a490d4e1a98e3886ef3f140d24361857a0b0471e435384ae3712194c41b20d90c960ba908884130ba484040e5856e0392003c209053200041b086411e92082400382a3176a19dc5d842b380ae48da10bcc0b182a1b745f9420984120a945fd42098532449400040a183f2144428786410be2175204ac2450bc1001e00382a517d9001e14c80010c8a07e42a5854d042e07f4152913706a602541759101051e0f0c00a80a117462fec5ca8bf917d2001c018825b03e6052c5dd8395056a015c2f0837d11f648da04ac299000207e4322821706a60a941048bfb17f21c6c04a4209853200040fc8645042e0d4c89b82a50a96150410486f5064a0ca415943538a22143c30085eb0ba90ca65fd83290dba2ffa194c1f904522fe2192c37f17e90ace2a5854d04220e5c120833d0a22143c56283ab040a1f442ea879d0bf20acc66f8b9684130dd45dd8209065a20b2159c2b31d8506a62a5854d0351085e15182a5175d082628885130a961534880833b03530b9c175839682ef11ec49340078c76001a0afc26322c503962ff8216812b1a0460040078a22143c0fb860b0462175410283770bda2eca000c007175605dc000836f17aa0da45e086931786082419e8095177e07d4286815f046e06a48ce8bc90bbe03944aa917f04c62e445e78bb70bc21b743d5882b0d410396194815f01ca2f141ef8007175605dc0008bc306de2f541048b6306a62f3c22c86dd064a29ba1a9c0071756))) (q (q (ReplayFast.packedGroup 6 0x6960c38b2d1f860554399859b01821a340ec4183830e215c2b885a709ce422c0d781831ea60aa20c1c1af08f606945878b1113423dc40d98871218a1e3c0c141a5835e06944d681ad134d06be21091cd21aa03fc07c808f127242f20d2c6bf23d6246c0ef83e5034a06cc380901d10e221cc7e08829068a0ef20d2c47b0b4e139c5978b1f01fe0e740ec90c50dd606bc2cd80c102aa18b204fc18710ae15c42d384e7163625244a68b3513d6077c5948eb507ca0e7419081a5168e319c7e189bb013e1ccc06081d91b1634720d2c321073a157c30a8fa110b2216c43087c90f8e1fd478c853d0a6a1234035844b034a46ac0aa83668707185406b41838b36060a19acb2f23a22cb2154cb15164606b459740fb9f5a2c6c59a8b53036603ec11789530b3205747eb869f102a3cb43ca885b0396493c56a8653018226ea07dcfad166a06cc5a98afb0ae2169c0c3850d10ae0cd407d8b4723a2401c92e817b07a22d344dd831b15aa0e6c32c83030c2e3a8a07dc94d129215c407d81b7137503ee23d8b53129a25240c3830305522d3407a90c50b3603040aa81670396009407d879308ea07644238591226248d219acb35129a252458d8afb030e3d6c2158b2914fa43541f38321066a03ec4ac8eb680bb3dcc2c281bb0e120e0c7b285710b4e061c7d68b5312a6143442b805d133d0d162af8fa10c2a0d143704391874a0e424f5c18710ae1e6248dc921123606b448749e3835a2c9a4eac4351d110c9619280da92a73ad458d8b2916a224fe1ce83908dab1afc8578fbd10d91a360d781ca803b00746e1462d8f22072a083c1070f490e6e1cd862c8b93113450744cf88423b1c267406389da185403144f1a07649c40d244cf9b4e2a747d744bda5061eca154c4f10c2a0aa21c8c59902ba0e4205ac5031e7d018e32a868d108620047be84ce80bb136405a84bd0a1a17042e685c90daa1554031805d201924462cd81b3091d23de26e90e285e3176c178486f868621ba1dcc7470771146e2cc851a917f036c53348bd8092406a44fc2e1026e3f2243cca872119132685f84c890ef036443b486f848e21ba424c0a72449208e2c8921c904301ac6e3481d9b5e070c69a481b96d212ba401cf0f24c51ffe0888c388f9b3ff448f4427884e03aa194d02d06511ede1cd862a8dc71954371885c8f33062c21081de8ed71b4c8ea4377830e038c1bb4661888e112455740eb81d619821b3c69706cd0f663a790f6865306ec20d83d906511cce0b3816d20d517ce0c380e303761c242f9914b0b2a2afc25e46fb809e12aa373c4df011d190e48481870ae2190c4c981a68cdf37042268ede8c8715c40c380ed1ca917ce07785848b9f17947cf45a188c613a47fc416b82d63faa2cec4ed10f115ee411876e89df17bc25544d193ea3a6a232cd731f1e392a0c7c18f1fa9026601e8099019110f630c868c81f703d407d802487f313bc5a4422f81b608bc5a7438b896a13ac2cd86570b3e06cc8228701142103a60748068845f0e2c06d846516a21afc3a183f915ee10f40e881e5154613448578adb10ea2d0c40391d1045e2d22268c3e507de3d94598443d8ae2319c2d38b4309fe244c5a443f9871615c406d846516a21d0c4a0893f07f22a8c81485a71662139c0d984d1164a3dc40d68873162e20a421e908d0b362b442479069169247445a144d1928224fc7c143f981b611945a8874307f111967f9838a87f301f492b438b81b628845a7857b0e821d0c5a8838b11562a221c5c0db169e15ec3a18b510e820fe45928a2124ca1c0c5a783a30d8206042b190c71686119430a8a891ea63e942688ca107722d242a0854707ca2bdc326859d08c6038c837866f0c8620142ca87cd103607541c58b99057a2f322bdc0db07f228849328b4f164a1b040c085630af62d440f18aa318ce3d4c5a1857f169115ee5a786c10ac61d1c8638b4308ca185444f84f31822303c42c8f07117a13fc2318b488a731e7441343f981b62d3c51083f90e862d447ae8a8887f314e406d83f9144114e606d8b4f1442158c59881e903c607445518f53210a319c5a48af7168618542768f5d16a222fc7598d9e891f1c042cf8910887b3d4c6338b4911ee2d0a1fcc1e315690aa6231876a81b73eb406d41a18c2e21220c1c15524f505fe06283df05020bfc15487b70f721f643ff857b0df5036e06d817f1f2629e47cc87531ed229848058a7714da23dc5398f530902254c0e8417f81b628e456c875301b6275451c817f218e433c3aa8fab14da29cc53b85570c2a060c53091f91f2a29e434b88bf0e8606820c1c82111ee293c8f98a7881b7060c7cc843d0ea6060c4f183b1151e2b648678755091e28ac51789ff01b60fe4478443d830649943a991f9218e433c3aa8fef09ce123c21e853913d6078c3a18ab08a73078c56f8aa924c22ab221ed0cd0caa195c582440b8e9a101c21e418383063da47c9840b0a722ba459f45398816060c7c98f690ea6402c2f98ae324ca3e4c7b48f530dce12d42ce8fab0a8e432c1e881b31fde139c3a9859b018a1684380865520de200c403881d10ea14e45c6873302622bba2d0c4b5161a1964427906e8307060c3a985a10b9e278a2d0c1830b424992373cae516b917ce5ad874316b116863a990cf160d060e54c8a9b081616844f181831ed22b8a2d0d2651536) (ReplayFast.packedGroup 6 0x49cc717485d90ba08f44b88df490bb312c11d8c80909f213c76c848b1915213e2418485191d211e4238e051896097c6fa4847908e094c12a8c8e908f3af412b8c80907f043c08f8c3486a720fc1a948418a9e443241fc83f047e092c625483f9c0a323c11e8e38902b191c39d480f802624240644803847a31c23fac6011ebd1f763a18a528f9b43dc35d41e1a05a07823e4c015051d18c630085eb0c611f1e244852e8f3701048c74799805201e20ebc0b305d2075a3cace3f1c6a145c6c9405f80be040a3c9cbff17ee145c5d1479182522b9a158ca5505620abc6c147338e66312c12e8e048e6709441278c8e8e2b4a04127823918b11bae2fd85ff1c711ba60fc87110c8d1b860cf8d7888274824384869a820b04fc17084db113e29f418d841302091a7e09591448d1b0b546e8466f80a6046406f465b84e6181c16791628c8709ac3ee462d906e3ecc7fe461b807a04ec8b845f38be222b22f0c0a3012a015c41f45b38bde41622c1c37f2025158626d907287d70fac76a453b8f3629aa29aca5f14d60fac52c44f1a2523bb2267c48f0caa195c52644c380fa275a038c96f143a01c44f4448f94a6196453a4451889a29c2204c29d1a790d9e204843886af079c4eb4335946e21044be42a9914615e20e5d0850322240a0d2cb4518862d2a0cad12b169505d603e89de82bb3dcc5934157896a1954275859f0a75017602e819502ae16cc0ae815700ba36dc0ac90f7066a2c5a0aec1cb02af01740ab815d032a06940ba83671f220d3a0d2c753034a1c5c38d8f8d162e05645d182a9233a36ac639844b007a14049238dad09d62c52154c159018a331a0d2c753034a2c5c0ac8db0834b15947c6871515060d3a0aec15700ba1d4c154415780ba05740ca815702ea130c1b381a51f2211420d2c19502ea0d3c09e8f3e82af1d3c0ab81a5045e36c438d848f21be0d5a247c0c51e2d05760ae805c88a30f2467288d7068b1c2432342cd9a4a37d414e8e5a82bb1d4c0ca874f02ba08bc0ba8157068a1c6c6da869f05990d160ca817502ae36c20aec75302ae06543e680cd034a0d9c0ae834519c90d9e2b2850d0e3649b42f0814d013d0d163a980cd0e9e0d9c1a28ebe86cf1d4c18c87cd22320b4c8e641a5834a3e320e5c05d032a055c2d98db6836f078c552415d83c60d9a071c6d311c1017602e80e303963eb43a9815d2362036c0628d3d019a431c3378a0882bb1d4c7d681b11ed246c406d817502ba06dc86390cf1fde139c4c88a2d115e28a21a7c0c51a6d072e7b487531f5a072c50589dd0d7e3e647d58fef201628142a3893b13e6432c240850283971d4c7d691b101b605d42cd815d036e3eac7f7900b09fe151c0e590cb13ca278435f895c83970f446df86570caa27f20dbd0d3019a3342071c05d01c63da40d881b70b3608bc1a785710396042c633807d0a6a2d142d3815d09e623ac27f84b51695072e24780c5036205740e58791101e3f5c228434f9446264450341b7836e4904633807d168a2d2c2cd80c509e612d4427885c836f031406685650b52079469b871b24da417c3e88d3923a219544da41af8c7e41e20c1ce0706823ac207dc14f21f5038e7b4805d01f615c407185a7045e139c0c18a91154a05742ad869f018a160c4c8418380ba03ec0718571045e169c0c189090a0213fc32184f1077a0f4476e844b02ba36cc4c981b6830708bc7f080cd018a06bc58c89b91e2e0c246868d37063216ec38d921b2052485c0c18cdb069e347a0d7c0cd018a166426791d10ac240a40d78b15162215f60d983e68ac30ef41e88d38899f03340628fe109e234c42258f170d3e06bc69d83190f16186a225c44d162506be81484cf035d060e06680c51a75038e2b8850d1e7e139c3e6844b1212490492e8325030e060c0718857077a0f44067902702ce17cc48185259c1234e414e8e6c889715c487b80cd0896261c05f8d370e3649b482f87d11a72474432a8aa0889703342b887cd03060c646728cd524da3d9a0c1d02903050c965528aa121162a7a07dc9df1446281c07d8a2102ea056c34f8db71b6a069638d8db081f7288c79f84e701f63d4c6338a1f143a195493040fb8aca16a42928a0712de033405f8cdb1a6e1c6c9368f6721d234ec1a78cd6813f0f8c325405d80ba112c7d68a0d08961d4c192405d80ba28347d68b1a80bb01743aa809f00ba03ec06d8fad1466286c0d9899081f746c402e409f80ba3eb47cc89e680bb28947b48aa700ba2d4c07d809f034901767b4805c8a7b1ba41c64535963201f44d044ed8a1a200a225cf690895123e58c807d03ca2682246d0f7045d112e5a9807d22d10cd60ca8334864b46c4192406d80da263403989b280db01bc0368acc8843166c1f3c4eb091d0ef632b865515e90e6e6bb8b2e86cf07a44c34345832a0e9c789433581b605d40ac8db6864313b42b086c50caa118c2be42cd83d226e2154c1e91341077e18082cc835f1afc2cc815d1fae1a7c49f880b01ae2c7c7be86150cb6077a0d2c949129a3e0c4a941839f5a060c4a28b3312862d4c58c89eb13c5060e0c388571f5a027c0c181a5066a06bc0ef81ad162a474458941df9646474459041a5830e215c0d284cb011e10847638798834b132c04786550d7e061c42b85710b4e139c48d81df07ca1cc4438878f12222cb40d28c671359)) (q (ReplayFast.packedGroup 6 0x64011807d046a225a00cc01f0031008e3a090f70025007e40c801280333da44a2401381963da404784450026008c00f85c50b7a006406384fb0c56025c46d886b11a644842268f010ea6234204bc0c902fe242444b8753012d03260f285bd0b8a3da404780c709f618ac0bf880f1212032422288ef118623b444288e90182113430a8d46818f05fc48480c90202032c22384dd05da0b8406388e7019605fc48484dd0192040422382ed05c2031c7b48945089221f2063c013003e1d4c0638292889305fc4848f69088a17142de8fad0aea225c31589350c2a13e481b8efa819303240bf80cb1ed2023c00985cb0046007c2e285bd00321d4c7d690cf1f563e6422485ab090205cc0638547231a139c444866b0b820a4c32583170b2604240ed826107ca382c53a88dd11b611f44694449811e004c22480230ba613ec3548f228193023c7a988971ed21114009801f0b8a16f48e8862b11a2251449a8615019240dc0608d468527161c268417f85261d1c0658941011e32a47b48945088a17142de862b244e24d2065c5bd0b8a3da40478741195218ac04b88d1128a24d43a1861509e62534065822f202e362434b9005112d032e7b484450026008c0b988b9045e05642268db8812f023c65480130b96008c00f85bd0032433c7d682930c96032c04b81730e42164c8d3860d0c8e082c1e48661061a3e044448a79188222cc27388a902fe22d2354c0ff14f1198618681008b0f27d42c38d1a8c1b172c00f911919ca1984147438987123aa22e0c2ff111115560e788488a4f2bac8b28a9686533b7c0e38d4c850f0a1c19443978dba396a1c4cef3052e3a12084cef31c460a6c74240b5816a1b4453040b58ad61b441c480b50e061d1c39086a90212425c64f40e396262c6c58a908b163102d605a850d0ad6062c80340b58ad614340c5876b016a15ac8318fad01c63f3a115c3e107b6297a071c3970da6170c0c58fa3062a08ac1ca80e3082a485a1cbc6d30b86170442b818b0ad63e8c28687130c1a0e5c1ca90070aaa11dc29383c311b1149e2e385c50ad6143466a883d0b66475c293871902ce3e721dfc821077e30dc6274a95986233a412b8d5890af062c42b4227844e484a529cd69054e32e221bccd319f209546814221886e088250bc29f1c9927c667291871079198616a82d30cc1275e1538d588a7b3dc421ec87110e63cb43f3853c86030c0421e49338362488a462ce890dbe3a523ffcfef0d93402c2814621918a275a30fc6970d72294a090c8371a65045e63d87ff022e048465e45918c4224ca0c4c081031107860f0855108ea3c7a0f0c80909ca16440f045738d9215cc30f46d58742084c43383f50daa3f6443941df87ea195c0ef482d905a27bc4f891c11e01168650a8a170c321682549c3dd00b92a3e26f84e108e63d7a544c98313031d0c4c04a45948a1d0c52349f193de1d0c4f848c58e862762237c46f08e6140a28ec74310cd10062ae851c82030404462422188023e147c3858d0826164a07ec0fd044127564ea8ec4950f0c2c1818aba94f317142e5866b09b9088623a822083bf077c4334a779ee6269a4c7c1fb1fd111e64c7847894eb07140e38cd094e7434c69e4a6d838a0e32232c26508c9203e00f880e8bc304442f045598ab23f9a517c701201113a62748a2e94cf04c482841cb9ee6072a031c74300c5256e06d8aa28f37098c3cd47139f46256a371c4eb0dc51bfe12586fe81ff03fc047906a85131c4c144432b83660f7c19546d587ea1b520efcfd303bd29860c591a88de7061c3794a599b3a3a7c28b8ea694ab0bfc1838aba902b02b440a4a538d9e036a49fc6c1127d29360f28892947716dc77c4a2f889a165c5174a39936628ce0f48a1c8fff1ffc6184a3183c62a7a517c46310a128b65a38743168928ae02d809a93830b7418c4325864a2a9a4dec1551edd0e9e55283a715210d5e4c08357147505d60ba8a22824b04944de89c0824b04a408d81251831289e1f883ef15151b6e2dc90e0877b0ef436d4a2594fe455c5634a1f827a0c6250dca11229e2ca2508d167142127fe4ff89ba92bf43544af4a198e022b72508d1551525283632a89d29417018c5264a09954a078c5344a0583ca2a924ffc1e9144927f611788be93e7079453f49eb83d2288a4f3d19315f12796537807313ad278e2f8846a93270b3c1188f66909f213c4c949e19c12359c1608dd493bb05a47ac49bf9ade0a746b3499193223092178c02f05e1264e7708c8d09123b5a4c8cc65053a312a373ce69053a3812223c44708921b9a209c6410825005600a90b292bb02b47df42a3975e2f741518b7e8f0700043c18b7e92b317b46d048039c0a34d414e8e688f9337fc731829d1a5d1c5640187151c5511962f5806580ca4602158c2b108c91cce3998de518e2095c74a4067a21634d2032c60722be019c03242318b6e16e43e482309293252475f495384be3afa4a7c2551d7d25260ce8db08f232bb43c881151ae524ee8a387b1120f1ddc483493982563b8a48dc13d05c2136c3d648038e2a200c6f2479980aa1e6241fc83f196a04546124911848e3afa481cced1a4a091c61246098c920f447af91370c11019603289be91d70b4421c48e18c0e1be240ac68d23f6297440a48af929e2fb240ad1fb1029227e3398eee90c308ec75f485d90ba) (ReplayFast.packedGroup 6 0x1b3675f8e5f053637e2227ca37154a256c2278a908987130c4e1445998ee314c1508c90866b116419a46c784e604cc18d42858c72029c14246b789b60f5a354cbe10b290a1e30082868d4f1ac41bc422b84562c441ef8a568d13074422689b28cef093463a4527935a26ec1f7899685e70bcc29346618fb6198412b8de28cc309743ed464780822acc107416782ce009229bced11d3a0a5c73a40e98a6e03a401245c78c220e92295ce8f1a5e0a6473144979bde0be2022c03d008a2524648442b8a56125a0b5c1650856171a0b2c18702d6069c0c4816501fe18d67cb8024852b000431a8297052a2eba31acbdd05362eb2312c1391f7d188e30388688c1b18342eac5d5054a0a5c60f460d8c1a0a9414f8d948c1b292414b8cf9033a3302301cd15053e39422eacc21053e31822e6cebf0dba3ba22aacea1052e39fa24bc0db081f173452c82a51a92357428b8ccc880720c480b8328862f07d43a98fab0eaa3fbc9178439087e15042a185450a8e125c18b840f08060b7c16b86110baa1c9439087070aa9175691781f50be2082c23e800d001e1c7c0e083e30aa90c5e3a983170652433c1dc92492429174e0cf81ea8ba3091c8a845cd9b623b6c28b8ef08b9745e410042878c8a0e92009c013050d03de00980f683c3004c0f043a980260ea22e3c0130de51716009895e8b83004c37444278026109a1bbc01306ed16fe0098f828b7b004c35345ad80261b1a2d0c0130c49161e009906c81d7004c0754575802621e22aac0130d6d14de009902c8a1f004c43b44e98026420a264c01309910896009822489bb004c7ee44db8026214a268c0130e791306009862288fb004c3f9446b80261b32228c0130e2111260098f34874b004c2ea4025802600921c2c1ff1ce234241538de0865311444bf831108d60f441c283132362036c7d68fab1ed23fbc3a98dc10a8204f409f8329074a031469c43a59ed218cc1d2848f07be071c0f18d4b089a18d47cc872d16710e960e38d54865318cc19483a5089219cc0e38c2a8893071c61843a5992e19cc64743298c66370419483a51dd2104c23e43a59b820ca41d280da865319cc19484890892195c32c8b56874b18cc1d281c7033e349a1d2c6331b8220b41ef81c5038e49fc2d08f95234e1e2c1d2447d903a11f469a4493833e3afa247d1c1145218644f7447d93c61b9a224cabd0c2e2c021c2c46b08fa1144224897f06260c4417d8fad07a23da47f787530c660e1409f848f0926195c3a189e51959124e32b8f0a891f29443ee8a4b1416294223ec44912fe0c4c1888a3d0cae114452091b101b613a4521846b89fe3fba224c44908a31d4c8634449a362036c7d689d90aba25fc1898a4706220bec53880730c3211442cb84f309261fc43f387fb108a1304344868f09661934247874109fe42742d644479dde19dc77444458d063b8a21bcdf91b96091c6294435886a321c11d8c5e886b094c11e8e3288132acc23544059c2e0a6c73f43a5846e34d46718d27053608ec21b899319dd0e7e14f82a71bb62ec4209417f82fe3b8a1cccee91c2e0a847504385846e203430c8a6e86970e641d28b26868f0cf400c42f5a23238c467242f3944e49ac55342bb97be3fec5d041d3a1b622ec0e98f1a846b09848c141f7886a07da109cddf054e341a0fbc1f703ff07fc14d840883ff383414f8ce88337388c0cd8ef283ef10d417d8d091bc20a9c565419b854e357a0bfce15054e35420bcc199198905c60cd819f1835040624486fe817f17f42aa408f84d20192010ce511a060a94734401d803a1d1c010401d803a243c0fc81fb119e023c47180210e8201741ee8921037628d2010c01d121e43dc010408f803a233c7b4894303c622dc2118a4c804307d4010801103f605e40478346812f07e40fa8cd4811f17442df8f690d750076047801d03ea07ec04b8435069617442df8f690f99025e0fc81f5242220f2047c1f903f60f3c00e8097011e0f84465408f83f207ec1e78fcd125617342e3808f0cd623f405f86571cd9023e0fc8fcd03ee023c8e182f305ea136c7f7408f811e07e40fd83cf03ea07dc18688f503fe37fc6e283851d8e246205fc1f903f60f3c49585cd03ee171c33588fd0cae3b4c15d8e3c811f07e40fd83cf03ea07dc7578e571c5a37c415d808f03fe23f418688f4812f07e40fd92111cb1023e0fa81fb1d0d00760fc81f7003a023c8758fcd012e0c448e180f105e5025e48b85cd03f2171c47c866b05020fbc4c2408f83f2023c48b91f3080e23e448682ff0502025c72583df1191025e0478917081a242c8f988f9003a025c45881f903ee0c4c4798213073e33aa047c0bf0ea61c9c00e85cd03f207d40fb85c713460bec188831311f219ac479808f0cae389411d8e46817f1d0c7b48914803b222c0bf817111f2143c486888b03f207d40fd83871192007408083df017e441466b4171846a05c4486840521d508d6445817f91be079c7d688b082e30a04080c88b03f2232400e83df017e33ea071c5b721d9032e00981f9215903263848fba818f0a9c6ed40979f5a3da42b88ff31fc2169c633874109ce13fc071408f9bfa275414d8e60804744747f289890415007e009872512b215bc3014013803e004a00cc3e100b9004e0098023088a006446888e70a6e248c8de81711fe605bc3e7805c8033))))) (q (q (q (ReplayFast.packedGroup 6 0xc1409d813123ca076406d880c860b15242a084a922fe129a17ec50d03a21fb4023847b0a9a1ba482882fd060a17c400b918920be2e5457b852f24a60bdc3cd8b66885708bc3f6840f852e0002117c22f0ca244943ff422f8a82152411784ad0bd6103c5c78bff05763052207c35d0a82152411784ad067a11ec215865104de17ac15d91e91746103c5fb442b84de2dc45c1865123d2103e36b87de85773d9c14f8000845f0d7432885f3045e10ac15d840f000e2e3a215c50d117d08be1ae86510be621dc207858b0e3e1d3c286822e881f0aec003840e83932e2c5fd81c9174d103e5b8851717050d76286854b0a821d8440785c9103a01043b690b90c8e0d74207842b045e295a43bcba9171e07245ff485783b2203240ec5410a9212b42f585c9101e1d84288850d1f3618f431480010d76449420789fc882f16342c585110a260f541eb8417066d0d765f98ba706ba3052407c5490a8243fc35984ac901b140419a4761a1be011c2a48541101a12b43b085eb0c52143428886bb0ca120362a48541132a1abe35784a68fff18f4000472f8a9615341ca8b8f16fa2de45bd8b75170e0df436e8309135518f631e8b7f052e2de231ec29f05322f72310c0db14411726025907c8823203c14f8410891f0a6c5b94357891e375c1538356844b0894151402180420a7c14c8e948a4b1b7c1538d64891f1f2414f83568903120414e829f1b1912066cc82a71b0d11e65018299054a399221cc72f142d100e501829719fd0fce68188571a690f1e295872f1a1d0d5e3e48cfd05363372112cb7905422dca109c2d51ebd042674982a71bcd005e00b875307e610fa00bc7d30e5210e47b4875320163f8491e843f078e0ca400b8109018e0d5c8ac880d0ce6079c82f835b0bda0c34201848f03d211e20f3c2130a49005e3a987d3087e0f1c19487ff0e523da4805923d0b52150c2a090f724aa036c7f084390b7648442f883170be60e9482f847d04c20c341f1910d0e3e005c83a80b10d760dac3c582250b9218842408d5919e634246b082bf03cd18866d18a728b9317246d1862121a620743398d388b9312042e486731a4e49fc0b886208b9334ac6788d4b1a4605c41be85c889030a7c4a890d282a305440a683748427084c14f863c887310e47a487d30c9617c406387531f263da419487ff02124564240880d06b619cc69c82130c7b0a6c67344398ea610e431d863d073e3e4c2d4832912ae1ffc2a181d509c921ae50689d88fa703343e991fd1fdd1bf66c6819918951b4e36986fd0c211cbe152829719f9097e12f872e908f031c423886b04aa0a6c208486b90d60a7c407825f183921ae208825f188921a66c18d6b053635c20f3c1e70c2a26741ab81e9140120ce2548273094d20b60448278901f203c692435b86b6417a0eece0f1a860a9c76841d38c9207744518f3703a5206624584851a8d079e4cc89fb03ce2a32154c2d321b60aa240acbf304922ef2401cebf049238ea368c54d0a92144c368474d9dc61b6673e829b1c291b367748953192110ee6a8829f1cf9102e4df86de880b39fc14f8d5283ff397475e829f0536349c8c48df682131d4c0ff840b0212206440a83c70d9907fe08481ff105a3afa0ffc40b0dae1ca41e3832903fe402c91e43c7880a3f32063c803018e0a7c1e341ff887604240ff84119ba633e41538e5a83ff042421d81ff08163eb43a686730db2417c1ad830d08211d36401829f1a4d1b66760829f1a5507fe0ff8e608877102c1f9d1390c82487c1f98f950652440c2bc8fab0ffe150c40444118e861b5c30b883288171b643a680cd0652102c21d841113e20ee48679248904317b482f474d8e9a206619480cc8213042440c80cd0fa71f4c194481982121b6604b8ce519aa1ca42dd86410ea60e944ed85e50bda1b62188cd5b1dde0a9c70f41098ea604220fbcbfb17160a9c5d941098dae07dc863832906220c4c21c91f90c660424202c40507710426410918702111b7e6588caf053632d21e3c29b19c50e7e31f839e83ef0f1c06687290dae10e48058fab0ffe101491e854303ee1394886839f95fa17b432541f785ba44e40fb86df10060e7c671829b1031101682f82df0bda405c1ad4109880a1b7c08443c7878e03344759118906720cc52243c78fba2122145c649078e0a2a424c0cd223110162028ee89043212441040678526019c301c869054a0a7c30186df1c91019e14988c500ce0a644fb8e6890d321a4685829719f121a640c86df10af0a5c68a4853819a2dfc45790d29093066c54286df105b34a41538df89043066c54286df1d7d206668186df1a11203e67c829b19b120360ff8d08851719247dd8f4305151fc67b487f10c651fce06d8b168fe3319c2b68fab0639031e0638d02886f294c6c04435886a10da3eec0c90e411f3e8d389ed19c913161c6903509891f3688d8c1c8eab12f410e401f8e9e007a009c1f9002511e611b84788b0709242c146d58e861b522f0c2b50bc1108e7d68422882b3eb403e428783f20a1a205c40b06510dc60238a668667263c00e428986e2007206cc41501b211441e9828906660e9239ec1fb0d2a0e92396c74321151c464c791a48dff495441b907119c91bce23e87208dd30004373cbfb052e2f8a036c10b00d90fe61fc8b428da301a4012407186d2486a036c06d00e1) (q (ReplayFast.packedGroup 6 0x258c0da83f10e02036c18b896510da185c4b5899b24a21a5c4b48373063e0f04140875306ce259a0edc1db12da3e644b741db81b625bc3a98961207e28641ef896b070e0faa0e4c0590049036e7b480bb0e8626e205dc0171f5a1d0405d91af0e4a164c4c091a70e8625cc4d8861f03c6202c4c587d91f5628bc2a3838703b502ee3a08725003a3eb439380bb12f2469c390897b0e0e0f6c54486ad0ade16f42d686f70ae61644303809d062e21744bb40bb9f5a1d043a18f69134a25cc05d89ab234e1f2c4d840bb8e82164c7d6874312e6078c7c0898a8123225443f80bb111e1d4c20680db0176223c7b488a10ea6072444c840d114a024444887430c2a2864776888708ce18ca048c0bb111e3eb443d8f73012107261f083df111a088444840db914a21fc22084431952226c2cd865509d6214205dc87f017622942cf86c51f5a21ec06d85630aba22841ec81d081b70604220850708861d7c796851b2362074205dc0bb1f5a21ea05dcf931106078c43f409183c6220a028c081004900e6286803901b6014401c83230e9e14344fe406984c20b6c18d40518a82014414385a680a3152c2a6805113c6098490d8369072a012c2f981f50b16150405d81c90002024438589c124fa085c39f822880a317cc2f88069115e014411782bb16f908be2868039050e0c9c5f784f703a101462f981f50b12144c2a4822f008e0a1c193831900a20ac407b84de856300e4286832703a2001c1fc4051974a0674028422f8be622bc2f985f1057605c2034c5f323ca00e42868620807300e4034822f050f17c400385890a9204f41b8905f069908be2a085a680d308bc01c85f10a1a001c78885410b523d9c000871b0f260a7c5c1806916e108be01c804b0be61434289833902e508a62c685130a9a0c642c38a1a842f15242a5854d0a822fd414f8b80812316342c480908393098413785490a96028488186108177152c2a6921b06d2278c130839504de1e2c2c6858b0a9246541eb9139014218441af871e812302ec36840398072162c048836b0e45024628686510b161c842fa85110e9e1aea034c517171d00e65f58bf30a1a001c7888c0900d2152c2a68bfb007200043df8395177a0df404881c9106902463df8bbd04522fcc1be81f30a1a001c7888c0908821e2c60a85df0d2602441d891270f8a1d8c3d78759042e18dc62d8b9a845314442ff85fd1826302c2f58286842f2ef402b80070a96150410e821b058e08dc40a8c13081218c460540918d260df4881927518262e6c2ff82c700ae08743aa87ab0c6e3d8c146912705a20ecc6034069842e011c0fa858d0b16144c2a4854d07ae02443df80ad0b7200944568f4700d1085e10b878b0ca1085e1148001234614340038f11045e47946048bf3174e2fac6058b6f0912067410b83b7142908be914837521fd08a602381f50f7e02b462e92750b7222b43684217a34614340038f110a9615345f6879317ee2fa45fc85f5245208d48f28b67115e0e545dd848906fa283a048c58d0b160f5c1e982d1214500e62248bfa800f0cfc1ae800706d20dbc2a48541012208a425685f306ba001c1b78369012208a401c8bfb042e11243df8000845317ac388421786ba001c5f9836917d62ef41be854b0a9a0e541b785490a8212b437a8217181609b440a8ac4812300e4003809113c608bc5c540918a9615041ae800706de08a437a8549095a00e431e800106d2081404882630e5e08bc17e80a0845f2fec1528be28453001c025850d0a2615342f5820b1be605ca01cc007009607d42a48541007210ac37486e5015a0c14098813b0da212b413291848073001c2a4854113c600e413785f3095900e600389e306ba0da41b781f50a2200e45fb8bff17ba2fa422085df0d2608bc8bf8229098209945b38bfd0c6e2eec25e83ec845f15242a0822e807315242a08039045f1abc2564039800e278c1ae836903ea16342c585490a9615342a0917f190608a413284a9224a0dc400083d705ee0a5c5ec8be51772416c5c983b7058e2b82003c35d0b1a162c2a4854d0a8208bc1b58007007212b479882b3081e1fb48d1800107ae1ba45ed8bd9002e0ac2207c007081e18f4000912517c5103e2c6854d00723cc42a08549095212b4137840f063a1c2c42b4449853e2e2a207c7530ea10ace2a680391e6215042a484a90a02214a158c94b076e284a01cc35d045e0dac00380390be62f645ee85f503ea16342a4854b0a9a45f48bf826317720e5482d905f17ca18440508449000218f41db82bf12aa0bdc5704039800e08bc2fa88ad17c5001e1ae822f06d60bec15880070002103c37381f512aa07c48c4829722fe098c5d18bf717f22fa45ca8bbb007211040a580a705660252207c00700020bec31e400785620d74003822f0bea15242a587ed171602848bf917d04c60bf682f861085630d7400382b10fda44945c542b186ba08bc2a68f310a82152425484ad000e0bec2fa81f5081e2dfc45786e92306005c114837104ca0ac417b89f8845f172417e822f0fda00045f3829717fd1726117842b8a9215048d184ad0272033217ec22f0fda11ec17e8ba117be249c01c87ef0ef21ba4066918902160c1411b809102622d948ae8b9285fb08bc3f6800105fa0a5c5fb42fd845e11ec2c6850d0a9a10ac5d18793124e00e43f7877905fa) (ReplayFast.packedGroup 6 0x3ba223bc4c108ee0b4c263c753062913062608e0708ee04cc648812f1a6e00a409b8ee3046e44dc93a8eef135e2adc71d8ebf00aa17fc34f876f0f3a0b148a48ed106fa0f0c75844c188ee04bc69b81371dc644dc25f8edb1ea209bc4d744bd9ea212b223bc12f1a6e04dc7718477095b12fc76d44a981760c5223bc12f223204dc23b448d8d2220dc109885484b3096475f4479a2fe11ba23bcf3f106d09061208ebe88df272441e434f8092033a05dc7531de6076c194846f0176260c066834e88df076c19480cd06123a5c69b846f023e3244136831688df446469b83091d2e11bc169810f1b0111be3ee911888d73e942a287030e8e1cdc233c71f10420caa084d10902120a841528ce087a7179c2e0873d07a511261e18c990519110e7798e85053e357a1edc66107b5072601e80a9039110fe09c831c887b1b2c4a343a1839e2a2a158c2b1161e2b041d08b18887709bc18a42138a8a41fa0cdcf69002e1d4c0cd8724836f06dc1c2419b8ea643dc0cd801d0d76170c379419b8ea6066c2fa85f10e49066e00b8753215216dc3e9819b150a446467281db042619cc18842a3854e0a8a212c4251e7e14044db443987a20ef40f3442b8a02116a212c0cd06323352208c43b1dc5103e4088b44881b31748818ce488132c0c7a64403852e31b21fccd9b052e36721f9cebf1b623ac471d8c9110de00ac02a91e2878f111c74b402180420fca19dc52b08720f1a00dc33b003615e21f8c6831d2d06260b3856b031106d60cf81b487db010485c42878bb60a1a1f5c5490a22171a1edcc8518de31221e0cb4500fa2a7a1dbc2cf0cc50ece15e810085ff0154244802f00f20bfc29c876e82db01543d491c682cf05b40b34391808e17ac107438783720092043ca6914c6021c45f4383805600bc6644375805201d21b9c2650c450dc6060898c865f496c2d385ab066a15bc3a08174802706ec20d832f00260f521b7c35700b90d9e0568f54850f12242fe82870c390d7e2f6871b01d611ac8df435d8f621e048a943579ed2036a0dbc1e70ce6031a06dc357245a288c1ae8b5301b60d5c9168a2306ba0d7c5a58f53036d0d7e2658357245a288c1ae8741218e069424640db83d2036a1aeca6906af1d043a183570c2a402c5a343578e82402c3a18a6b0e820d5c2d58fe109fe27fa1abc6d7145a1d0c535859b0e822d342468463096a157c279844d1ee90d368fe85aa869739bc14e8d3a8673435c35d864b0a3d0bf61ab87c883a307d40fc883c832349342ca41098212344a0bdc34d01ad05be790873902d718ec23540d781ea035a07bc0f72406009206bc33505fa26ec2b880f5130e25f44498f6924b626e427386bf0b3605ac28a855b01ae269c1fb893f134205bc4c6818924ce05ec4d986890a06185421e8f7b1ee216044d681bd004a0bf44dd88930322193432b89971eea118407b880883231a1c398417b92fa0bf492d84e7137603d44c3859b23a226d425a87fd0ff20c14263416f81ea261c4dd83f71ed226e42ad85150d7e0bf44be835f0c2e0e8442c885b0a161e5c7be87fb0b0224cc39887fd123a034c32689b51e4e1a2206bc16b12fa26ec7b489b90ae2166c35f82fd01ea261c0d8816f134241dc7b5806b02aa3ddc4d991d102f626d44c683e70c2e26b406b832d0d2e0dcc4f1867082df25f41c88087131a05ec4d9416b85fa25f4299833881eb25f4449816f03a20d344dd82fd01ea26b40c8834b06ba0dec7b88873105205ac4c6835f9ed226e42ad886c82d715c40b5435d869615c41a689bb12fa03d44d681911126269c2df89970a4e3fdc92d835f13710d2e1a6835c81eb29dc4be816f03a20d3417e834b0e9e26e449f89a11376224c07a85711eca40a492d83e5132e0d7e27381a10aea263207ac97d02de07441a5874f13720d3417e80f486971c247f0871f036a1a5c1a58f6913710d360b7897d1c8626e43a38fe1069905be2b2816f1f4a26ea0b7c16f01b61c9c19c897c86bb0bf47b480f513710d360e881b50e8e405c34b834b134e3d7419a434b8d9e3cb442d91b70c2a402c4d9416f8d7205ba19fc1bd0312499c287416f92fa036c393816f06730d1c4d0416f87b226e47c680db02de03d20c8c0db0e4e2a4c4d040f592fa06d419a8191137603d419f89ac83231d1c80b8f5d21ee402c34b89a703a226cc36081590b320e0a07ac97d03660cd40da86d70d7e166c1f389b523a226cc30a871d216a07444d3850d0aca06443b580f50f6e498c19c433f9ee6269c1d18181083e3ad44dd81bb12fa158c2cd8305067e26cc27986150afe15a44da82ff24f2265a19fc56d23a2169c4da84e7096a195426387f91efa415c26a433987be031469a432b8e8e4802193c47908050c8e02086fa860b0314182431f868a1c82182c0c312f90bf606d89ba859b06e407981d8857711dc8ef42b388220b32158c34b15a60e7456142a39c3a37341258c54850f122441c877701861e62140c5db0bb23c0a117c09304f108a66d68e371afa3b9c70184251dc905e633f8ef282e305c40bc8c22844b11bc3084221844a0a8c15282a71759085e322863b107906d64b781b512ea076e3a48703002e1c820dac96f0ea606d44b6896f002e469a0dac96112de076c4b180db1ed216a44b985570d7e47dc195887110e6259c7e08829036a0c3421f41b583b6))) (q (q (ReplayFast.packedGroup 6 0x3ce20c4c10b01de36040028d370146023403f813f1dc6038471d81551dde09b415682bd058639ac76891010c12101c18a417781de36040708e3b00ae02340028d370146042c06f877d0eba08642fe815fa2fe3ba20aac057058e2402070c07f027e00ac09a403180fe00c401580e1027e04d646089ae81c301fc0188261011a32440aa80051a6e070c0cc81a3138900c604680051a6e01fc0e180bb00620c3c51f403181de360403f80e11dc604fc64880051a6e070c0468199125e1dbc3ce81551c76015c0f780310146042c04a826f20ce3afc1f98ee9138e229c8098583057a1d5c1bd8ed11cd6052422440e1800a03bc2738143000a34dc03f826d0979023603f808d192204fc11b917f1dd202ec18a89af05b6200a046c9531dd200ac4888e3a805701fc7b488e0800b01fc09c808d23461b3403f8139192204f477180ef1b02014c04680e123463ba409a8005005600bc6d88edb0f160da42fb8ebf1de23ac411a84930dba0eb471d413580fe04f47718139192202348d18ee9091602ec0778d8100a6042c03c876f0f3a04d418a82ad104e26bc16d8e3a826b042c0778d8100fe04e46488053027a3b8c04691a31dd2122c03c876f0f3a098475f8e3b02da17f42c1837d1e7a3b447588e6b07862972070d1a31dd2122c4668ffd220e3bc41408edb046e09842e6802f1d7e1a7c71d87790bfa472a046c0ef1b0201fc09c8c9100a604f47718e07005a3afc129869f0ee21e8432e8ef1011a04d419e818306b2038434a8db10ca6313209ac08d00fe3afc09c8c911c0e00b409e8ee301de360402982530d3e1dc43d0876f0f3a42dc1008ee90b5e09a471d91471e7a3bbc3468e6a81c301fc09c8c911d7e067c05d8a071d7e381c0c1835916da36c2046c08d012b12a403f408d80fe3afc09c8c911c0e00b409e8ee301de360402982530d3e1dbc3bd810b055a023473580a701be037426681cf1dde0b7c768408d80fe3afc09c8c911c0e00b409e8ee301de360402982530d3e1dbc3ce868d059e3bbc8a38e3a80ff04d4070808d04ea025403f8eef1d2e04ec07dc67d1dc502560708e3b026a08dc04a40e181de36040af8c9100a604d411b80e11d2e01fc77782b903a2042c33e867b078e3b8c77982651c0e20f46728ebf005a02b445e87531db6067c2f189f900ea419c3b881890f42080419e80fb0305057e09a807f04d60f1a04ac09519c904d60708e9700fe3bbc33d8ef30ea62952070c07f1dde3a5c0e880ef1b020234703883d19ca19f433d83c71dc63bcc09d87531922093c07081351c760b8c76881cf14fe421484884d0826b02347038ce500fe3bbc74b867d1dc604ec648802d02160fc2070c08d1c0e01fc1e38ce51dde3a5c33e8ee3117a3b6c2f1813b1922093c0778d8100a6042c13a8e07005a087c75f819f00ea1dc43d082011c42060c1ac836d1b61023674b808d1c76090404ac0ef1b02015c74b807f1dde451c3d887770cfa0f1c070918522fe0252070cee3021609c475f8c91012a22f476d802f228902560778140811b01fc1e38f6906e501fe5fd807f1c76023404a846504ca0b9c8c283c8812b3ba4046807f1c763a5c04a83c9069e023403f8e3b012a03bc6c08e6b014e3a5c157810b1922014c07082ef1da2073c06e877f090e174c75f40e19d2e023403f8e3b012a39ac64880ef028a03841e4804701c604d42158eda826b3a5c046807f1c7602547358c9101de051407083d10c1619b4386825d1b02014c05382af021600bc24480790ede1dec06e81cf1da21cd423340e184ba03bc6c08053014e0abc08584cb09fa037c348877d1db61dcc01787c6812b182c1738f3b1ba2057c918408d80fe38ec41e8f4119c901fe04a8e9700fe090c11c8c9122fe381a03fc0950c0207440778d8101c232448bf883d19ca085c20680ad1ba204ec01e900105d613047688753039e29fc046807f13be136c75f83d320663cfc37840e1812a03bc6c08057021601ac0a28141117a3b6c01780e1092601d2070c09501de01ac0a28141117a3b6c3008d811d2e0ad402b810b0ede1dec3f08135107a085c2068dd107620bac76881cf07fa038439384cb0cd104d60778d8100ae3a5c15a876f0f3a08541bd87750faa1dc43f5806b04220e448c2833d1d7e067c1be8135075e3ac46d886d707022aac0bb8ef0848b179c39e4135867a17ac12180ef1b020ad402b878b06d23bc4758837d042a1eac3d787b11ec61f543bb91bb0756001436b911f0a5d02567748095079220f409a813b19223a5c77482450422042c17f8edb04f63d4209ac4451d2d025674b8ee9026a324404a834f8276111204ace9701de360404a87b10f020ad402b810b1a6e028c2f080dd0996073c76882eb07a21cd43408ef2826b01ac74b80ef028202b4122810b05fe0d3c76d40ef88ee03bc09883c9226e03bc09a8c91026234dc01484770792339474b810b17f63bbc1e383c11c760fc624982b687830b9423242b78486015415b860e81df11dc74b80ef1e7e20dc41e8ce5009204b41e0856d18ae117c2db85e920e6111a1e0cf3f0dfd03be6338ee308ee0fc47748e970cfa3bbc76d84c10ea61d04077903909060f02077c0ef01da43bc3a583d0890711dc242848319223ba4096863304e23392260cee31d2e1a147794477826e3b8c26084771de6431c72086330cfe) (ReplayFast.packedGroup 6 0x10e0028318807f381c01f8c91005a00ac00282ad05b20b4c71d911922a202a43d587a121ea01fa01fc02b0176001418c82d311aa4462019c02b1c0e3afc019824d04aa08ec01bce971dd22adc71d40338056023c6488ebf012201647038005006636c41448037007e26a404a91b304023bc42f18edb093e44bc021904d0a42032c0c281a6812b023c648802b0c8638ec7038db11dc61934002879f0f3a0b1476882e9104602540e48d3719ca049c0e1827312ed025600281d702a60f0c104403f811e324432680d1135d00ce75f808f1922001404a8ee901b21e7c05f808f192200fc015809100b2190c0658e3b0292053c758837d01c23a5c07287ab00663d8c2d840e181760b4c36340d9812a3ba40478c9100563afc7718e070f3a03443218e3b058a3b44174867d1d2e02ec36340d1800a02fe41e80bb22e9025633a8ee28067381c1008033226634da048c0591c0e0cf40c18359003a36c401f814f0196072488c408f81f63a5c771802b0c9a00144d4808f01660b4c3248d8f012234dc0918ebf00d600143eb81b481233b8c07d8e971352023c01582d3000a2adc71d80551c0e08f401690f51db6178c2428ebf033e01ec3b787710f3a1e8416282011da20cf48088182811f381c0158ab71c7608f40168e6b0926023615f91510f621ddc02a807b09f201d203fcedb1d7e178c10083591e1a36c2015c02b000a0332032c4cd0cdd00ae6c08e071a6e339488c802b00ca01fc64880bb021a001404689371c760b1c4cb408d80a6043405182ad05a20b3c768808f1c7501fe6728065017644ea032ce071dd2253c0328edb1dd2381c2ee8d3700664464672800500fe32440868053091240bc2e5876f067a1e740cd91471c760b3c18c407fa232339403f8267059e12a2040c005063501fe0328edb0882381c77485dd1a6e00cc051911919ca07b432680051c76015c8a383630f560cf43ad814903360c7475f8e2106b2060c6d890f11eae00fc1e583cd07861b4c18c80d90a1e020435a886480cb381c77485dd1a6e00cc0518ce5000a3afc12a8065192204340298091011a36c404a807908f601fc22e8ef0812b381c75f82551a6e00cc0f6876f0ee21d5c3d08149216e0cf43b38e20811b09540198359033a041c85b407f9dd23afc12a865d120e1e92032cebf1c0e0014021849d23ea38ec1b183591c4211746d8402b8c9a26bc0158c911b0234dc77181130146196c0b68e3a805736047718d370226028c33a8ee9005634dc2568ee280573b8c2f480e11b022fec0aa8e3b04d20b3c0324005800a01fc64880bf01290016077800500fe32440bb808d1dd234dc0158e07006644646c0810b02f238ec75f819f125e1dc43ba87a1090e42dc0c180d11da2073c0f5417980fe0234015821104f104d602982c3039e4884413407f82ee0014015911901de360469b80a300fe042c09f8ee3026a0c3c13383131c76055477791030c12107c0bc8ed10e6a1f720bcc2c3074104d603f8005021603bc6c08d37014605dc09f8ee3026a38ec0aa8eef011a3ba40bc807f000a00ac88c82d5098d04d603f813f011a04d20bbc08d1dd200ac4a78e0681c3094c75f408d82ee023403f80e11c7609a4002802b04624462070c189192205dc04685e71de200ac70380e10f42197475f40e181de36040028d370056381c0c48c91047a1dc4070418980fe05dc09f8ee3011a17a476d8005097e34da0bbc0051a6e00ac703911901de3604051807f02160b541678eef1c7602fc648813f1dc605b64308154817f03bc6c080050056446403f82cf1c76015c1688ed105aa3bbc1568e071a6e028c085808f847a0d748a8408d800a00ac88c807f17f6023c71d808d046e09cc6488ebf017e3bbc3fa860105ea3ce47b08e430c5502fe0778d81000a24ec69b408d97f601fc0478e3b0056381c430807f017e324409f8ee317f6023c71d8005005644640778d811a6e028c0858155011a3bba05fc0ef1b022fec03f808f1c7600ac70380051a6e08f405f8eef228e1ec43bb80e1892624ba05fc02b000a4464046c7f51c861fa2018c057058e231a015c0311b62012c03f802b02da38ec130820a8057023401580e1000a34dc2fb8edb097e13fc771408d82ee001469b80bf192200a40778d8100a600c46d8804b011a028c03f810b055a0c3c06f820b1ea21df42f58edb0ee63ba4244807882ef02fc64880311b62012c04680051a6e01fc0778d8109960384777802b061e082c103878b1ea2175c2f583691de23afc76d8ee91d62067c22085fb03e61a4c497864f0af500ae77780bf1922001469b80ef1b02042c0158e3b02da0b1c2fb85eb1db60404774402b9dde023403f80ef1b0209843df802b1cd63ba4160889f1de61d4c55d40e1806236c402581f500fe038407183d102da38ec130860b041a0da40c987350de505b60028d37017e324401480ef1b02014c0188db10096023403f810b04161e2c107826f1de20cf41b48ebf0b9a3ba475882870bfa17641be86931db6086c0b687ab08f620ac3518f1081c302fc64880311b62012c0028d3700fe03bc6c0810b061e0b5416d8f51041639ac71d8edb0bd60ecc77440bf811a03bc6c080051a6e028c03f810b027e3b8c0708e3b02aa3bbc0c481770996085c735821f05be45fc76880bf1dd1087e03f826d0129085e45682d50b6e)) (q (ReplayFast.packedGroup 6 0x5c531811b0e121c7c34b86cf10163df4518801701b222ac7b98b470a3a2c8208dc017022626cc5318b2d036616ac7b4859b09fe2d1405a83e708d62d1a00fc6b1003d044e00b811b0226298a08dc01714c6049c5a1813502362a7c3a08155162601741ee874f165a2d1449f814882ab055400b8a6324b628ca0aac017026a2d1c08d8a9f01b2298c49885a30e9e2d140af8b2d21362c8436a815482bf005c09a8b4709ce046c54f80d914c624c41f781a102ab2b342ba8a3282a72cb40a4cf731641049e00b8a631466005c093813502362a7c5318fe11f463dcc3a08b1302aa0172093c0170a1a04d45a3811b153e03641568a631642049c7f08fa31eb61d0479f8b1301a6139c0d6865710ce2cb443a870903763d94403899f09b212cc26980b4826b005c531874702273f8451940d9802e298c08989b301b2079454f40d9802e04d45a38f69168a0524579893101b2054c2b8902902ca3e8c2df8b2d081e2b245a18b210e02156c82040d9802e04d40a48af314c624c4589805d01b205561ee8b2c826b1d1c09a40d981b20d1a0a9c01714c628e4089c01714c62bcc0898a9f20022cb40d98ca1168e3d4c05a8f6908422d12089c0171ed22d140a484150225052600b874106ae04d600b8af31262405c90085ed084e2a7c7f98112824f005c50e81e914c5046e00b83488227005c50e81e314c5036620e87470656405c2f680d8816b005c5a04019802e044c05a898d03d2005c4f4801924b601b600b8113016a263427d8acf023627cc00b811300da166c7f081870e9e2b4c8ee857d158d046e00b806d02262b3c32a80b506e226343938abb06362a1c1e880d51a321eb46ba4019802e27a400c8f6915a5006600b811300da1c9c1ab811b1f460064560411b802e044c05a898d01821b5c3198ac900da2b3439383570ae22b4428c869708d22b0c08d86710a7a2b1a08dc44d24aa13140e28ed8816b005c03680b513d215c47b48c670b4e2b4c56684ff12262b3a05ac0170226326c00b806d0e4e3da47a98c6715a6036c5678acd15921afc2b184eb032d01b600b811b15aa390c5698ac90c6601b48188017159a13cc568844d0e8e405c6e086971df616d427f8ace80db005c089811b159a2b541b8898d00da2b4480b869709e901b600b811306e22b54721811b0c662b4c564856500da1d1c3818fb3016a13b41588d2680db005c2b28113131a0dc456a8e43023618cc5698ac900da0274615870309d9046e00b856d1f4a2b52089c017147d04467ff8f44820f00ac71582511b89041600b833481f7062c0c2833681e72dc41538b9c8197071c0e28b710d35005e00b81db0651005e3a9801701963eb439091a70e0e03cc064831f0f9e12c4156830d05a6471421a8aef106103ce00b80cb0fa64462077c5b90861039651d82bb02cd038662c8c810492323a065c31712fe066c102884d04c209bc0ed80cb0ea607d47d58fef201615142a380170de61c942c991a7044a1f043c2822703b210ca06cc70f02dd0346152800281970c344bf40bf87f2000a05dc40318ed02a60568624812b3b8473d829b1c25024636f840b053e1492047c1bb08360f52040c33514d629a4532872d14c501fe0008783053e123a034c07d074e05d2031cb21164e2c8c0318b2880c33cfc92d902080b3063416e90d480a327444e9806313b101160dd841b1ffe49e48ee80f30a9a0642021c38d169d00fe2ee823f16d500de741829f1ab100ce01c84128057444c74a82391c0900160de80508007001405d80030656035a001c02b1d2e00dc001803322663602019c02b02363a5a001c03300563a5c0018eef1a6e0f24088878d1b0100de0948c90805702ec0158037192100ae015811f1a6d00de01b8d810056000c777803f0f1a04141369118807f00ac69b81271dc500de015810f1a6d00ae0018eef0d1a39ac0158e3b03de0bec002831d046e00dc6c0811d022a0af47718c91227600f413683191dd23afc70382df0bfa17747688f3d039e0dfc3d587af0fc60fec1ff83b1050639641dd872703f617144728a11103e1b0c01f87410d163f6c395403f9de610f406d403780063bbc48d8ee3025644cc648403389ee3b8a015c0031dde00144608c91017600ac0348033022a3602019c60b00c2158488c402b80063bbc46089391921000e0018ee31f52001401f80031dc600ac1378576800700cc64880031d2e04a401b800502f500de001897e806700ac001864d22fe0f1a001c02b000a000c648826d007d000e05d802b00661efc71d8055006e001418e826f1d7e3ba40cf8043055a0b4c16885d11b023b443d88115026a1ddc0018074806739ac0198c91006e00ac002804504de098475f86eb1c76067c02a82bf04321ec43bb8059022a047c6c08d3701523d3a02cc37523fa34da019c0370056001413680bb006634dc1b88a3e806f00dc11b8045800a00fe05d831c806f3a5c015803719223afc12d815e806f096474b4033817610fa015ce07005600cc01f8237006e324402c804519ca446405d82d30101011611b861b129e3ba201bc257049e08f401b403f805600fc672883d1d2e381c00290f51db600ec02282e51c7644cc6488129056e06641b38db0808b381c002802b19ca43d476d803b107a3a5c840919f24323dcc41d905112ba38ec0228c9102520ada01fc03f0176) (ReplayFast.packedGroup 6 0x27602d802b043d026e2448e9080b700ac0bb813d0fe207fc2d9919d0ace1c5c541402b83e6462408e809b1eda027402d80190056128c25285a6805700ac0838e388137047438d8019027600f48c48c671e7e3da42d9809b145644544fe863300561e5210dc7bd019e0a5438b8f0e823b04b48c48019044a05ec1858d7304360474749919f0c35086e10d8de4844b15c409d85a6825b46240968177003244cc39987150e9e45ca10dc21b1d2904b68c4812d025e04c463380b50b66213c7c486070e2a006210fd1890e66006210dc2551d11085e62c8e35091238e20ffc4ab109e02d20b1c18d0c6904ce72090c70c6500260bb8f51001204f409c9189095602d40998163090a3bfa0b1c177001204f48c48f04826705dc0048139231232aa004c009185617cc6a940098012340c3df821719dd0026004877d02ee3d440998cb71a6a09fc20285f31856014c053810b02de0ab400c80dd039e350416b821b19dd00260bb8f51026632dc69a827f080a17cc615805313c60e0c66590fd067a029c0f88d4708821e1c004814b1a420dac6ab81ff0a2e067493f8162826704dc0998d4f095630ac40c80b48437091c69342179a4e091c00c420f823e323c14f8c6a83973da438b874101af010c63380b50c2a01f43949255247a031c67b82fb0292072c3208c5b041e400406b854d0d3505264ad814909e611343718efb09fe0592107c641051a37bc41782a9032e3012106c4890169082666a82210825081e30a80b4835f417c0d78f4883f70bb41708cd482d70cac80b85ed0e8e3ed40b5901e80c715b42534017802e018a0f9c017087d020600b808083d7005c1794069802e01a2043c017010d07a600b843a83c7005c21c41df802e10920edc01706ad076600b830482f7005c0bd40db802e036a0ebc0171019072600b8a56837b005c22741b5802e130a0d9c017228106c600b822a835b005c50f41a5802e27020d0c0170a75066e00b8a2282eb005c0ba4197802e286a0cac0171449064e00b83248323005c1de418b802e14d20c4c01722d5061e00b844a830b005c1cd415b802e056a0c1c01707d1060600b927c80fb005c03e4179802e44ea0bbc017063905be00b831482db005c18c4167802e2bd20b2c0171541057e00b89ce82bb005c5034157802e10ba0aac017146d054e00b8a8a8293005c5534135802e10a2093c0170859046e29182770031044e19886b681eb1754244832681b3019c02140d7802e40aa060c017143610b429b40998b1e1c82021c01701ae29a457c80431372030408980f501b22a9428080b508d62d4c4f380db20de0e2c4038b3310ea3dcc04c40d9802e03d427380c10226010c4dc80d715f229a40d881e30a02288c05a84630b3a19644028801214e1f9c4218b270ca6006418086190e82156406c40f5802e030402189b914d2319c79f925b169e069451140c1802e010c4dc84ff0182496c51140d589e602d2060c0171412005c0218f53137102664338b268087005c53481e9144648b400b8a6903d2288c7f980170182044c5348099038a07a451180d715f22d4c06a8b33208a046c8e888711f4602d4796804281ab005c06b8af90cae0304089830314d2079455281e91446061c2b889431ee63c6c8da8b2707ca034c43381df10ea006438487bb0b4e1364165857504fe105a060c01714d207a451181e5154a035c57c80d51502201c7f9887516a64114433815d1665026600b8a6903d2288c0f28aa501ae2be47f98b5300ba195c00b810b01ae15c465285a71fe6250c2ba80c106363a6468683d114fa474404c879081af11ac06b40eba02e0cac3a385ed01d5036687b8b4e81af005c07a80db01ae2ccc5348b530366046c3808127144604d40898f5301b104d600b870103c62a948428c67164e0c8405a4127802e3e8c2cd925b169e13fc2828157022503d600b80f51372281400b80f5137227ac00b80d71666036c07a8b53024e2c9c7b888711e5a1e3c08d8701137206cc7d18b4f026a1da408991d114da02d209ac017169e166406b8b33036626f493d4127802e03d44dc89430b7e27aa08dc01706de0f7458c4113802e2d2a06bc0d7002e044c06d40d9802e2a9453481e303ca0cbc27f89b881af005c06b850916a5035e00b80d71372400406c8b27023629a206bc30901ad036600b80d701b22c645348509068d036682e83070031035e00b80f501ae26e40f280d91549035e00b80f5200204d42848b53024e035c27f9198826b139c093c01701ea036455281e3065d035e00b8aa503ca035c0f18b5301b61a2c42187fd169613fc19740d9802e106c7b2900101b1046e00b8aa507ee078c633832f016a13fc0ca41138e82227482340f5802e29a206cc9eb01e902d600b8113136605247a980b5026a2d1c093811b143a03645318fe11ed21d045a288f10716034c2c28b2c8293005c08d8a1d022626cc54f8f6908462d1209ac01702363fcc50e4127802e03641f783f502a5046e00b8a63024e2d0c2cc811b0e8e036408989b3168e1d043a78b4503c62a7c7a980b509d60e2c25a8b2d1ee62c8428e88710ff62bc2093c017022626cc06c811b14c61d1c5a387410e9e2d1435f81e3153e3d4c05a838b165a1c247b981bb1642267c1fa81810746147449288731f720f5a08dc017023643dc5a1411b802e046c7b48b448237)))) (q (q (ReplayFast.packedGroup 6 0x473a02ec0230016336c676823d00aa000c04d8057196a44e467d801d1a62178c4948f8b1a7217fc15f82190f561e841008d250cba0d641a08d3b198e347c55c836d08321c6c0ed838480af0384011801d1a62002c66d80031252026c0bd805700ba140411b80530bc602d42448d350bca173c6768d25033e01d43b787710f3a1e848a3865d040234e469d83410c76180439e8d1e80bb002c66d80230032094c6924057a04a05ea014c7a922a1002e005801d013600a402e805703fe240c137801880bb026c17d81fd000600a415587b91026008c0058ced00aa07bc00e8d31005e11042f8817702da08dc13782ad1a6a349441384890bfa176c3d587b10f66192c3f58777104a18dc178807b23b6187440f85970d32100202bc0030052008c00e8d3100ba34d4013c489004d00a6001800b0046026c014805704de05dc02e809b0046002c001802900ae09bc81c91e880af007404d81ff0be2076408581371af635fc6b68f6720be04046b782bf1b0500a60118029003a0434051817b014a07fc013809b003a015c01180030016051410b82bd018a3af4029819f048e01d43b7879d0ef6451c10c821501be3bac2fc837f099608b416f8ece818b014c244824b227a1ec43bb8075033e3ae2052c023021a05ec06980030286017604d85f104de14040c14057a24a000a01ac26f0c661be4280856d18fd002e001809b04c243f402b85f10416003c006800b00ba00d202bc09b0f7e00d416b83cf04c217c4105800f001a002c16c80390e52192c119805707c5017601c809b05b21ca4325823307c60cb402bd1cd0381008e04d805d192226440118c5904c2278c61e8c250346070c6d1815e806b026c130816e8047044402e8c6503e232444c885f1003a322c2208c250136008c63e8057192a177c3498035187a486c4f18711046e32040ff8c8f026e17f461a8f3d0f563d8c40f8283224d00d664a8693003a322c2ef85f1088200d40a583510a2e03140b0905f0f12324c31c928280af008c63e82110222309402e8c65014a07c44c8801d1916110401a809b0f1630f4640814b06860df409881ff03d20ab40a38057186a0b740d1838f0386368c4e541478eca1ec43e190ab043904c66408c3d0686052c09b8c350386368c02b90148047044402e8c6513223244612801d013601c461e802306d643f4359830f03fe04dc0d18c350386368c15e89c6804701744c88c9100e230f410881110be2319400e8c8b184a2d9c04d8c950a2e031425f905f191a324c09b82bf0b76192c29683e3149e0c3c17c90fd04160f140068023239a23fa088c1d918490386069883e80bb000c3208f49184a026c0019139186a028c647811102ee05bc4c9810b055a0b4462c8c8900ae073c06e877d0eba038402e41118006026c00e81ff02220c3c094c0d7243e032438f4111800601ce04d91390221017615682d3227a30d200ec01d00050136187828e804f140405a401d80ba17bc3258073004e04a400e804d08aa14a405a86db00861854063401d803a17bc013812900e6017404d905f03ce1ca42f7842b03be0f64680830f1e9619d4063405d803a319c348401d813600743818131030206943a3873a803b05ec094883f013605b40398027025200747d186b91f9601340b4833301fe041200ec18102da14342f78ffd03b6192c1c2863f07c61c6c0588ffd03ce076c00e87d11f1a017422a814d01ee0682098c17b025220fa039c5ef1ecd009e2f7802708ad01be037807302f60c3c00c4027825217bc23d904f20be126c39492110c963d9c8cd84a1106e11f431f87831322003400780270b2a04c466d8147023e05ea0a3ccdb1baa02944c881e70136042c09b840b13c21bf402980770ede1ed43bd828501ba0ec40e681c08263026c7b38991018e417c23d85dd04ae04c46638147021604dc863840b0e36014c1a583650b95051e04d8f67018e264412b905f02da0ab408882d919da209c3d581b70f421c6c8d9834a8263079c06385fb132211ec240829d026239bc38d81b682630a7412b85dd23661e9c41283970c39044641f817a8137026c0018111025301242f7919d139a033c05580af0e5211f44cf411180061ca40889039000607fc0948c67247904460a381290006026c09885011ed211ac39480b5008648f406d861500fa13c476c8dd90b461c5c8c88111150606220a3c1290006026c0fa80470be2051c2808f690e52192c06780b508fa1b6c0f98f0e828f000c39481ff0006169c2b6856f24790506184817a8253033404d409d80921a4404e409b8006050466a81290d2204a405a81410456008404d82250912089a094c1470a0204a2115c147025214047b4814119aa17c436d864a828f051c0944227984a0a6463242259a620a6473241838e5218ba09ac183026a0cea0a0c641020e05040ff821f8bde192a0a0c12901ae05020f9cb6717ee12245fc40d78e8219042d1864b224a49b438b87470e9e035a0a0c1070c8204a428080b50c9644942f789db19ee1a0404d412982f607cc094814102f507ce1848c70830f47f408d409b98e2026c74a41459cd212247324141823e3432095c12b02f504b60c387f2823b050408e4125876e0b9408ec12502f5041e2f28f66813b1ef441e405b822a360a015c003231204b4015805b0f2205ec0a2809d00321c5430385011f11) (q (ReplayFast.packedGroup 6 0x446402e8099080a002a032c07500ee019407884fd1ec2018c067841080cb01d403b80cd00ca13ec680406589f6019203ac1f905aa0b4416981e1013616242c780751e9a12e425b8409011a3c9c03b8c730e4603740bf869505a203140bb80d50b4609143028105067e03ea06ec36b0ed903560698a84818b02d4187804d00321e8c30c8a84811b026c03a82d305aa023479380d2811b0b5416782d3224a041c06284e301aa04fc187808c81ab0b4c16a80c509c6026c03a85bb05a210247a6858f03f207840bb81050b460cfc07e80fb0a1e053c0d340d3816a03463a78030818b3d9c2f785d70136041c90f91250b1e162463982d108123d3416982d5059e01dc23a84d708da143c05a814f197e031477086190451031603b80a5014f185481c8042814b384c1538d4e81370b4c16882cf05aa07e404d84e523fa150c2a7854908ea11b405a80a5224a487c7b385e5013a1c0c38b86ef0086036c30a8e1d13ae3bb204ec09d0b29029604d81f905a60b5416881e1014a1a848fe81dd09ca11b42a7855102ee05ac05386712032065a053c0b51ed2010c83d86151509029616a82d309ca11cc04d81f905a2078402e800b09fe05dc051878b1fc60412051c7230ce211f410281b0813b136c24b409b85aa0b4c27040999ed218ca03bc07701a901361a287210dda18cc36d804c811b372400c40898a821524419407b8c963d24277406388da3c9482f8f8b0bde018a03cc2d305aa3c92032c46d02ee0194136826f091a151c7bc407789ce413a03ac39f013101ce75080d11aa501ae6a480d11d3d01960bb826d04de12aa02ec13f04da05da02dcd451852353c255820c80af0f940f5819710be065202ac41303d6055c19d4053874a1144089403f82ba07240ac87f2807709f400c83db04be1f6c33b8c50805f3394017846f08b100c630a8042805f01ac0058ce5005e02d404e802d09120e6401886ab0d621b6c2648632806320f467280ad1eaa0de2017cce518ce0332016ce9f05423842013c4531df9008e0e78152803b002c1518a94800b0224002400b8016026c00e80232346009a015c5f120bd008e005801d0136008c01582db005a06b40ff402d85b609a40b7402b804600ac7c580028057002c00e818703fd008e005801d005607fc0c3809b0016007401581ff027a008c167816c8057002c01180ad003a026c0158177046e09a40168c8b1896324c6408c590076178c0b682d3186a0d8c1ac8f0d187900b604d802b02f6008c005801d02da0b4c02d816d05a605ec01681151acd00b60bb823704d205b415682d302f602b408a8f0d005a35ec6b68d791ac6178c8a88359187d00ae04d800b027a008c015830f2322000a011c00b003a026c011802f192639b476e802d0bc600c4066810b027a04bc7728869090a014c01580b5046e09a431480790b963b041b08e3d00861dbc1ce920c806300740058027013500be005801d013600bc0138c6500160334005809b021604f40978c8d186a1334053802b046e09a40188c58805f008c005801d013600b401781ff019a042c097803f1af63b5c73284cd014e00ac11b8269006238d201fc09b001604bc085801d03fe00ac11b830f04d200fc6b68d6f1afa1b84046403f80a600fc02a8485099a02d4792816680ab38dc75d9143033e241201fc2c7058238a2015c02b026500be00591fd0135008e0118e08805347f43a64023803a3804625800b0046026a013d1fd03fd008e01191fd1c05008e0178dd5090a008c6b3812f0255008e02982c1014e0464032877d0ee601e433c823700563832005c023001600fc01480551ace04340bd814300aa002c02b8dd5007e008c0148d67021a028c029801d1c0224a404d8027055a017406383b30912371416b82fd039e03743be8773108e01e202ec09b007e008c014800b00aa359c086802700ae028c0298003003a24a47c581e70566067c02e876f125e01dc4b8847b0b9d017615680530f3a1dec2e880dd1b8a073c16b82fc804f002c02b803f0136008c01480551ace04346ea80a300a6000c0b78237004e09a41598dc5033e0af4497876f0f3a1dec79e914701be17e470484cb0459009e0058057007e008c01480551ace04340bd801d1c02009c0634057807e008c014800b00aa359c086817b0006015c094803f004600a400580551ace04340bd809b0006190418782cf00323d241a94057807e002c02a801d1c0212fc701405580ae006402e80550006007404d830f00e604a40ff407380aa041c001405d800601cc02a405780aa002c04d823702de0b3c42e4055807e0a74011805504a6396a02ac03f004600a4005840b053a007473285e3000624a4159819f125e1dc43d0865d04020d2c19e85ed0e3643dc7b48338805300fc04d8029026e0762014c00b0006026c89c805d03f6079c16c82ad007e008c00e89291a02048c02b8e011b8a121442e805500510176001809b227200fc011801d001624a40b7816d046e04dc0ff8d0104d23e2c0f382b3033e015c6ea808d1b89015e14e84bf1cc900fe00e809b00ae32d401f8ab705b207fc09b816c807f000c04d8057196a44e467d801d1a62002c66d85e303da1104011892919da015411e805d03fe34d409b84890bfa05b40c082ad1a72454431c87ab0f621ecc33987a10fd6207c3bb882504020bc403d803f0d7a) (ReplayFast.packedGroup 6 0x417c2f9800b003a01dc105823704c209bc01f856d00b6466c3168fcb13ba1d1c0388051042612bc40d8551097606e41ca8057024e39cc14f8d3e80a3008c02d919b0e2648442f8820b04de09842f9850102da014408280f9031d016e2b680230be2082c13792110be612ac238850102da0146019810500b20e1a01fc20b1ed2010c137826100160074008807705f602d422d855f123e0134281830f026e18541dc80db00fa1a3c0a4884b031a1f5c79580e90fee05cc230849124fe133c0288ec9033a36ea019c713024100c60238c728047008c38d871724221ca400e801100ee1d1c3a78043006205ec0bb816d019a340403f85a30a0600fc1398f8b1e92002c0f383e303b2068401983df022a0614048808f0976041402f84e8807f05b40bb80c7007e02440c081a505b2079c02d800b03420f7c0c2808f045e041202dc08b012617140eb403f82ee05ec08a810f0066022c24e8093056646ac37881d70dba0de404781b11a7500ce3e6800a8063010c019830f00323d2c01886170a020252019c04303c606b463380b5247a185404a4023803a00441a6802308d6078a011c01d00ee1ca4019802302ed00ce18790c70063006405a8f890c32026c0634023803a004403b830f019a1b24680401d80b600740088503006647f40fc802305a203ac0bb817b05a600c415480c3007e019465d8115185d01960d081b303ca19540b2405b80663d9c0fc802305a23da4021805b003a05dc019864105a60b3c018801100ee17c42f780cd124a01d430a80b500f615b423880890116169438b809c80b7041c019401d80b6007481c405b80460c3c03b82cf0032016c00e80430c2e1fc403a80a9077d007602d8023061e006401982d1059e07e409e813f1ed203ac06b87f101b6007202dd125006500d681c8034806700cc3f6803300460b4c16881f9002201dc02d817704da09bc7b480eb01b6002c0bd8065013204142b88d33010207940c94099a1b6134403cc20303610196027883709a21c4c082405b8066008c18780191ea2016c03b90390086185c782917f0069016e0198023061e3d4400c82d305a207e417d805d00161fc47b480eb0a02247c02180db016a185c03e8149210a40042688ef70316012c93f403380460b3c03b803302fe016c187813f086a006202dc077006605fc01182d305a207e40bd81771ed2010c21b810f022a30b40bc8a85040e00fe045809309a2075a019c0cd015a189401182cf00ee0c3c09e80190fe20efa011c031002201dc0b68023027a464478483b90321008e01180330192008c02d800b0c923dfc05b893d001a4824320913902da1a6c4cf854d236a00fc0d580c9222e1a9c02180cb02aa01f4031c46b01b500fe005907d23ca03cc0ad803e80b719247bf80b7127a0e4c0b6402382de05b403b8023027e09b40bf402381921c8c03b803102da008c3c5816f00b6419c00580c90e421d0414581d300c631040e38f690369018e0b88f6902e9008e02d817f026e0a2c21b81d303ba008c164831080b700e40fb40318d1a440c32282d50e121a6c01c81f705aa00440718f66802300440b684ff002200c4064864900b644dc352405b8c922a3c26f84e10cbe152434d4031802205b402d813d14b604bc47d89cd006200e4023802511ee31cc07387070e0611cc335403180b600440b7816d025e04f409c800b00c601dc04a86d900ca417c1ad863b0bda1c0c03d871f016a1d140184065827a04bc8f7406380ee09bc36c8f491f1618fc270405b802205b40b7807700b609bc27f8d0080b700440b684ff002205b40b780771a0209b402d846d2191016e03c80a701690136005807900b60a7c634401180ee00441878019009a13fc81c80430c2e019404c80630c6601e605e8ee080cb13fc07882d523dd0136008830f003201940068077027204f402380a5059e01e402683be814b01940238011027a0c3c00c80770e9a1ca40318f89016a186404d406381e213f4031409980ee104427e80b50c320232026c34501de3d24026872280eb0294770401182ee01940078011001a01dc7b4804300ea026416782d3018a0354892857924f220b408240d5819a05dc0bd8a8504da07646158115196d031603b80651ed20034008800f02ee010c03a809905aa0b4c7938345059e09cc36d8f4905221c8c78e9279020a499c0728cb2813303340bb800f0022003404c84dd09f6189c0d78410813303340bb809904de1b6c7a49118813303340bb80c70d2209b4101804b123e002c0ec8d471996349c1aa812c80eb184c26e820680cb01dc03a8065016a02640bb80cd018a104488c805d04de002c7b480310809031603a80650132033405a8729018a3da406a923d01a2031a06ac07500ca026406680c51ed248441c280db0cce03ac80b8c9f034a21041af40c580ca031405a8f690061031601c85f10c960f8c31f807500ca026490880b502ee3da4021855f00ee0334137826d001602f42f8905f217209848478237055a132c17d80c5170a2e246818d47185633bc6aa847f0bfe45443d987e50a7e1afc3a1868f006e210c422871b0b46205c0a8886302fa03dc1668104818b05dc136826f041e05ea05ecd4f053e39ea04cc0b500ee0c3c00c861901321ca47c4809b221e031a04dd1fd2312025204cc077011a02f409e874d01320022046c0770822))) (q (q (ReplayFast.packedGroup 5 0x340598a7b022e3b2c06d4019801200741498019009e247c02583c90be2002c32587070e3e3da486b80030c1a080c8f486030d3a066a00cc009003a0f240fa8a7b003e402c001c0030031007600080cc801f136c1f180528007002c05a8691224a03d2000c01d001e00040048023107a011c06788fb0dd2319c2358c73016a1a4438480d1123e009c0148479000500a605f800b017607140cc81a302bd009e055883d008e074488b8061075215c409d9077018100760118001001200741c440238002003c05683450e421d0400489c90fda033c7aa800b005e01240168c671ed246f409683e1010d000e2aa80028003003c000803d0276033c3de80ab004617c42d38541013d008e00482951e1e1c5c2d54001801e273400087ed0c82002432585e50075000600e800118ce003c00480cf0e52011c4d180b500123da4068923d1bb100767b480628003003c004800d00020a5410d8f0f13461c0c0ed4001801e1ca400480ab015e319c05a800b0be2448c23e83e3127a000414b85a91ed2034436d86a8801f003c004801d0792319c7b4846b016a010c06d807d0c2a01cc36d917f023a02cc147869101da247c0c4806a803b003c0048c671ed202d40218615003317c4892864b0db60082008c1250235003e0048cd519ca3da423580db13b6035c79f81ca801301dc00e8009003200a403b8009001e008c7828019002202d401881390d22009a018c0cd0031008e00c80471e8e003c00880b5001204f402e817b1ed2010c30a8cab022a361200cc00f0012007403b8411223201740058405002202d41958f6901a2036c221400f8022002400e80770c26003c8fe911904de0232008c009003a319c0bb801104de2122008cc6702da05dc004801d0022006488c81f504da0984005856d0066075c02c80230bee3ff4027849508be03fc26886b9031e058c16f80a30aa6088a011c00b03ea436423882cd23ba01e40124019a3fa00466338009003a01dc0668410801f10448d1874c8013008c00486b31ffa17cc90887290be211f446b800f0d3a42e4191800b036200e4325850107c606ec082400f8046002487e92110e5217c423e88d71ffa17cc00581b10d6600e4018864b20be00740088077016a0134281891f1ed2419c1dc83e30086185406d81bb00fa01a40de4009804600e490887290be211f4018905f0be6002c00e801100ee0bec01f800f009e080c025817702de006401a80b51f1218640268009053e071c48f83b91ed231ac74080db008601bc01b807d10d6168c1bb8148806b008c01f820302ee013c2f98501006a12aa01fc0230be2192c01c83e324221ca423e80310c7e) (ReplayFast.packedGroup 4 0xc1f6800b0e3e019c3588042802300740048cd50be2000c020820b0016025c008400f803a002466a85f100060104105800b012e003c008c7070e0a1c5c38c85a101b1003e00e800919aa17c400180410416098c3ff800520be448c1f180b103720bdc02a81350e8e490a002c00b001200740018709002217c4002800f0ffe12ec325400f837e17c4020820b04c6025c32080b90b2a152c01583ea800b000c00883ed00821c24004801d012e17c410580050026000c00883ed0be20104105800b0012007404b87ff004224b4021806701a202d40428729001d004e7bf80130002041200cc08501a50046004801d000205ec00884f702110046384801d00123354320864b0bda1c7c10f800b19ee082400180010e9e03440228043016a041430b84990a6201b2005c01d0012000c8bf810719a9000e00080cd0012000c6728cd50c82192c2f280110411000e00c87470046007400491250ffe17c432583e3004e00a40dd800102f60c2400585d520be00643a78003023a31e427d81d5023e0cec67a83b5030900a6011801d001244943ff85f10c960f8c00c80010e9e000c08e84fb016204140418102804f008c00e8009224a002c2ea8001110205ea011c01d0012007e0008da502f5006600080190dca0064000817b001244943909201068a)) (q (ReplayFast.packedGroup 2 0x2400887170e8e1d3c6f7854b0a92144411080a10cca17c41058263000e088c0d4801b0282416c00b40118002000c002800f0c820a442d4856d0ae20052007c01d001233542f880030082082c1f6800b00421ffc04b800f00221c6c00c81510026009200cc3e32245004e00c80028023004400e800919aa) (ReplayFast.packedGroup 1 0x12000400e801e8003003c0028641052202cc00692091e9a002c00e80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25680 : (runProg 6 (evenMask 217) (s25680,get4 s25680 0) p25680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 51] [40] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 51] [40] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h38 h56 h62 h78 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u56 (R u38 (R u22 Z2750 22) 38) 56)
  have good : Claims4 f s25680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,Z4976,Z907,Z907⟩,⟨Z1599,(R Z6598 u94 94),Z1599,Z1599⟩,⟨(R u113 Z2602 113),(R Z7454 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z175,(R Z3980 u78 78),Z175,Z175⟩,⟨(R u22 Z1044 22),Z5199,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1847,(R (R Z6839 u92 92) u94 94),Z1847,Z1847⟩,⟨(R u56 Z2858 56),Z7624,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z347,(R Z4384 u32 32),Z347,Z347⟩,⟨(R u56 Z1208 56),Z5556,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u112 Z2093 112),Z6965,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u45 Z3121 45),Z7826,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4765 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1368,Z6070,Z1368,Z1368⟩,⟨(R u45 Z2309 45),(R (R Z7141 u54 54) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z968,(R Z5015 u32 32),Z968,Z968⟩,⟨Z1615,Z6719,Z1615,Z1615⟩,⟨Z2663,(R Z7484 u54 54),Z2663,Z2663⟩⟩,⟨⟨Z194,Z4039,Z194,Z194⟩,⟨(R u22 Z1106 22),(R Z5270 u32 32),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1880,Z6869,Z1880,Z1880⟩,⟨(R Z2968 u62 62),(R Z7678 u54 54),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z365,(R Z4514 u32 32),Z365,Z365⟩,⟨Z1255,(R Z5663 u32 32),Z1255,Z1255⟩,⟨Z2195,Z6987,Z2195,Z2195⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨Z589,(R Z4828 u32 32),Z589,Z589⟩,⟨Z1422,Z6186,Z1422,Z1422⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7246,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z994,(R Z5079 u78 78),Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6760 u54 54),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2714 113),(R Z7538 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4120,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1164,(R Z5342 u32 32),Z1164,Z1164⟩,⟨(R (R u38 Z1964 38) u54 54),Z6904,(R (R u38 Z1964 38) u54 54),(R (R u38 Z1964 38) u54 54)⟩,⟨(R u43 Z3009 43),(R (R Z7738 u92 92) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4568 u32 32),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1309,(R Z5754 u32 32),Z1309,Z1309⟩,⟨(R u107 Z2226 107),Z7011,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3264⟩,⟨⟨(R Z665 u78 78),Z4893,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1492,Z6406,Z1492,Z1492⟩,⟨(R u113 Z2511 113),Z7399,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,(R Z5142 u78 78),Z1016,Z1016⟩,⟨Z1784,Z6806,Z1784,Z1784⟩,⟨Z2828,(R Z7596 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z325,Z4212,Z325,Z325⟩,⟨Z1184,Z5521,Z1184,Z1184⟩,⟨(R Z2046 u111 111),Z6940,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3073,(R Z7782 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z484,(R Z4733 u78 78),Z484,Z484⟩,⟨Z1325,Z5861,Z1325,Z1325⟩,⟨(R u43 Z2251 43),Z7035,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3322⟩,⟨⟨(R Z776 u111 111),Z4928,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u22 Z1536 22),Z6474,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u49 Z2531 49),Z7422,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z931 u86 86),Z4982,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1603,(R Z6638 u54 54),Z1603,Z1603⟩,⟨(R u113 Z2613 113),(R Z7458 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z181,Z3996,Z181,Z181⟩,⟨Z1083,Z5224,Z1083,Z1083⟩,⟨Z1853,(R Z6848 u94 94),Z1853,Z1853⟩,⟨(R u56 (R Z2863 u54 54) 56),(R (R Z7643 u92 92) u94 94),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z351,Z4420,Z351,Z351⟩,⟨(R u56 (R u22 Z1217 22) 56),Z5571,(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6970,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7837 u54 54),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4778,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1384,Z6083,Z1384,Z1384⟩,⟨(R u109 Z2322 109),Z7191,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,Z5026,Z979,Z979⟩,⟨Z1619,Z6725,Z1619,Z1619⟩,⟨Z2674,(R Z7492 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z221 65),(R Z4052 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u22 Z1119 22) u54 54),Z5279,(R (R u22 Z1119 22) u54 54),(R (R u22 Z1119 22) u54 54)⟩,⟨Z1885,Z6873,Z1885,Z1885⟩,⟨(R u126 Z2978 126),(R Z7684 u54 54),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z370 16),Z4544,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1278,(R Z5671 u32 32),Z1278,Z1278⟩,⟨(R Z2204 u110 110),(R (R Z6997 u54 54) u92 92),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3220⟩,⟨⟨(R Z615 u92 92),Z4843,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1434 u32 32),Z6226,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R Z7256 u92 92),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z998,(R Z5104 u78 78),Z998,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6783 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2726 113),(R Z7568 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4138 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1168,Z5364,Z1168,Z1168⟩,⟨(R (R u38 Z1969 38) u54 54),Z6910,(R (R u38 Z1969 38) u54 54),(R (R u38 Z1969 38) u54 54)⟩,⟨(R u107 Z3033 107),(R Z7760 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z406,(R Z4586 u32 32),Z406,Z406⟩,⟨Z1313,(R Z5768 u32 32),Z1313,Z1313⟩,⟨(R u107 Z2232 107),(R Z7018 u54 54),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3294 126)⟩,⟨⟨Z688,(R Z4908 u78 78),Z688,Z688⟩,⟨Z1507,Z6422,Z1507,Z1507⟩,⟨(R u113 Z2515 113),Z7406,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨Z1022,(R (R Z5154 u32 32) u78 78),Z1022,Z1022⟩,⟨(R u43 Z1801 43),Z6812,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2834 u120 120),(R Z7600 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z331,Z4220,Z331,Z331⟩,⟨Z1188,Z5529,Z1188,Z1188⟩,⟨(R u38 Z2050 38),Z6945,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z3077,(R (R Z7787 u54 54) u94 94),Z3077,Z3077⟩⟩,⟨⟨Z495,Z4738,Z495,Z495⟩,⟨Z1341,Z6005,Z1341,Z1341⟩,⟨(R u107 Z2271 107),(R Z7078 u54 54),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3333⟩,⟨⟨(R u16 Z788 16),(R Z4942 u32 32),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1584,(R Z6498 u94 94),Z1584,Z1584⟩,⟨(R u113 Z2551 113),Z7429,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,Z4996,Z936,Z936⟩,⟨Z1607,Z6687,Z1607,Z1607⟩,⟨Z2626,(R Z7470 u54 54),Z2626,Z2626⟩⟩,⟨⟨Z186,Z4007,Z186,Z186⟩,⟨(R Z1093 u86 86),(R Z5237 u32 32),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1862,(R (R Z6852 u54 54) u94 94),Z1862,Z1862⟩,⟨(R u49 Z2898 49),(R Z7653 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z356,(R Z4432 u32 32),Z356,Z356⟩,⟨Z1235,(R Z5598 u32 32),Z1235,Z1235⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6975,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z557 107),Z4798,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1408 u92 92),Z6118,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2326 109),Z7200,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,Z5046,Z985,Z985⟩,⟨Z1623,Z6730,Z1623,Z1623⟩,⟨Z2678,(R Z7526 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z231 65),Z4070,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1152,Z5300,Z1152,Z1152⟩,⟨Z1889,Z6888,Z1889,Z1889⟩,⟨(R u126 Z2985 126),(R (R Z7701 u54 54) u94 94),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z383,(R Z4554 u32 32),Z383,Z383⟩,⟨Z1287,(R Z5711 u32 32),Z1287,Z1287⟩,⟨(R u43 Z2212 43),(R Z7002 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3236⟩,⟨⟨(R u45 Z622 45),Z4856,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1466,Z6330,Z1466,Z1466⟩,⟨(R u49 Z2492 49),(R (R Z7261 u54 54) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3845,Z88,Z88⟩,⟨Z1002,(R Z5112 u78 78),Z1002,Z1002⟩,⟨(R u38 Z1744 38),Z6788,(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u56 Z2791 56),Z7573,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R Z4152 u32 32) u78 78),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1176,(R Z5376 u32 32),Z1176,Z1176⟩,⟨Z2018,Z6916,Z2018,Z2018⟩,⟨(R u107 Z3044 107),(R (R Z7772 u54 54) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z449 65),Z4612,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,(R Z5778 u32 32),Z1317,Z1317⟩,⟨(R u107 Z2239 107),(R Z7023 u54 54),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3303 126)⟩,⟨⟨Z750,(R Z4912 u78 78),Z750,Z750⟩,⟨(R Z1514 u94 94),(R Z6434 u54 54),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2519 113),Z7412,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3581⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,⟨Z1031,(R Z5164 u78 78),Z1031,Z1031⟩,⟨(R u107 Z1819 107),(R Z6820 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2838 u120 120),(R Z7604 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z336,Z4252,Z336,Z336⟩,⟨Z1193,Z5539,Z1193,Z1193⟩,⟨(R u56 Z2059 56),Z6956,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z3100 u92 92),(R (R Z7792 u54 54) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z506 u78 78),Z4745,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),Z6034,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7104,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4951,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1588,(R Z6549 u92 92),Z1588,Z1588⟩,⟨(R u113 Z2555 113),(R Z7435 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z5006,Z959,Z959⟩,⟨Z1611,Z6713,Z1611,Z1611⟩,⟨(R u56 Z2647 56),Z7480,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z190,Z4015,Z190,Z190⟩,⟨(R u22 Z1098 22),Z5261,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1870,Z6857,Z1870,Z1870⟩,⟨Z2949,(R Z7657 u94 94),Z2949,Z2949⟩⟩,⟨⟨Z360,Z4470,Z360,Z360⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z5614 u32 32),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2176,Z6979,Z2176,Z2176⟩,(R u126 Z3189 126)⟩,⟨⟨(R u16 Z576 16),Z4817,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1415,Z6149,Z1415,Z1415⟩,⟨(R u45 Z2336 45),(R Z7218 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z5067 u78 78),Z990,Z990⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z6747,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2694 49),(R Z7534 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4084 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1158,Z5329,Z1158,Z1158⟩,⟨(R u109 Z1931 109),(R Z6897 u54 54),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2991 126),(R (R Z7734 u92 92) u94 94),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z391,(R Z4562 u32 32),Z391,Z391⟩,⟨Z1305,Z5722,Z1305,Z1305⟩,⟨(R u43 Z2217 43),(R Z7006 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u109 Z659 109),(R Z4865 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,Z6354,Z1477,Z1477⟩,⟨(R u113 Z2507 113),Z7273,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1006,(R (R Z5128 u32 32) u78 78),Z1006,Z1006⟩,⟨(R Z1779 u102 102),(R Z6797 u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u56 Z2797 56),(R Z7584 u54 54),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z318,(R Z4168 u78 78),Z318,Z318⟩,⟨Z1180,Z5402,Z1180,Z1180⟩,⟨Z2026,(R Z6936 u92 92),Z2026,Z2026⟩,⟨Z3063,(R Z7777 u94 94),Z3063,Z3063⟩⟩,⟨⟨Z472,Z4672,Z472,Z472⟩,⟨Z1321,Z5804,Z1321,Z1321⟩,⟨(R u43 Z2244 43),Z7030,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3318⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4920 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1518,Z6450,Z1518,Z1518⟩,⟨(R u49 Z2524 49),Z7417,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩⟩,⟨⟨⟨Z164,Z3886,Z164,Z164⟩,⟨(R Z1039 u92 92),(R Z5182 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1833,Z6826,Z1833,Z1833⟩,⟨(R u56 Z2848 56),Z7612,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z343,Z4370,Z343,Z343⟩,⟨Z1200,(R Z5548 u32 32),Z1200,Z1200⟩,⟨(R u56 Z2068 56),(R Z6961 u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3104 u92 92),Z7816,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4755 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1359 u92 92) u94 94),Z6054,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z7128 u92 92) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4969 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1592,(R Z6582 u94 94),Z1592,Z1592⟩,⟨Z2575,(R (R Z7449 u54 54) u92 92),Z2575,Z2575⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z923,Z4978,Z923,Z923⟩,⟨Z1600,Z6609,Z1600,Z1600⟩,⟨(R u113 Z2603 113),(R Z7455 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z176,Z3983,Z176,Z176⟩,⟨(R u22 Z1051 22),Z5201,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1849,(R Z6842 u92 92),Z1849,Z1849⟩,⟨(R u56 Z2859 56),Z7626,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z348,Z4388,Z348,Z348⟩,⟨(R u56 Z1211 56),Z5558,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R Z2098 u102 102) u120 120),Z6966,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7828 u54 54),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4767 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1369,Z6074,Z1369,Z1369⟩,⟨(R u45 Z2310 45),(R Z7142 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z5018 u32 32),Z969,Z969⟩,⟨Z1616,(R Z6721 u92 92),Z1616,Z1616⟩,⟨Z2664,(R Z7485 u54 54),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z195 1),Z4040,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1107 22),(R Z5271 u32 32),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1882,(R Z6870 u54 54),Z1882,Z1882⟩,⟨Z2970,Z7679,Z2970,Z2970⟩⟩,⟨⟨Z366,(R Z4516 u32 32),Z366,Z366⟩,⟨Z1267,(R Z5665 u32 32),Z1267,Z1267⟩,⟨Z2201,Z6989,Z2201,Z2201⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4832,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1423,(R Z6198 u94 94),Z1423,Z1423⟩,⟨(R u112 Z2478 112),(R (R Z7248 u92 92) u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,(R Z5081 u78 78),Z995,Z995⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6779,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2719 113),Z7552,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),(R Z4124 u78 78),(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨Z1165,(R Z5353 u32 32),Z1165,Z1165⟩,⟨(R u38 Z1965 38),Z6905,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u43 Z3011 43),(R (R Z7739 u92 92) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4578 u32 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1310,(R Z5755 u32 32),Z1310,Z1310⟩,⟨(R u107 Z2228 107),(R Z7012 u54 54),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u16 Z682 16),(R Z4904 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1503,(R Z6410 u92 92),Z1503,Z1503⟩,⟨(R u113 Z2512 113),(R Z7401 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R (R Z5148 u32 32) u78 78),Z1018,Z1018⟩,⟨(R u43 Z1789 43),(R Z6808 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2831,(R Z7597 u94 94),Z2831,Z2831⟩⟩,⟨⟨Z328,(R Z4214 u32 32),Z328,Z328⟩,⟨Z1185,(R Z5522 u32 32),Z1185,Z1185⟩,⟨(R Z2047 u111 111),Z6941,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3074,(R (R Z7783 u54 54) u94 94),Z3074,Z3074⟩⟩,⟨⟨Z485,Z4734,Z485,Z485⟩,⟨Z1326,Z5978,Z1326,Z1326⟩,⟨(R u43 Z2252 43),(R Z7044 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3324⟩,⟨⟨(R u16 Z778 16),Z4931,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1542 u32 32) u62 62),(R Z6478 u54 54),(R (R Z1542 u32 32) u62 62),(R (R Z1542 u32 32) u62 62)⟩,⟨(R u49 Z2532 49),(R Z7424 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z932 u86 86),Z4988,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1604,(R Z6674 u54 54),Z1604,Z1604⟩,⟨(R u113 Z2614 113),(R Z7459 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z183,Z3998,Z183,Z183⟩,⟨(R Z1089 u86 86),(R Z5225 u32 32),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1856,(R Z6849 u94 94),Z1856,Z1856⟩,⟨(R u56 (R Z2864 u54 54) 56),(R Z7647 u92 92),(R u56 (R Z2864 u54 54) 56),(R u56 (R Z2864 u54 54) 56)⟩⟩,⟨⟨Z353,Z4422,Z353,Z353⟩,⟨(R u56 Z1220 56),Z5574,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6972 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u109 Z3143 109),Z7847,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z548 107),Z4781,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1385,(R Z6086 u54 54),Z1385,Z1385⟩,⟨(R u109 Z2323 109),(R Z7192 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5036,Z980,Z980⟩,⟨Z1620,Z6726,Z1620,Z1620⟩,⟨(R Z2675 u120 120),(R Z7503 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4056,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u22 Z1121 22) u54 54),Z5282,(R (R u22 Z1121 22) u54 54),(R (R u22 Z1121 22) u54 54)⟩,⟨Z1886,(R Z6874 u54 54),Z1886,Z1886⟩,⟨(R u126 Z2979 126),(R (R Z7688 u92 92) u94 94),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u16 Z371 16),Z4550,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1279,Z5687,Z1279,Z1279⟩,⟨Z2205,(R Z6998 u92 92),Z2205,Z2205⟩,Z3232⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4846,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1435 u32 32),Z6298,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R Z7258 u94 94),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R Z5106 u78 78),Z999,Z999⟩,⟨Z1731,(R Z6784 u94 94),Z1731,Z1731⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(R Z7569 u94 94),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4146 u78 78),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1172,Z5372,Z1172,Z1172⟩,⟨Z1996,Z6912,Z1996,Z1996⟩,⟨(R u107 Z3035 107),(R (R Z7764 u54 54) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4587 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1314,(R Z5771 u32 32),Z1314,Z1314⟩,⟨(R u107 Z2233 107),Z7019,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u112 Z3296 112)⟩,⟨⟨Z696,(R Z4909 u78 78),Z696,Z696⟩,⟨Z1509,Z6426,Z1509,Z1509⟩,⟨(R u113 Z2516 113),(R Z7407 u54 54),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1025,(R (R Z5156 u32 32) u78 78),Z1025,Z1025⟩,⟨(R u43 Z1802 43),Z6813,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2835 u120 120),(R (R Z7601 u54 54) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z332,Z4228,Z332,Z332⟩,⟨Z1189,(R Z5532 u32 32),Z1189,Z1189⟩,⟨(R u56 (R u38 Z2052 38) 56),(R Z6949 u92 92),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨Z3078,(R Z7788 u94 94),Z3078,Z3078⟩⟩,⟨⟨Z499,Z4739,Z499,Z499⟩,⟨Z1342,Z6006,Z1342,Z1342⟩,⟨(R u107 Z2272 107),Z7079,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3337⟩,⟨⟨(R (R (R u16 Z802 16) u32 32) u48 48),Z4943,(R (R (R u16 Z802 16) u32 32) u48 48),(R (R (R u16 Z802 16) u32 32) u48 48)⟩,⟨Z1585,(R Z6518 u54 54),Z1585,Z1585⟩,⟨(R u113 Z2552 113),(R Z7430 u54 54),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R Z5002 u32 32),Z941,Z941⟩,⟨Z1608,(R Z6690 u54 54),Z1608,Z1608⟩,⟨Z2628,Z7474,Z2628,Z2628⟩⟩,⟨⟨Z187,(R Z4010 u32 32),Z187,Z187⟩,⟨Z1094,(R Z5248 u32 32),Z1094,Z1094⟩,⟨Z1863,(R Z6853 u94 94),Z1863,Z1863⟩,⟨(R u49 Z2902 49),(R Z7654 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z357,Z4444,Z357,Z357⟩,⟨Z1244,(R Z5608 u32 32),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6976,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z558 107),Z4814,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1409 u92 92),Z6122,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2327 109),(R Z7206 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,Z5055,Z986,Z986⟩,⟨Z1624,Z6736,Z1624,Z1624⟩,⟨(R Z2679 u120 120),(R (R Z7527 u54 54) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1153,Z5302,Z1153,Z1153⟩,⟨Z1890,Z6889,Z1890,Z1890⟩,⟨Z2987,(R Z7703 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z385,(R Z4555 u32 32),Z385,Z385⟩,⟨Z1293,(R Z5714 u32 32),Z1293,Z1293⟩,⟨(R u43 Z2213 43),(R Z7003 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3237⟩,⟨⟨(R u45 Z628 45),(R Z4859 u32 32),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1467,(R Z6334 u54 54),Z1467,Z1467⟩,⟨(R u49 Z2496 49),(R Z7262 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,(R Z5114 u78 78),Z1003,Z1003⟩,⟨Z1755,(R Z6789 u54 54),Z1755,Z1755⟩,⟨(R u56 Z2793 56),(R Z7574 u54 54),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z300,(R Z4156 u78 78),Z300,Z300⟩,⟨Z1177,(R Z5379 u32 32),Z1177,Z1177⟩,⟨Z2020,Z6933,Z2020,Z2020⟩,⟨(R u107 Z3045 107),(R Z7773 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z455,Z4620,Z455,Z455⟩,⟨Z1318,(R Z5787 u32 32),Z1318,Z1318⟩,⟨(R u107 Z2240 107),(R Z7027 u54 54),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨Z761,(R Z4914 u78 78),Z761,Z761⟩,⟨(R Z1515 u94 94),Z6438,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2520 113),(R Z7413 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3582⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1034,(R Z5172 u78 78),Z1034,Z1034⟩,⟨(R u107 Z1827 107),Z6823,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2845 56),Z7606,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z340,Z4262,Z340,Z340⟩,⟨Z1195,(R Z5542 u32 32),Z1195,Z1195⟩,⟨(R u56 (R u38 Z2061 38) 56),Z6958,(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨(R Z3101 u92 92),(R (R Z7793 u54 54) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z507 u78 78),Z4748,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),Z6042,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2276 107),(R Z7109 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4966,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1589,(R (R Z6554 u54 54) u92 92),Z1589,Z1589⟩,⟨(R u113 Z2556 113),Z7442,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,Z5011,Z960,Z960⟩,⟨Z1612,Z6714,Z1612,Z1612⟩,⟨Z2648,Z7481,Z2648,Z2648⟩⟩,⟨⟨Z191,Z4023,Z191,Z191⟩,⟨(R u22 Z1100 22),Z5262,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1875,Z6863,Z1875,Z1875⟩,⟨Z2960,(R Z7659 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z361 16),(R Z4474 u32 32),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1252 u120 120),(R Z5616 u32 32),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2177,Z6981,Z2177,Z2177⟩,(R u126 Z3195 126)⟩,⟨⟨(R u16 Z577 16),Z4820,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1416,(R Z6154 u54 54),Z1416,Z1416⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7223 u54 54),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,(R Z5070 u78 78),Z991,Z991⟩,⟨(R (R Z1675 u80 80) u94 94),Z6751,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2708 113),(R (R Z7535 u54 54) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z4088,Z244,Z244⟩,⟨Z1159,(R Z5330 u32 32),Z1159,Z1159⟩,⟨(R u109 Z1936 109),Z6898,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2996,(R (R Z7735 u92 92) u94 94),Z2996,Z2996⟩⟩,⟨⟨Z392,(R Z4563 u32 32),Z392,Z392⟩,⟨Z1306,Z5732,Z1306,Z1306⟩,⟨(R u43 Z2222 43),(R Z7007 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u109 Z660 109),(R Z4867 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1481,(R Z6366 u94 94),Z1481,Z1481⟩,⟨(R u113 Z2508 113),Z7284,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1007,(R Z5129 u78 78),Z1007,Z1007⟩,⟨(R Z1780 u102 102),Z6800,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2807,(R (R Z7588 u92 92) u94 94),Z2807,Z2807⟩⟩,⟨⟨Z320,(R Z4180 u78 78),Z320,Z320⟩,⟨Z1181,Z5405,Z1181,Z1181⟩,⟨Z2032,(R Z6937 u94 94),Z2032,Z2032⟩,⟨Z3065,(R (R Z7778 u54 54) u94 94),Z3065,Z3065⟩⟩,⟨⟨Z475,Z4684,Z475,Z475⟩,⟨Z1322,Z5806,Z1322,Z1322⟩,⟨(R u43 Z2245 43),(R Z7031 u54 54),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3319⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4921,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u22 Z1524 22),(R Z6454 u92 92),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u49 Z2525 49),Z7418,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3591⟩⟩,⟨⟨⟨Z165,Z3975,Z165,Z165⟩,⟨(R Z1040 u92 92),Z5194,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1837,Z6828,Z1837,Z1837⟩,⟨(R u56 Z2849 56),Z7618,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z344,Z4375,Z344,Z344⟩,⟨Z1201,(R Z5550 u32 32),Z1201,Z1201⟩,⟨(R u112 Z2080 112),(R Z6962 u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z3105,Z7818,Z3105,Z3105⟩⟩,⟨⟨(R Z511 u78 78),(R Z4757 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1360,Z6058,Z1360,Z1360⟩,⟨(R u45 Z2300 45),(R Z7138 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4970,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1593 u32 32),(R (R Z6586 u54 54) u94 94),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u49 Z2576 49),(R Z7451 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z4980,Z924,Z924⟩,⟨Z1601,Z6610,Z1601,Z1601⟩,⟨(R u113 Z2604 113),(R Z7456 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z177,Z3984,Z177,Z177⟩,⟨Z1068,Z5205,Z1068,Z1068⟩,⟨Z1850,(R Z6843 u92 92),Z1850,Z1850⟩,⟨(R u56 Z2860 56),(R Z7629 u54 54),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z349,Z4400,Z349,Z349⟩,⟨(R u22 Z1213 22),Z5566,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6967 u54 54),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7833 u54 54),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4768,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1371,Z6081,Z1371,Z1371⟩,⟨(R u45 Z2311 45),(R Z7163 u54 54),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z5020 u32 32),Z970,Z970⟩,⟨Z1617,(R Z6722 u94 94),Z1617,Z1617⟩,⟨Z2669,Z7487,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z200 1),Z4047,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1109 22),(R Z5274 u32 32),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1883,Z6871,Z1883,Z1883⟩,⟨(R Z2972 u62 62),Z7680,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u16 Z367 16),Z4528,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1275,(R Z5666 u32 32),Z1275,Z1275⟩,⟨(R Z2202 u110 110),(R (R Z6992 u92 92) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R Z613 u80 80),Z4835,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1428,Z6210,Z1428,Z1428⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (R Z7253 u54 54) u92 92),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z996,(R Z5085 u78 78),Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6780,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2720 113),Z7558,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),(R Z4128 u78 78),(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨Z1166,Z5360,Z1166,Z1166⟩,⟨(R (R u38 Z1966 38) u54 54),(R Z6907 u92 92),(R (R u38 Z1966 38) u54 54),(R (R u38 Z1966 38) u54 54)⟩,⟨(R u43 Z3018 43),(R (R Z7740 u92 92) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4580 u32 32),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1311,(R Z5758 u32 32),Z1311,Z1311⟩,⟨(R u107 Z2229 107),Z7016,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u16 Z683 16),(R Z4905 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1504,(R Z6414 u94 94),Z1504,Z1504⟩,⟨(R u113 Z2513 113),(R Z7402 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,(R (R Z5150 u32 32) u78 78),Z1019,Z1019⟩,⟨(R u43 Z1792 43),(R Z6809 u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2832,(R Z7598 u94 94),Z2832,Z2832⟩⟩,⟨⟨Z329,(R Z4215 u32 32),Z329,Z329⟩,⟨Z1186,Z5523,Z1186,Z1186⟩,⟨(R Z2048 u111 111),(R Z6942 u54 54),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3075,(R Z7784 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z488,Z4735,Z488,Z488⟩,⟨Z1327,Z5982,Z1327,Z1327⟩,⟨(R u112 (R u107 Z2269 107) 112),Z7069,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3325⟩,⟨⟨(R u16 Z779 16),Z4934,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1572,Z6482,Z1572,Z1572⟩,⟨(R u113 Z2549 113),(R Z7425 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,Z4990,Z933,Z933⟩,⟨Z1605,Z6677,Z1605,Z1605⟩,⟨(R u113 Z2616 113),(R Z7460 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z184,Z3999,Z184,Z184⟩,⟨(R Z1090 u86 86),Z5226,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1858,(R Z6850 u94 94),Z1858,Z1858⟩,⟨(R u56 Z2865 56),(R Z7650 u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z354,Z4426,Z354,Z354⟩,⟨Z1232,Z5576,Z1232,Z1232⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6973 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z551 107),(R Z4789 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1397,Z6089,Z1397,Z1397⟩,⟨(R u109 Z2324 109),(R Z7193 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z5039,Z983,Z983⟩,⟨Z1621,(R Z6727 u54 54),Z1621,Z1621⟩,⟨(R Z2676 u120 120),(R Z7513 u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4060,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,Z5292,Z1148,Z1148⟩,⟨Z1887,Z6875,Z1887,Z1887⟩,⟨(R u126 Z2983 126),(R Z7695 u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z380,Z4552,Z380,Z380⟩,⟨Z1281,(R Z5708 u32 32),Z1281,Z1281⟩,⟨(R Z2206 u110 110),(R Z6999 u92 92),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3234⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4849 u32 32),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1437,Z6302,Z1437,Z1437⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z7259 u94 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1000,(R Z5108 u78 78),Z1000,Z1000⟩,⟨(R u38 Z1742 38),Z6786,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2787,Z7570,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z4148 u78 78),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1173,(R Z5373 u32 32),Z1173,Z1173⟩,⟨Z2006,(R Z6913 u54 54),Z2006,Z2006⟩,⟨(R u107 Z3037 107),(R Z7767 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4588 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1315,(R Z5773 u32 32),Z1315,Z1315⟩,⟨(R u107 Z2234 107),Z7021,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u112 Z3300 112)⟩,⟨⟨Z724,(R Z4910 u78 78),Z724,Z724⟩,⟨Z1510,Z6429,Z1510,Z1510⟩,⟨(R u113 Z2517 113),Z7410,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨Z1027,(R Z5159 u78 78),Z1027,Z1027⟩,⟨(R u107 Z1815 107),(R Z6814 u54 54),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2836 u120 120),(R Z7602 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z334,Z4232,Z334,Z334⟩,⟨Z1190,Z5533,Z1190,Z1190⟩,⟨(R u56 Z2055 56),(R Z6950 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3089,(R Z7790 u94 94),Z3089,Z3089⟩⟩,⟨⟨Z500,Z4740,Z500,Z500⟩,⟨Z1343,Z6007,Z1343,Z1343⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7086 u94 94),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4946,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1586,(R (R Z6534 u92 92) u94 94),Z1586,Z1586⟩,⟨(R u113 Z2553 113),Z7433,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z957,Z5003,Z957,Z957⟩,⟨Z1609,(R Z6694 u54 54),Z1609,Z1609⟩,⟨(R u56 Z2645 56),(R Z7475 u54 54),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z188,(R Z4011 u32 32),Z188,Z188⟩,⟨(R u22 Z1096 22),Z5252,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1864,(R Z6854 u94 94),Z1864,Z1864⟩,⟨(R u113 Z2928 113),(R Z7655 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4458,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5610 u32 32),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2155,Z6977,Z2155,Z2155⟩,(R u126 Z3185 126)⟩,⟨⟨Z565,Z4815,Z565,Z565⟩,⟨(R Z1410 u92 92),(R Z6134 u94 94),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7215,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,(R Z5057 u78 78),Z988,Z988⟩,⟨Z1660,(R Z6739 u94 94),Z1660,Z1660⟩,⟨(R Z2680 u120 120),(R Z7532 u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4080,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,Z5327,Z1154,Z1154⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6892 u94 94),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u126 Z2989 126),(R Z7708 u54 54),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z386,(R Z4556 u32 32),Z386,Z386⟩,⟨Z1301,(R Z5716 u32 32),Z1301,Z1301⟩,⟨(R u43 Z2214 43),(R Z7004 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3246⟩,⟨⟨(R u45 Z634 45),(R Z4861 u32 32),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1468,Z6338,Z1468,Z1468⟩,⟨(R u49 Z2505 49),(R Z7263 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3849,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R Z5115 u78 78),Z1004,Z1004⟩,⟨Z1772,Z6792,Z1772,Z1772⟩,⟨(R u56 Z2795 56),Z7577,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z310,(R Z4164 u78 78),Z310,Z310⟩,⟨Z1178,(R Z5381 u32 32),Z1178,Z1178⟩,⟨Z2021,Z6934,Z2021,Z2021⟩,⟨Z3047,(R Z7775 u94 94),Z3047,Z3047⟩⟩,⟨⟨Z459,Z4652,Z459,Z459⟩,⟨Z1319,Z5796,Z1319,Z1319⟩,⟨(R (R u107 Z2241 107) u111 111),Z7028,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u112 Z3309 112)⟩,⟨⟨Z764,(R Z4915 u78 78),Z764,Z764⟩,⟨(R Z1516 u94 94),Z6442,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2521 113),(R Z7414 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3585⟩⟩,⟨⟨⟨Z162,Z3884,Z162,Z162⟩,⟨(R Z1036 u92 92),(R Z5177 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1828 107),Z6824,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2846 56),(R Z7608 u54 54),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z341,Z4270,Z341,Z341⟩,⟨Z1196,(R Z5544 u32 32),Z1196,Z1196⟩,⟨(R u38 Z2062 38),Z6959,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R Z3102 u92 92),(R Z7795 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z508 u78 78),Z4750,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),Z6046,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2277 107),Z7115,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3355⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4967,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1590,(R Z6570 u94 94),Z1590,Z1590⟩,⟨(R u113 Z2557 113),(R (R Z7444 u92 92) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,(R Z5012 u32 32),Z962,Z962⟩,⟨Z1613,Z6716,Z1613,Z1613⟩,⟨Z2652,Z7482,Z2652,Z2652⟩⟩,⟨⟨Z192,Z4026,Z192,Z192⟩,⟨(R u22 Z1101 22),Z5267,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1876,Z6864,Z1876,Z1876⟩,⟨Z2961,(R Z7663 u54 54),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z362 16),(R Z4476 u32 32),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R Z1253 u86 86) u120 120),Z5622,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2178,(R Z6982 u92 92),Z2178,Z2178⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨Z579,Z4823,Z579,Z579⟩,⟨Z1417,Z6174,Z1417,Z1417⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7234 u54 54),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R Z5074 u78 78),Z992,Z992⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z6755 u94 94),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2712 113),(R Z7536 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,Z4096,Z247,Z247⟩,⟨Z1160,Z5331,Z1160,Z1160⟩,⟨(R Z1939 u102 102),Z6900,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u43 Z3002 43),(R (R Z7736 u92 92) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z395,(R Z4564 u32 32),Z395,Z395⟩,⟨Z1307,Z5740,Z1307,Z1307⟩,⟨(R u43 Z2223 43),(R Z7008 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u109 Z663 109),Z4873,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1489,(R Z6386 u54 54),Z1489,Z1489⟩,⟨(R u113 Z2509 113),Z7286,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,(R Z5132 u78 78),Z1008,Z1008⟩,⟨Z1781,Z6801,Z1781,Z1781⟩,⟨Z2813,(R Z7592 u92 92),Z2813,Z2813⟩⟩,⟨⟨Z321,(R Z4188 u78 78),Z321,Z321⟩,⟨Z1182,Z5416,Z1182,Z1182⟩,⟨(R Z2043 u111 111),Z6938,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z3067,(R Z7779 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z478,Z4692,Z478,Z478⟩,⟨Z1323,Z5840,Z1323,Z1323⟩,⟨(R u43 Z2246 43),(R Z7032 u54 54),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3320⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4924,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1525,(R Z6458 u94 94),Z1525,Z1525⟩,⟨(R u49 Z2526 49),(R Z7419 u54 54),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3598⟩⟩,⟨⟨⟨Z172,Z3976,Z172,Z172⟩,⟨(R Z1041 u92 92),Z5197,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1840,(R Z6830 u94 94),Z1840,Z1840⟩,⟨(R u56 Z2850 56),(R Z7619 u54 54),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z345,Z4378,Z345,Z345⟩,⟨(R u22 Z1204 22),Z5552,(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2082,Z6963,Z2082,Z2082⟩,⟨(R u45 Z3117 45),(R Z7819 u54 54),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z512,(R (R Z4758 u32 32) u78 78),Z512,Z512⟩,⟨Z1362,(R Z6062 u92 92),Z1362,Z1362⟩,⟨(R u45 Z2306 45),(R Z7139 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3385⟩,⟨⟨Z883,Z4972,Z883,Z883⟩,⟨(R Z1596 u32 32),(R Z6590 u94 94),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u49 Z2579 49),(R Z7452 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z930 u86 86),(R Z4981 u32 32),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1602,(R Z6614 u54 54),Z1602,Z1602⟩,⟨(R u113 Z2605 113),(R (R Z7457 u54 54) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z178,Z3995,Z178,Z178⟩,⟨Z1082,Z5207,Z1082,Z1082⟩,⟨Z1851,(R (R Z6844 u54 54) u92 92),Z1851,Z1851⟩,⟨(R u56 (R Z2861 u54 54) 56),(R Z7634 u94 94),(R u56 (R Z2861 u54 54) 56),(R u56 (R Z2861 u54 54) 56)⟩⟩,⟨⟨Z350,Z4412,Z350,Z350⟩,⟨(R u56 (R u22 Z1214 22) 56),Z5569,(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6968,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7836,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4774 u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1383,Z6082,Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z7189,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3415⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z971,Z5023,Z971,Z971⟩,⟨Z1618,Z6724,Z1618,Z1618⟩,⟨Z2670,(R Z7491 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z206 1),(R Z4051 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1112 22),(R Z5276 u32 32),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1884,Z6872,Z1884,Z1884⟩,⟨(R u126 Z2973 126),(R Z7683 u54 54),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 Z368 16),Z4532,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1276,(R Z5669 u32 32),Z1276,Z1276⟩,⟨(R Z2203 u110 110),(R Z6996 u92 92),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3211⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4839 u32 32),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1429,(R Z6218 u54 54),Z1429,Z1429⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R Z7255 u92 92),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,(R Z5087 u78 78),Z997,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6781,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2725 113),Z7565,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4136 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1167,(R Z5363 u32 32),Z1167,Z1167⟩,⟨(R (R u38 Z1967 38) u54 54),(R Z6908 u94 94),(R (R u38 Z1967 38) u54 54),(R (R u38 Z1967 38) u54 54)⟩,⟨(R u107 Z3028 107),(R Z7747 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4585 u32 32),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1312,(R Z5760 u32 32),Z1312,Z1312⟩,⟨(R u107 Z2230 107),Z7017,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨(R u16 Z685 16),(R Z4907 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1506,Z6418,Z1506,Z1506⟩,⟨(R u113 Z2514 113),Z7405,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,(R (R Z5151 u32 32) u78 78),Z1021,Z1021⟩,⟨(R u43 Z1793 43),Z6811,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2833,(R Z7599 u94 94),Z2833,Z2833⟩⟩,⟨⟨Z330,(R Z4216 u32 32),Z330,Z330⟩,⟨Z1187,Z5525,Z1187,Z1187⟩,⟨Z2049,Z6943,Z2049,Z2049⟩,⟨Z3076,(R Z7785 u94 94),Z3076,Z3076⟩⟩,⟨⟨Z489,Z4737,Z489,Z489⟩,⟨Z1330,(R Z5994 u94 94),Z1330,Z1330⟩,⟨(R u107 Z2270 107),(R Z7073 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3328⟩,⟨⟨(R u16 Z782 16),Z4936,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1583,Z6486,Z1583,Z1583⟩,⟨(R u113 Z2550 113),Z7428,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z934 u86 86),Z4993,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1606,Z6685,Z1606,Z1606⟩,⟨(R u113 Z2617 113),(R Z7464 u54 54),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z185,Z4003,Z185,Z185⟩,⟨(R Z1091 u86 86),Z5228,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1859,(R Z6851 u94 94),Z1859,Z1859⟩,⟨(R u56 (R Z2866 u54 54) 56),(R Z7652 u94 94),(R u56 (R Z2866 u54 54) 56),(R u56 (R Z2866 u54 54) 56)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4430 u32 32),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1233,(R Z5588 u32 32),Z1233,Z1233⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6974,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z556 107),Z4790,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1407 u92 92),Z6094,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2325 109),Z7195,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,Z5044,Z984,Z984⟩,⟨Z1622,Z6728,Z1622,Z1622⟩,⟨(R Z2677 u120 120),(R (R Z7522 u92 92) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4068,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1151,Z5297,Z1151,Z1151⟩,⟨Z1888,Z6886,Z1888,Z1888⟩,⟨(R u126 Z2984 126),(R Z7697 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z382,(R Z4553 u32 32),Z382,Z382⟩,⟨Z1286,(R Z5710 u32 32),Z1286,Z1286⟩,⟨(R u43 Z2211 43),(R Z7001 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3235⟩,⟨⟨Z618,Z4853,Z618,Z618⟩,⟨(R Z1439 u32 32),(R Z6314 u94 94),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u49 Z2490 49),(R Z7260 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3843,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,(R Z5109 u78 78),Z1001,Z1001⟩,⟨(R u38 Z1743 38),Z6787,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u56 Z2790 56),Z7571,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z4150 u32 32) u78 78),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1175,(R Z5375 u32 32),Z1175,Z1175⟩,⟨Z2017,Z6914,Z2017,Z2017⟩,⟨(R u107 Z3042 107),(R Z7771 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4596,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,(R Z5776 u32 32),Z1316,Z1316⟩,⟨(R u107 Z2238 107),Z7022,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨(R u16 Z732 16),(R (R Z4911 u32 32) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1513 u94 94),Z6430,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2518 113),Z7411,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3579⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨Z1028,(R Z5162 u78 78),Z1028,Z1028⟩,⟨(R u107 Z1818 107),(R Z6819 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2837 u120 120),(R Z7603 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z335,Z4244,Z335,Z335⟩,⟨Z1192,Z5536,Z1192,Z1192⟩,⟨Z2056,Z6954,Z2056,Z2056⟩,⟨Z3099,(R (R Z7791 u54 54) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z501,(R Z4741 u32 32),Z501,Z501⟩,⟨Z1353,(R Z6014 u54 54),Z1353,Z1353⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z7098 u94 94),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4949,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1587,(R Z6546 u92 92),Z1587,Z1587⟩,⟨(R u113 Z2554 113),(R Z7434 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z5005,Z958,Z958⟩,⟨Z1610,Z6705,Z1610,Z1610⟩,⟨(R u56 Z2646 56),(R Z7479 u54 54),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z189,(R Z4012 u32 32),Z189,Z189⟩,⟨(R u22 Z1097 22),(R Z5258 u32 32),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1869,(R Z6855 u94 94),Z1869,Z1869⟩,⟨Z2946,(R (R Z7656 u54 54) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z359,Z4466,Z359,Z359⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z5611 u32 32),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2175,(R Z6978 u54 54),Z2175,Z2175⟩,(R u126 Z3186 126)⟩,⟨⟨Z573,(R Z4816 u32 32),Z573,Z573⟩,⟨(R Z1411 u92 92),Z6138,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7217 u92 92),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R (R Z5063 u32 32) u78 78),Z989,Z989⟩,⟨(R (R Z1673 u92 92) u94 94),Z6742,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨Z2681,(R Z7533 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),(R Z4082 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,Z5328,Z1155,Z1155⟩,⟨(R u109 Z1930 109),Z6896,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2990 126),Z7709,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z389,(R Z4561 u32 32),Z389,Z389⟩,⟨Z1304,Z5719,Z1304,Z1304⟩,⟨(R u43 Z2216 43),(R (R Z7005 u54 54) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u109 Z657 109),(R Z4862 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1471,Z6350,Z1471,Z1471⟩,⟨(R u113 Z2506 113),(R Z7264 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,(R (R Z5117 u32 32) u78 78),Z1005,Z1005⟩,⟨(R Z1778 u102 102),Z6794,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u56 Z2796 56),(R Z7579 u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z315,(R Z4166 u78 78),Z315,Z315⟩,⟨Z1179,Z5387,Z1179,Z1179⟩,⟨Z2023,Z6935,Z2023,Z2023⟩,⟨Z3052,(R Z7776 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z471,Z4664,Z471,Z471⟩,⟨Z1320,Z5801,Z1320,Z1320⟩,⟨Z2242,Z7029,Z2242,Z2242⟩,Z3317⟩,⟨⟨Z767,(R Z4918 u78 78),Z767,Z767⟩,⟨(R Z1517 u94 94),Z6446,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2522,Z7415,Z2522,Z2522⟩,Z3587⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,⟨Z1038,(R Z5180 u78 78),Z1038,Z1038⟩,⟨(R u107 Z1830 107),(R Z6825 u54 54),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2847 56),Z7609,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z342,(R Z4276 u32 32),Z342,Z342⟩,⟨Z1197,(R Z5545 u32 32),Z1197,Z1197⟩,⟨(R u56 (R u38 Z2065 38) 56),Z6960,(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨(R Z3103 u92 92),(R Z7808 u54 54),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z509,(R Z4752 u78 78),Z509,Z509⟩,⟨(R Z1357 u92 92),Z6050,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2297 45),Z7117,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4968,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,(R Z6574 u94 94),Z1591,Z1591⟩,⟨(R u113 Z2558 113),(R Z7448 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R Z5014 u32 32),Z967,Z967⟩,⟨Z1614,Z6718,Z1614,Z1614⟩,⟨Z2662,(R Z7483 u54 54),Z2662,Z2662⟩⟩,⟨⟨Z193,Z4028,Z193,Z193⟩,⟨(R u22 Z1103 22),(R Z5268 u32 32),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1879,Z6866,Z1879,Z1879⟩,⟨Z2962,(R Z7669 u54 54),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z364 16),Z4488,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1254,(R Z5653 u32 32),Z1254,Z1254⟩,⟨Z2179,(R Z6983 u94 94),Z2179,Z2179⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u16 Z582 16),Z4825,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1421,Z6182,Z1421,Z1421⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7239 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R (R Z5078 u32 32) u78 78),Z993,Z993⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z6758,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2713 113),(R Z7537 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4112,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1161,Z5339,Z1161,Z1161⟩,⟨(R u38 Z1956 38),Z6902,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u43 Z3005 43),(R (R (R Z7737 u54 54) u92 92) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z398,(R Z4566 u32 32),Z398,Z398⟩,⟨Z1308,Z5742,Z1308,Z1308⟩,⟨(R u43 Z2225 43),Z7010,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u109 Z664 109),Z4891,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1490,Z6402,Z1490,Z1490⟩,⟨(R u113 Z2510 113),Z7291,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,(R (R Z5138 u32 32) u78 78),Z1009,Z1009⟩,⟨(R Z1782 u102 102),(R Z6802 u54 54),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2827,(R (R Z7593 u54 54) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z323,Z4202,Z323,Z323⟩,⟨Z1183,Z5512,Z1183,Z1183⟩,⟨(R Z2044 u111 111),Z6939,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z3070,(R Z7781 u94 94),Z3070,Z3070⟩⟩,⟨⟨Z480,Z4728,Z480,Z480⟩,⟨Z1324,Z5842,Z1324,Z1324⟩,⟨(R u43 Z2250 43),(R Z7033 u54 54),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3321⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4927 u32 32),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u22 Z1527 22),Z6466,(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u49 Z2530 49),Z7420,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3601⟩⟩,⟨⟨⟨Z173,(R Z3979 u78 78),Z173,Z173⟩,⟨Z1042,(R Z5198 u32 32),Z1042,Z1042⟩,⟨Z1841,Z6833,Z1841,Z1841⟩,⟨(R u56 Z2857 56),(R Z7623 u54 54),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z346,(R Z4383 u32 32),Z346,Z346⟩,⟨(R u56 (R u22 Z1205 22) 56),Z5553,(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨(R u112 Z2084 112),Z6964,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u45 Z3119 45),(R Z7823 u54 54),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4762 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1365,(R Z6066 u94 94),Z1365,Z1365⟩,⟨(R u45 Z2307 45),(R Z7140 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3386⟩,⟨⟨(R u22 Z894 22),Z4973,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1597 u32 32),(R Z6594 u94 94),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u49 Z2588 49),(R Z7453 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25680 ok25680)
