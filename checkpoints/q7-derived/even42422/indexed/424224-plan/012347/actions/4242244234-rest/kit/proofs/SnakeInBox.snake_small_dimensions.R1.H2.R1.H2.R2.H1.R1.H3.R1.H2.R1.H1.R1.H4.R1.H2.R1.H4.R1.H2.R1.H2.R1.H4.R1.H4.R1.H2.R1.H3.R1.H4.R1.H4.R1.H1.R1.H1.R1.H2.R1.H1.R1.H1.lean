import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28665 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 209257) (lf 17623358165052) (lf 3589)) (node (lf 23802500775) (lf 28508203086) (lf 23802500775) (lf 23802500775)) (node (lf 8177645701663940) (lf 14043769247802) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32823885) (lf 16785836374024) (lf 32823885) (lf 32823885))) (node (node (lf 73355) (lf 52528712) (lf 73355) (lf 73355)) (node (lf 32797451428) (lf 7895338547451928) (lf 32797451428) (lf 32797451428)) (node (lf 30119664844) (lf 28364553770) (lf 30119664844) (lf 30119664844)) (node (lf 13096848487663700) (lf 8174203796737060) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 6564361) (lf 14595423774792) (lf 6564361) (lf 6564361)) (node (lf 33738815147) (lf 13765131145246) (lf 33738815147) (lf 33738815147)) (node (lf 56988313) (lf 14523744937002) (lf 56988313) (lf 56988313)) (node (lf 17347441249) (lf 8315766188303398) (lf 17347441249) (lf 17347441249))) (node (node (lf 31050256007) (lf 54041640) (lf 31050256007) (lf 31050256007)) (node (lf 25954185905) (lf 7893829671742510) (lf 25954185905) (lf 25954185905)) (node (lf 30724709) (lf 15972903735376) (lf 30724709) (lf 30724709)) (node (lf 214327) (lf 7331017421516848) (lf 214327) (lf 214327)))) (node (node (node (lf 99987) (lf 205173) (lf 8319482677219408) (lf 99987)) (node (lf 25681546895) (lf 66123888) (lf 25681546895) (lf 25681546895)) (node (lf 10891859525) (lf 13769698218048) (lf 10891859525) (lf 10891859525)) (node (lf 6597218146260130862) (lf 9023435338471432) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 27829018251) (lf 83576) (lf 27829018251) (lf 27829018251)) (node (lf 5588619561984085014) (lf 17337741795352) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128983214411523092) (lf 15346492262414) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16271069753) (lf 6697147352768548) (lf 16271069753) (lf 16271069753))) (node (node (lf 79387) (lf 17345813477460) (lf 79387) (lf 79387)) (node (lf 8740697647) (lf 17338547105822) (lf 8740697647) (lf 8740697647)) (node (lf 108187) (lf 17620550615082) (lf 108187) (lf 108187)) (node (lf 67500256) (lf 8389845784776742) (lf 67500256) (lf 67500256))) (node (node (lf 14103629321) (lf 45674542) (lf 14103629321) (lf 14103629321)) (node (lf 11428729413) (lf 13767282298926) (lf 11428729413) (lf 11428729413)) (node (lf 64342725) (lf 8313700577454088) (lf 64342725) (lf 64342725)) (node (lf 200005) (lf 8389847126954032) (lf 200005) (lf 200005)))) (node (node (node (lf 43330181) (lf 217469) (lf 43330181) (lf 43330181)) (node (lf 29647401) (lf 13214557425688) (lf 29647401) (lf 29647401)) (node (lf 10892381711) (lf 14595405686856) (lf 10892381711) (lf 10892381711)) (node (lf 17343766097) (lf 8315213211259918) (lf 17343766097) (lf 17343766097))) (node (node (lf 76309) (lf 26222821416) (lf 76309) (lf 76309)) (node (lf 94777) (lf 6415534129699870) (lf 94777) (lf 94777)) (node (lf 6165082517612825622) (lf 14523743364132) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65922747) (lf 14315683870756) (lf 65922747) (lf 65922747))) (node (node (lf 25677346447) (lf 24467500056) (lf 25677346447) (lf 25677346447)) (node (lf 17062194719) (lf 24997557288) (lf 17062194719) (lf 17062194719)) (node (lf 114383) (lf 16385212734514) (lf 114383) (lf 114383)) (node (lf 198921) (lf 12667216490538) (lf 198921) (lf 198921))) (node (node (lf 12805221467274) (lf 27429214266) (lf 12805221467274) (lf 12805221467274)) (node (lf 27038279) (lf 17340694589486) (lf 27038279) (lf 27038279)) (node (lf 16270021221) (lf 11425702497288) (lf 16270021221) (lf 16270021221)) (node (lf 215375) (lf 14318368225336) (lf 215375) (lf 215375)))) (node (node (node (lf 43855495) (lf 83496) (lf 43855495) (lf 43855495)) (node (lf 63794867) (lf 7471614250740760) (lf 63794867) (lf 63794867)) (node (lf 107089) (lf 15421648453716) (lf 107089) (lf 107089)) (node (lf 6633810030940430384) (lf 6204151675507732) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 77335) (lf 26220231734) (lf 77335) (lf 77335)) (node (lf 48590489) (lf 7049677465744414) (lf 48590489) (lf 48590489)) (node (lf 111193) (lf 17622159654948) (lf 111193) (lf 111193)) (node (lf 34426189044) (lf 8389845516341284) (lf 34426189044) (lf 34426189044))) (node (node (lf 84643) (lf 25811255326) (lf 84643) (lf 84643)) (node (lf 13219823967390) (lf 28483561512) (lf 13219823967390) (lf 13219823967390)) (node (lf 120549) (lf 29985120316) (lf 120549) (lf 120549)) (node (lf 198949) (lf 8316591358901290) (lf 198949) (lf 198949))) (node (node (lf 20630354288676) (lf 50396224) (lf 20630354288676) (lf 20630354288676)) (node (lf 14116229701) (lf 24460714038) (lf 14116229701) (lf 14116229701)) (node (lf 28628555) (lf 6486037360566280) (lf 28628555) (lf 28628555)) (node (lf 212315) (lf 8601229312710712) (lf 212315) (lf 212315))))) (node (node (node (node (lf 69253) (lf 203119) (lf 17624163474492) (lf 69253)) (node (lf 25682075303) (lf 33876932686) (lf 25682075303) (lf 25682075303)) (node (lf 8177645701663880) (lf 14593522968634) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17349179197644) (lf 8175849306094600) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 40705675) (lf 54085198) (lf 40705675) (lf 40705675)) (node (lf 93751) (lf 14039207417880) (lf 93751) (lf 93751)) (node (lf 43603) (lf 15348101308424) (lf 43603) (lf 43603)) (node (lf 66448101) (lf 6274522567693348) (lf 66448101) (lf 66448101))) (node (node (lf 5047131659050690568) (lf 17344202864712) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17205419664554) (lf 14040009054238) (lf 17205419664554) (lf 17205419664554)) (node (lf 47643) (lf 29975148586) (lf 47643) (lf 47643)) (node (lf 17347428929) (lf 8316178505166886) (lf 17347428929) (lf 17347428929))) (node (node (lf 15828877395078) (lf 61480) (lf 15828877395078) (lf 15828877395078)) (node (lf 25953923248) (lf 7894104549651502) (lf 25953923248) (lf 25953923248)) (node (lf 28625477) (lf 16799283079276) (lf 28625477) (lf 28625477)) (node (lf 207161) (lf 13492657616944) (lf 207161) (lf 207161)))) (node (node (node (lf 9703941) (lf 213369) (lf 9023445002147920) (lf 9703941)) (node (lf 8386960926004390) (lf 66124924) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 11688643994620996) (lf 15418964099136) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 32139496622) (lf 6203738553337870) (lf 32139496622) (lf 32139496622))) (node (node (lf 27829026447) (lf 66123843) (lf 27829026447) (lf 27829026447)) (node (lf 25684176535) (lf 11978407432222) (lf 25684176535) (lf 25684176535)) (node (lf 14872050501780) (lf 14524542906382) (lf 14872050501780) (lf 14872050501780)) (node (lf 6777925770117427256) (lf 8385997225615396) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 79499) (lf 30115950688) (lf 79499) (lf 79499)) (node (lf 17062723127) (lf 13767268129832) (lf 17062723127) (lf 17062723127)) (node (lf 17209720673434) (lf 29976721456) (lf 17209720673434) (lf 17209720673434)) (node (lf 197891) (lf 6697148158074922) (lf 197891) (lf 197891))) (node (node (lf 7661177353) (lf 25817546806) (lf 7661177353) (lf 7661177353)) (node (lf 5840189336935760900) (lf 14042160207918) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27577895) (lf 6485212726839304) (lf 27577895) (lf 27577895)) (node (lf 209221) (lf 9023440707180592) (lf 209221) (lf 209221)))) (node (node (node (lf 3936775) (lf 211867) (lf 3936775) (lf 3936775)) (node (lf 50422446) (lf 14588952203288) (lf 50422446) (lf 50422446)) (node (lf 6020685853485732934) (lf 17344184250440) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195230801) (lf 8175437794537486) (lf 15195230801) (lf 15195230801))) (node (node (lf 18977855382532) (lf 51175464) (lf 18977855382532) (lf 18977855382532)) (node (lf 7664849433) (lf 7893277768440862) (lf 7664849433) (lf 7664849433)) (node (lf 126681) (lf 29973575716) (lf 126681) (lf 126681)) (node (lf 17346914925) (lf 16789594470436) (lf 17346914925) (lf 17346914925))) (node (node (lf 15281266963598) (lf 27420301336) (lf 15281266963598) (lf 15281266963598)) (node (lf 25954186935) (lf 25801293864) (lf 25954186935) (lf 25954186935)) (node (lf 6345578553394901072) (lf 14525359225912) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 198933) (lf 8597654020845610) (lf 198933) (lf 198933))) (node (node (lf 8245948290253962) (lf 48816186) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 60658375) (lf 7894105623393334) (lf 60658375) (lf 60658375)) (node (lf 16267907625) (lf 8314937528044552) (lf 16267907625) (lf 16267907625)) (node (lf 212309) (lf 16792278825016) (lf 212309) (lf 212309)))) (node (node (node (lf 9808654857) (lf 51207214) (lf 9808654857) (lf 9808654857)) (node (lf 8527424342803602) (lf 6768201681630232) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393801) (lf 28487250004) (lf 13040393801) (lf 13040393801)) (node (lf 64875251) (lf 12664263700500) (lf 64875251) (lf 64875251))) (node (node (lf 40185491) (lf 14044994508858) (lf 40185491) (lf 40185491)) (node (lf 95803) (lf 7894102402167838) (lf 95803) (lf 95803)) (node (lf 23374361) (lf 15349182918694) (lf 23374361) (lf 23374361)) (node (lf 17347436095) (lf 9023439096567844) (lf 17347436095) (lf 17347436095))) (node (node (lf 84517) (lf 28495620126) (lf 84517) (lf 84517)) (node (lf 8740698681) (lf 30096277544) (lf 8740698681) (lf 8740698681)) (node (lf 120551) (lf 31733897276) (lf 120551) (lf 120551)) (node (lf 208165) (lf 9021515756511274) (lf 208165) (lf 208165))) (node (node (lf 14911036971) (lf 30117249096) (lf 14911036971) (lf 14911036971)) (node (lf 5911824443228325896) (lf 7472306008916026) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65919723) (lf 8315624722817032) (lf 65919723) (lf 65919723)) (node (lf 213345) (lf 16243326221372) (lf 213345) (lf 213345))))) (node (node (node (node (lf 99973) (lf 213361) (lf 8177093504442430) (lf 99973)) (node (lf 32128197295) (lf 55636052) (lf 32128197295) (lf 32128197295)) (node (lf 28088907) (lf 15418158792762) (lf 28088907) (lf 28088907)) (node (lf 17349179197644) (lf 8317823746088968) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 105099) (lf 55674452) (lf 105099) (lf 105099)) (node (lf 7664848407) (lf 14588959565848) (lf 7664848407) (lf 7664848407)) (node (lf 124627) (lf 15349980363784) (lf 124627) (lf 124627)) (node (lf 31780407) (lf 7330053738222628) (lf 31780407) (lf 31780407))) (node (node (lf 24870464137) (lf 27431592012) (lf 24870464137) (lf 24870464137)) (node (lf 8809174868251802) (lf 14177448008734) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 63051) (lf 14527771484202) (lf 63051) (lf 63051)) (node (lf 17346912865) (lf 16377544472614) (lf 17346912865) (lf 17346912865))) (node (node (lf 7661178405) (lf 25010140206) (lf 7661178405) (lf 7661178405)) (node (lf 34410426544) (lf 13217522810926) (lf 34410426544) (lf 34410426544)) (node (lf 26511909) (lf 17624188387438) (lf 26511909) (lf 26511909)) (node (lf 203071) (lf 16378886649904) (lf 203071) (lf 203071)))) (node (node (node (lf 18106885) (lf 219513) (lf 9023448223373416) (lf 18106885)) (node (lf 8386960790473870) (lf 7469964983286808) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 54893259) (lf 25802891328) (lf 54893259) (lf 54893259)) (node (lf 16455422287022) (lf 8174063404992526) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 14179607584394) (lf 99966) (lf 14179607584394) (lf 14179607584394)) (node (lf 25683650215) (lf 14039999598622) (lf 25683650215) (lf 25683650215)) (node (lf 48729) (lf 16385203297294) (lf 48729) (lf 48729)) (node (lf 128635) (lf 12666411184164) (lf 128635) (lf 128635))) (node (node (lf 49102491) (lf 33874049136) (lf 49102491) (lf 49102491)) (node (lf 8471211567) (lf 13218583964712) (lf 8471211567) (lf 8471211567)) (node (lf 24422989) (lf 15972895346736) (lf 24422989) (lf 24422989)) (node (lf 205711) (lf 8385998030921770) (lf 205711) (lf 205711))) (node (node (lf 14107828777) (lf 28501911606) (lf 14107828777) (lf 14107828777)) (node (lf 30791801541) (lf 14591912355886) (lf 30791801541) (lf 30791801541)) (node (lf 61198023) (lf 8174062599686152) (lf 61198023) (lf 61198023)) (node (lf 214345) (lf 8316180115779634) (lf 214345) (lf 214345)))) (node (node (node (lf 18632199) (lf 219519) (lf 18632199) (lf 18632199)) (node (lf 98481) (lf 17337741758488) (lf 98481) (lf 98481)) (node (lf 6020685853350202382) (lf 15420574711884) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17343763025) (lf 17611278546958) (lf 17343763025) (lf 17343763025))) (node (node (lf 40184453) (lf 15419380908078) (lf 40184453) (lf 40184453)) (node (lf 16257413673) (lf 6556821374921758) (lf 16257413673) (lf 16257413673)) (node (lf 108183) (lf 15352403632164) (lf 108183) (lf 108183)) (node (lf 6849983639570143324) (lf 8316590553594916) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 25443865) (lf 39903256) (lf 25443865) (lf 25443865)) (node (lf 25954184863) (lf 26875039784) (lf 25954184863) (lf 25954184863)) (node (lf 34418834648) (lf 16246164740152) (lf 34418834648) (lf 34418834648)) (node (lf 213273) (lf 14316489177130) (lf 213273) (lf 213273))) (node (node (lf 16012837) (lf 26893914176) (lf 16012837) (lf 16012837)) (node (lf 8106588688450694) (lf 13768356040758) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31333140680) (lf 6485625043702792) (lf 31333140680) (lf 31333140680)) (node (lf 221525) (lf 8176268065409080) (lf 221525) (lf 221525)))) (node (node (node (lf 27017941639) (lf 48842298) (lf 27017941639) (lf 27017941639)) (node (lf 47008405) (lf 7894101596861464) (lf 47008405) (lf 47008405)) (node (lf 15187876425) (lf 30097858656) (lf 15187876425) (lf 15187876425)) (node (lf 8813030826419378) (lf 8319474624155668) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 41758355) (lf 13770118172736) (lf 41758355) (lf 41758355)) (node (lf 8202774043) (lf 7050089782607902) (lf 8202774043) (lf 8202774043)) (node (lf 31765065) (lf 14527770435622) (lf 31765065) (lf 31765065)) (node (lf 6886012573489609790) (lf 6696735304340518) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 85543) (lf 33864349726) (lf 85543) (lf 85543)) (node (lf 17071665) (lf 33855430696) (lf 17071665) (lf 17071665)) (node (lf 124651) (lf 34415116348) (lf 124651) (lf 124651)) (node (lf 207143) (lf 8390121199556650) (lf 207143) (lf 207143))) (node (node (lf 6319525391) (lf 52493384) (lf 6319525391) (lf 6319525391)) (node (lf 31325523593) (lf 8879680902955066) (lf 31325523593) (lf 31325523593)) (node (lf 62772939) (lf 12662653087752) (lf 62772939) (lf 62772939)) (node (lf 197987) (lf 17618526308412) (lf 197987) (lf 197987))))) (node (node (node (node (lf 99975) (lf 219505) (lf 8319481066606660) (lf 99975)) (node (lf 32123999911) (lf 58781792) (lf 32123999911) (lf 32123999911)) (node (lf 53843595) (lf 24997584954) (lf 53843595) (lf 53843595)) (node (lf 17075330639) (lf 8319473013542920) (lf 17075330639) (lf 17075330639))) (node (node (lf 10615537167) (lf 58820192) (lf 10615537167) (lf 10615537167)) (node (lf 15988452903) (lf 15413595389976) (lf 15988452903) (lf 15988452903)) (node (lf 12504566293) (lf 15972884860936) (lf 12504566293) (lf 12504566293)) (node (lf 33215335606) (lf 8596691142857764) (lf 33215335606) (lf 33215335606))) (node (node (lf 14863981684872) (lf 15420862808142) (lf 14863981684872) (lf 14863981684872)) (node (lf 32801341) (lf 15414398599198) (lf 32801341) (lf 32801341)) (node (lf 128735) (lf 16247771682858) (lf 128735) (lf 128735)) (node (lf 17345864257) (lf 9020278269049894) (lf 17345864257) (lf 17345864257))) (node (node (lf 6587436553) (lf 27694505006) (lf 6587436553) (lf 6587436553)) (node (lf 101059) (lf 7472854154121262) (lf 101059) (lf 101059)) (node (lf 61196965) (lf 8172550771186696) (lf 61196965) (lf 61196965)) (node (lf 217409) (lf 8177091625394224) (lf 217409) (lf 217409)))) (node (node (node (lf 51712645) (lf 211325) (lf 9023998516062316) (lf 51712645)) (node (lf 29647407) (lf 10878111464472) (lf 29647407) (lf 29647407)) (node (lf 62235341) (lf 14045646198856) (lf 62235341) (lf 62235341)) (node (lf 15195757105) (lf 8314938333350926) (lf 15195757105) (lf 15195757105))) (node (node (lf 40708755) (lf 15419375140888) (lf 40708755) (lf 40708755)) (node (lf 8668436978558118) (lf 21235781662) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 42567) (lf 14522669618212) (lf 42567) (lf 42567)) (node (lf 33355323) (lf 8316178236731428) (lf 33355323) (lf 33355323))) (node (node (lf 78996) (lf 33874050172) (lf 78996) (lf 78996)) (node (lf 17062196783) (lf 24459111464) (lf 17062196783) (lf 17062196783)) (node (lf 48719) (lf 17620552187952) (lf 48719) (lf 48719)) (node (lf 215971) (lf 8175029235770410) (lf 215971) (lf 215971))) (node (node (lf 15490603) (lf 33870641206) (lf 15490603) (lf 15490603)) (node (lf 8036632260609156) (lf 15416548180014) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64868007) (lf 5992768952880136) (lf 64868007) (lf 64868007)) (node (lf 212301) (lf 8175854943239218) (lf 212301) (lf 212301)))) (node (node (node (lf 52236935) (lf 39880216) (lf 52236935) (lf 52236935)) (node (lf 10774259140674578) (lf 11977619430424) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 7825252091006094) (lf 17344721121356) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 6633810031209926704) (lf 9023436143777806) (lf 6633810031209926704) (lf 6633810031209926704))) (node (node (lf 55915157) (lf 13426115510326) (lf 55915157) (lf 55915157)) (node (lf 10985779033828392) (lf 12528180554782) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 126663) (lf 16247770109988) (lf 126663) (lf 126663)) (node (lf 6849983638762731580) (lf 8317827504185380) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 18979) (lf 41439262) (lf 18979) (lf 18979)) (node (lf 25684696735) (lf 15420568410152) (lf 25684696735) (lf 25684696735)) (node (lf 58983) (lf 17622164897848) (lf 58983) (lf 58983)) (node (lf 210207) (lf 16790399776810) (lf 210207) (lf 210207))) (node (node (lf 28598821) (lf 30115151936) (lf 28598821) (lf 28598821)) (node (lf 9816541705) (lf 14592989767734) (lf 9816541705) (lf 9816541705)) (node (lf 61197512) (lf 7330049980126216) (lf 61197512) (lf 61197512)) (node (lf 217431) (lf 8319479455993912) (lf 217431) (lf 217431)))) (node (node (node (lf 26879528068) (lf 50415168) (lf 26879528068) (lf 26879528068)) (node (lf 64320165) (lf 7472851201331224) (lf 64320165) (lf 64320165)) (node (lf 30253883085) (lf 33855434864) (lf 30253883085) (lf 30253883085)) (node (lf 16807945813) (lf 6485353923890212) (lf 16807945813) (lf 16807945813))) (node (node (lf 48049799) (lf 17343120734272) (lf 48049799) (lf 48049799)) (node (lf 5660817893911712794) (lf 13215375327262) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 56994505) (lf 16385209588774) (lf 56994505) (lf 56994505)) (node (lf 17347443313) (lf 12116923801638) (lf 17347443313) (lf 17347443313))) (node (node (lf 5299825683971458054) (lf 48788520) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33849917) (lf 33855961128) (lf 33849917) (lf 33849917)) (node (lf 100003) (lf 16247776925758) (lf 100003) (lf 100003)) (node (lf 216367) (lf 12255704933424) (lf 216367) (lf 216367))) (node (node (lf 14910508559) (lf 53534796) (lf 14910508559) (lf 14910508559)) (node (lf 31329723081) (lf 13768889241658) (lf 31329723081) (lf 31329723081)) (node (lf 121453) (lf 13074970474504) (lf 121453) (lf 121453)) (node (lf 201065) (lf 17620136927292) (lf 201065) (lf 201065)))))) (node (node (node (node (node (lf 5637) (lf 200045) (lf 16386939738172) (lf 5637)) (node (lf 25682075307) (lf 30118821966) (lf 25682075307) (lf 25682075307)) (node (lf 7614145052117128) (lf 14043770820666) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6561611630829422668) (lf 17610473240584) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 79499) (lf 53560908) (lf 79499) (lf 79499)) (node (lf 32797451412) (lf 14039203747864) (lf 32797451412) (lf 32797451412)) (node (lf 30119664840) (lf 15346490689544) (lf 30119664840) (lf 30119664840)) (node (lf 13097123365570644) (lf 8314941286140964) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 14955029) (lf 15420057501768) (lf 14955029) (lf 14955029)) (node (lf 25145726619) (lf 13765133242398) (lf 25145726619) (lf 25145726619)) (node (lf 48733) (lf 14524550246442) (lf 48733) (lf 48733)) (node (lf 17347441217) (lf 12666679619622) (lf 17347441217) (lf 17347441217))) (node (node (lf 31052353159) (lf 55617576) (lf 31052353159) (lf 31052353159)) (node (lf 34544647865) (lf 12530330135598) (lf 34544647865) (lf 34544647865)) (node (lf 27576901) (lf 16248990390376) (lf 27576901) (lf 27576901)) (node (lf 220471) (lf 8175442357940272) (lf 220471) (lf 220471)))) (node (node (node (lf 6836920372497540) (lf 207221) (lf 8389851421921360) (lf 6836920372497540)) (node (lf 32128196263) (lf 64624) (lf 32128196263) (lf 32128196263)) (node (lf 14649955909) (lf 14182011411520) (lf 14649955909) (lf 14649955909)) (node (lf 6597710727469374510) (lf 9023985094289416) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 23529856647) (lf 61507) (lf 23529856647) (lf 23529856647)) (node (lf 25684176563) (lf 20434182168) (lf 25684176563) (lf 25684176563)) (node (lf 6128982939130169364) (lf 15346760698894) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 17345860153) (lf 7330466055086116) (lf 17345860153) (lf 17345860153))) (node (node (lf 15482395) (lf 28505341012) (lf 15482395) (lf 15482395)) (node (lf 8740697631) (lf 12530312829992) (lf 8740697631) (lf 8740697631)) (node (lf 128715) (lf 17622161227818) (lf 128715) (lf 128715)) (node (lf 67500224) (lf 6274935689863210) (lf 67500224) (lf 67500224))) (node (node (lf 7663276581) (lf 33868544046) (lf 7663276581) (lf 7663276581)) (node (lf 11428727301) (lf 7473129032030254) (lf 11428727301) (lf 11428727301)) (node (lf 64342693) (lf 5851894024521736) (lf 64342693) (lf 64342693)) (node (lf 202053) (lf 9023165829271600) (lf 202053) (lf 202053)))) (node (node (node (lf 51718789) (lf 219517) (lf 51718789) (lf 51718789)) (node (lf 29655601) (lf 13764315336728) (lf 29655601) (lf 29655601)) (node (lf 14919441935) (lf 15420035743816) (lf 14919441935) (lf 14919441935)) (node (lf 17343766065) (lf 12113702576142) (lf 17343766065) (lf 17343766065))) (node (node (lf 11415071251) (lf 26886311976) (lf 11415071251) (lf 11415071251)) (node (lf 8739122729) (lf 6556271619103774) (lf 8739122729) (lf 8739122729)) (node (lf 111315) (lf 14524548673572) (lf 111315) (lf 111315)) (node (lf 65918651) (lf 15964957603876) (lf 65918651) (lf 65918651))) (node (node (lf 25677344399) (lf 25004373016) (lf 25677344399) (lf 25677344399)) (node (lf 17062190623) (lf 13769684058152) (lf 17062190623) (lf 17062190623)) (node (lf 114335) (lf 24717850680) (lf 114335) (lf 114335)) (node (lf 206089) (lf 6697697913892906) (lf 206089) (lf 206089))) (node (node (lf 16105367754402) (lf 27697650746) (lf 16105367754402) (lf 16105367754402)) (node (lf 19172871) (lf 23386976302) (lf 19172871) (lf 19172871)) (node (lf 16270021193) (lf 6696456399899656) (lf 16270021193) (lf 16270021193)) (node (lf 216399) (lf 15967641958456) (lf 216399) (lf 216399)))) (node (node (node (lf 52252295) (lf 99880) (lf 52252295) (lf 52252295)) (node (lf 49112723) (lf 12527375248408) (lf 49112723) (lf 49112723)) (node (lf 10892384841) (lf 17345794859092) (lf 10892384841) (lf 10892384841)) (node (lf 32303731) (lf 6485626654315540) (lf 32303731) (lf 32303731))) (node (node (lf 8139287) (lf 13219146793018) (lf 8139287) (lf 8139287)) (node (lf 25952611993) (lf 7190414955148318) (lf 25952611993) (lf 25952611993)) (node (lf 25473621) (lf 14522670142502) (lf 25473621) (lf 25473621)) (node (lf 34426189036) (lf 9023164218658852) (lf 34426189036) (lf 34426189036))) (node (node (lf 85667) (lf 26885001246) (lf 85667) (lf 85667)) (node (lf 13219822918814) (lf 28485658664) (lf 13219822918814) (lf 13219822918814)) (node (lf 124645) (lf 31193878588) (lf 124645) (lf 124645)) (node (lf 199973) (lf 8386960103603242) (lf 199973) (lf 199973))) (node (node (lf 89647) (lf 27432884296) (lf 89647) (lf 89647)) (node (lf 14112033289) (lf 24460718134) (lf 14112033289) (lf 14112033289)) (node (lf 28628523) (lf 12112897269768) (lf 28628523) (lf 28628523)) (node (lf 218459) (lf 9023441780922424) (lf 218459) (lf 218459))))) (node (node (node (node (lf 71301) (lf 205711) (lf 17624968783932) (lf 71301)) (node (lf 23802498703) (lf 54066254) (lf 23802498703) (lf 23802498703)) (node (lf 8177645701662856) (lf 14593525065786) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33885115620) (lf 7331836686534664) (lf 33885115620) (lf 33885115620))) (node (node (lf 44899979) (lf 54041667) (lf 44899979) (lf 44899979)) (node (lf 8470687283) (lf 7473263518194712) (lf 8470687283) (lf 8470687283)) (node (lf 42563) (lf 15349175054344) (lf 42563) (lf 42563)) (node (lf 66448085) (lf 6485628801799204) (lf 66448085) (lf 66448085))) (node (node (lf 20574972553) (lf 26894728264) (lf 20574972553) (lf 20574972553)) (node (lf 17205419664538) (lf 14040011151390) (lf 17205419664538) (lf 17205419664538)) (node (lf 42571) (lf 14525355555882) (lf 42571) (lf 42571)) (node (lf 17346916977) (lf 14315952306214) (lf 17346916977) (lf 17346916977))) (node (node (lf 15829951136902) (lf 66123816) (lf 15829951136902) (lf 15829951136902)) (node (lf 17618139967664) (lf 12805209617454) (lf 17618139967664) (lf 17618139967664)) (node (lf 28625445) (lf 17623916806252) (lf 28625445) (lf 28625445)) (node (lf 212283) (lf 14317294483504) (lf 212283) (lf 212283)))) (node (node (node (lf 18092549) (lf 214393) (lf 9023994757965904) (lf 18092549)) (node (lf 8385998717799566) (lf 7047752515075096) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 11688645606021706) (lf 8881880731533376) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 16455422287022) (lf 6485213532145678) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 11978432910470) (lf 66160252) (lf 11978432910470) (lf 11978432910470)) (node (lf 33201943223) (lf 12528165343262) (lf 33201943223) (lf 33201943223)) (node (lf 16796599297172) (lf 15349176627214) (lf 16796599297172) (lf 16796599297172)) (node (lf 6777679273082794040) (lf 8597103459721252) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 95899) (lf 17347424090208) (lf 95899) (lf 95899)) (node (lf 8740691487) (lf 15416541862952) (lf 8740691487) (lf 8740691487)) (node (lf 25475669) (lf 15349990849584) (lf 25475669) (lf 25475669)) (node (lf 199555) (lf 7330466860392490) (lf 199555) (lf 199555))) (node (node (lf 14107824677) (lf 26891292726) (lf 14107824677) (lf 14107824677)) (node (lf 28642218693) (lf 7473266470984750) (lf 28642218693) (lf 28642218693)) (node (lf 29150759) (lf 11288263542792) (lf 29150759) (lf 29150759)) (node (lf 206151) (lf 9023578146135088) (lf 206151) (lf 206151)))) (node (node (node (lf 10228231) (lf 213375) (lf 10228231) (lf 10228231)) (node (lf 90798) (lf 15413589069848) (lf 90798) (lf 90798)) (node (lf 6020121941324106766) (lf 26876637256) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195230769) (lf 8316175283941390) (lf 15195230769) (lf 15195230769))) (node (node (lf 18977856170500) (lf 13426113413166) (lf 18977856170500) (lf 18977856170500)) (node (lf 16255315497) (lf 11978424736798) (lf 16255315497) (lf 16255315497)) (node (lf 111255) (lf 14525353983012) (lf 111255) (lf 111255)) (node (lf 17346914877) (lf 17614231336996) (lf 17346914877) (lf 17346914877))) (node (node (lf 15281266961550) (lf 27688737816) (lf 15281266961550) (lf 15281266961550)) (node (lf 25954186927) (lf 14045636759592) (lf 25954186927) (lf 25954186927)) (node (lf 34553049809) (lf 15349992946744) (lf 34553049809) (lf 34553049809)) (node (lf 205077) (lf 9019866489057322) (lf 205077) (lf 205077))) (node (node (lf 12867109) (lf 48820282) (lf 12867109) (lf 12867109)) (node (lf 52792967) (lf 12806283359286) (lf 52792967) (lf 52792967)) (node (lf 6489413298765219880) (lf 8385306272746504) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 214357) (lf 17616915691576) (lf 214357) (lf 214357)))) (node (node (node (lf 9291426234108932) (lf 47793718) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 48588453) (lf 7049676660438040) (lf 48588453) (lf 48588453)) (node (lf 15187877449) (lf 17345795389524) (lf 15187877449) (lf 15187877449)) (node (lf 65923827) (lf 8316176089247764) (lf 65923827) (lf 65923827))) (node (node (lf 41759383) (lf 15419384053818) (lf 41759383) (lf 41759383)) (node (lf 8471737907) (lf 12803058463774) (lf 8471737907) (lf 8471737907)) (node (lf 25473609) (lf 28363487270) (lf 25473609) (lf 25473609)) (node (lf 6886012574028586078) (lf 6204154091426854) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 10766853) (lf 30106239006) (lf 10766853) (lf 10766853)) (node (lf 17071677) (lf 17347405463592) (lf 17071677) (lf 17071677)) (node (lf 124647) (lf 32002333756) (lf 124647) (lf 124647)) (node (lf 197927) (lf 8319477576945706) (lf 197927) (lf 197927))) (node (node (lf 6589009423) (lf 52486216) (lf 6589009423) (lf 6589009423)) (node (lf 5912387943877872648) (lf 7894518477127738) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62248651) (lf 12250336224264) (lf 62248651) (lf 62248651)) (node (lf 217441) (lf 16380765699132) (lf 217441) (lf 217441))))) (node (node (node (node (lf 71303) (lf 215409) (lf 8319480261300286) (lf 71303)) (node (lf 32124526223) (lf 33878505556) (lf 32124526223) (lf 32124526223)) (node (lf 20223499) (lf 8881879926227002) (lf 20223499) (lf 20223499)) (node (lf 33885112524) (lf 8388192490790920) (lf 33885112524) (lf 33885112524))) (node (node (lf 105093) (lf 58769443) (lf 105093) (lf 105093)) (node (lf 15986880039) (lf 14588961663000) (lf 15986880039) (lf 15986880039)) (node (lf 108179) (lf 14311926571016) (lf 108179) (lf 108179)) (node (lf 33353271) (lf 8174478674646052) (lf 33353271) (lf 33353271))) (node (node (lf 29173822101) (lf 27431596108) (lf 29173822101) (lf 29173822101)) (node (lf 17070651) (lf 14177451678750) (lf 17070651) (lf 17070651)) (node (lf 38427) (lf 15352405205034) (lf 38427) (lf 38427)) (node (lf 17346912833) (lf 17614499772454) (lf 17346912833) (lf 17346912833))) (node (node (lf 5513169417) (lf 25815449646) (lf 5513169417) (lf 5513169417)) (node (lf 35395) (lf 13217524908078) (lf 35395) (lf 35395)) (node (lf 62247653) (lf 5780013451320328) (lf 62247653) (lf 62247653)) (node (lf 209815) (lf 16791205083184) (lf 209815) (lf 209815)))) (node (node (node (lf 70277) (lf 221561) (lf 9023585662327912) (lf 70277)) (node (lf 90673) (lf 7892177451498520) (lf 90673) (lf 90673)) (node (lf 31863445189) (lf 17343110508608) (lf 31863445189) (lf 31863445189)) (node (lf 15195757161) (lf 8314800894396430) (lf 15195757161) (lf 15195757161))) (node (node (lf 14179607584390) (lf 13423691717656) (lf 14179607584390) (lf 14179607584390)) (node (lf 25683650199) (lf 14177439076382) (lf 25683650199) (lf 25683650199)) (node (lf 45639) (lf 14522665423892) (lf 45639) (lf 45639)) (node (lf 33356411) (lf 6697697108586532) (lf 33356411) (lf 33356411))) (node (node (lf 49100435) (lf 51182704) (lf 49100435) (lf 49100435)) (node (lf 8471211551) (lf 13768341875752) (lf 8471211551) (lf 8471211551)) (node (lf 32815701) (lf 16246162642992) (lf 32815701) (lf 32815701)) (node (lf 206083) (lf 8597104265027626) (lf 206083) (lf 206083))) (node (node (lf 14105727497) (lf 30112530486) (lf 14105727497) (lf 14105727497)) (node (lf 8036632798268098) (lf 14591914453038) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61197991) (lf 8314800089090056) (lf 61197991) (lf 61197991)) (node (lf 216393) (lf 15966836652082) (lf 216393) (lf 216393)))) (node (node (node (lf 37556871) (lf 221567) (lf 37556871) (lf 37556871)) (node (lf 91699) (lf 20434145304) (lf 91699) (lf 91699)) (node (lf 28105873039) (lf 8881882342146124) (lf 28105873039) (lf 28105873039)) (node (lf 17343762993) (lf 8319473818849294) (lf 17343762993) (lf 17343762993))) (node (node (lf 78485) (lf 23396671534) (lf 78485) (lf 78485)) (node (lf 16257413657) (lf 6767927609027614) (lf 16257413657) (lf 16257413657)) (node (lf 114375) (lf 15971281588260) (lf 114375) (lf 114375)) (node (lf 6849983639570143292) (lf 8386959298296868) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 25461279) (lf 39907352) (lf 25461279) (lf 25461279)) (node (lf 25954180767) (lf 17344184225832) (lf 25954180767) (lf 25954180767)) (node (lf 34418834640) (lf 16383603694648) (lf 34418834640) (lf 34418834640)) (node (lf 214297) (lf 15965762910250) (lf 214297) (lf 214297))) (node (node (lf 28595749) (lf 27430787136) (lf 28595749) (lf 28595749)) (node (lf 102985) (lf 7895342573983798) (lf 102985) (lf 102985)) (node (lf 61197540) (lf 11700580406280) (lf 61197540) (lf 61197540)) (node (lf 210263) (lf 8317005554812984) (lf 210263) (lf 210263)))) (node (node (node (lf 27017941637) (lf 48793146) (lf 27017941637) (lf 27017941637)) (node (lf 64317093) (lf 12802253157400) (lf 64317093) (lf 64317093)) (node (lf 15192072781) (lf 17347405475936) (lf 15192072781) (lf 15192072781)) (node (lf 125557) (lf 9023436949084180) (lf 125557) (lf 125557))) (node (node (lf 48049811) (lf 15419385626688) (lf 48049811) (lf 48049811)) (node (lf 8471209515) (lf 7190827272011806) (lf 8471209515) (lf 8471209515)) (node (lf 23368217) (lf 15972892725286) (lf 23368217) (lf 23368217)) (node (lf 6885977045520137278) (lf 8174478943081510) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 7394316839) (lf 41483294) (lf 7394316839) (lf 7394316839)) (node (lf 17070649) (lf 33087528) (lf 17070649) (lf 17070649)) (node (lf 120515) (lf 34393341500) (lf 120515) (lf 120515)) (node (lf 208167) (lf 8601227433662506) (lf 208167) (lf 208167))) (node (node (lf 14910510631) (lf 27702369356) (lf 14910510631) (lf 14910510631)) (node (lf 31327621829) (lf 13219137093690) (lf 31327621829) (lf 31327621829)) (node (lf 62772907) (lf 7331012052807688) (lf 62772907) (lf 62772907)) (node (lf 200035) (lf 15970863194172) (lf 200035) (lf 200035))))) (node (node (node (node (lf 75403) (lf 212339) (lf 8600956045414468) (lf 75403)) (node (lf 25681548943) (lf 33881651296) (lf 25681548943) (lf 25681548943)) (node (lf 61710027) (lf 17342305202234) (lf 61710027) (lf 61710027)) (node (lf 17075330607) (lf 8389841758244872) (lf 17075330607) (lf 17075330607))) (node (node (lf 9502945590383622) (lf 83568) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 5586648824694721558) (lf 8881875362824216) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 15725791765) (lf 16385201724424) (lf 15725791765) (lf 15725791765)) (node (lf 16271594041) (lf 9018903611069476) (lf 16271594041) (lf 16271594041))) (node (node (lf 14868143221908) (lf 15421668114516) (lf 14868143221908) (lf 14868143221908)) (node (lf 21732014455354) (lf 15414400696350) (lf 21732014455354) (lf 21732014455354)) (node (lf 114331) (lf 16383600024618) (lf 114331) (lf 114331)) (node (lf 17345856065) (lf 8177090283216934) (lf 17345856065) (lf 17345856065))) (node (node (lf 14105727527) (lf 28499814446) (lf 14105727527) (lf 14105727527)) (node (lf 102083) (lf 13767278628910) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 5991532002289672) (lf 64346853) (lf 64346853)) (node (lf 220481) (lf 8317829114798128) (lf 220481) (lf 220481)))) (node (node (node (lf 76421) (lf 212349) (lf 9023998784497774) (lf 76421)) (node (lf 8737021481) (lf 11977602125848) (lf 8737021481) (lf 8737021481)) (node (lf 62233285) (lf 14045648296008) (lf 62233285) (lf 62233285)) (node (lf 17343766121) (lf 6204150870201358) (lf 17343766121) (lf 17343766121))) (node (node (lf 47000211) (lf 26212360216) (lf 47000211) (lf 47000211)) (node (lf 8668436978558102) (lf 21237878814) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 60999) (lf 15347303339044) (lf 60999) (lf 60999)) (node (lf 66451187) (lf 8386546981433380) (lf 66451187) (lf 66451187))) (node (node (lf 81439) (lf 21246262296) (lf 81439) (lf 81439)) (node (lf 17062196767) (lf 24460684328) (lf 17062196767) (lf 17062196767)) (node (lf 65119) (lf 17622162800688) (lf 65119) (lf 65119)) (node (lf 218023) (lf 8315766725174314) (lf 218023) (lf 218023))) (node (node (lf 5372024291182003210) (lf 47774774) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8036632797480068) (lf 15416549752878) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60657319) (lf 6203875186985992) (lf 60657319) (lf 60657319)) (node (lf 216397) (lf 8316592432643122) (lf 216397) (lf 216397)))) (node (node (node (lf 39657095) (lf 51195928) (lf 39657095) (lf 39657095)) (node (lf 10774259677545490) (lf 11977621527576) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 8389164252632206) (lf 27413508172) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 6633282059200667696) (lf 5992633124538388) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 76421) (lf 14594749278262) (lf 76421) (lf 76421)) (node (lf 10985779033828376) (lf 12528182651934) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 102039) (lf 16383598451748) (lf 102039) (lf 102039)) (node (lf 34560407277) (lf 8599302482993188) (lf 34560407277) (lf 34560407277))) (node (node (lf 20003) (lf 23395327006) (lf 20003) (lf 20003)) (node (lf 25683648159) (lf 27409815592) (lf 25683648159) (lf 25683648159)) (node (lf 58987) (lf 25523158076) (lf 58987) (lf 58987)) (node (lf 215327) (lf 17615036643370) (lf 215327) (lf 215327))) (node (node (lf 28604977) (lf 50389056) (lf 28604977) (lf 28604977)) (node (lf 14112034313) (lf 15417619824694) (lf 14112034313) (lf 14112034313)) (node (lf 61196488) (lf 8174474916549640) (lf 61196488) (lf 61196488)) (node (lf 218455) (lf 8600954434801720) (lf 218455) (lf 218455)))) (node (node (node (lf 26883461766) (lf 50366016) (lf 26883461766) (lf 26883461766)) (node (lf 64320149) (lf 13764325838872) (lf 64320149) (lf 64320149)) (node (lf 30253883081) (lf 33091696) (lf 30253883081) (lf 30253883081)) (node (lf 16808995413) (lf 11429460593700) (lf 16808995413) (lf 16808995413))) (node (node (lf 6414433838244998) (lf 17343530989632) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25684698795) (lf 13215378997278) (lf 25684698795) (lf 25684698795)) (node (lf 56994457) (lf 17622160179238) (lf 56994457) (lf 56994457)) (node (lf 17347443297) (lf 8174891259944998) (lf 17347443297) (lf 17347443297))) (node (node (lf 5299825684776764422) (lf 50364456) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17068593) (lf 6556823522405422) (lf 17068593) (lf 17068593)) (node (lf 8530729332999330) (lf 16385215880254) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 198961) (lf 8315767530480688) (lf 198961) (lf 198961))) (node (node (lf 5444222897855681550) (lf 53538892) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 29180138121) (lf 13768891338810) (lf 29180138121) (lf 29180138121)) (node (lf 16806894157) (lf 14311925774344) (lf 16806894157) (lf 16806894157)) (node (lf 202089) (lf 16248963387452) (lf 202089) (lf 202089)))))) (node (node (node (node (node (lf 9735) (lf 197999) (lf 16799258171452) (lf 9735)) (node (lf 23802500751) (lf 54059086) (lf 23802500751) (lf 23802500751)) (node (lf 8177095005538440) (lf 7895480549809210) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34019333837) (lf 6909211901459464) (lf 34019333837) (lf 34019333837))) (node (node (lf 87691) (lf 53516355) (lf 87691) (lf 87691)) (node (lf 32795871380) (lf 14039205845016) (lf 32795871380) (lf 32795871380)) (node (lf 30119663816) (lf 15346759126024) (lf 30119663816) (lf 30119663816)) (node (lf 13097123769010260) (lf 8385310030842916) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 14955017) (lf 26894721096) (lf 14955017) (lf 14955017)) (node (lf 33737762475) (lf 8880226900676638) (lf 33737762475) (lf 33737762475)) (node (lf 47691) (lf 15349183967274) (lf 47691) (lf 47691)) (node (lf 17347437153) (lf 6697697377021990) (lf 17347437153) (lf 17347437153))) (node (node (lf 12530342511750) (lf 58769448) (lf 12530342511750) (lf 12530342511750)) (node (lf 34544647857) (lf 12530331708462) (lf 34544647857) (lf 34544647857)) (node (lf 27576869) (lf 16386432490600) (lf 27576869) (lf 27576869)) (node (lf 201017) (lf 8316179847344176) (lf 201017) (lf 201017)))) (node (node (node (lf 68101) (lf 203659) (lf 9023170124238928) (lf 68101)) (node (lf 32128196239) (lf 66123896) (lf 32128196239) (lf 32128196239)) (node (lf 14651005509) (lf 14182013508672) (lf 14651005509) (lf 14651005509)) (node (lf 32139746991) (lf 5851894829828110) (lf 32139746991) (lf 32139746991))) (node (node (lf 27824823943) (lf 99960) (lf 27824823943) (lf 27824823943)) (node (lf 24878343847) (lf 20434186264) (lf 24878343847) (lf 24878343847)) (node (lf 32939281045) (lf 14522663851022) (lf 32939281045) (lf 32939281045)) (node (lf 6777925770117435480) (lf 8174890991509540) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 81563) (lf 30107557984) (lf 81563) (lf 81563)) (node (lf 17062723131) (lf 12805191785512) (lf 17062723131) (lf 17062723131)) (node (lf 104091) (lf 15349185540144) (lf 104091) (lf 104091)) (node (lf 34560131264) (lf 6486041923969066) (lf 34560131264) (lf 34560131264))) (node (node (lf 6587435529) (lf 45677614) (lf 6587435529) (lf 6587435529)) (node (lf 5840188786643076100) (lf 14042158635054) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 60132005) (lf 5992631513925640) (lf 60132005) (lf 60132005)) (node (lf 204101) (lf 8390122004863024) (lf 204101) (lf 204101)))) (node (node (node (lf 51726981) (lf 221565) (lf 51726981) (lf 51726981)) (node (lf 15183667753) (lf 14039194292248) (lf 15183667753) (lf 15183667753)) (node (lf 14918915599) (lf 15420037840968) (lf 14918915599) (lf 14918915599)) (node (lf 15195742769) (lf 8174888038719502) (lf 15195742769) (lf 15195742769))) (node (node (lf 11415071237) (lf 26894700584) (lf 11415071237) (lf 11415071237)) (node (lf 8739122713) (lf 6767377853209630) (lf 8739122713) (lf 8739122713)) (node (lf 114393) (lf 15349182394404) (lf 114393) (lf 114393)) (node (lf 17351060346042) (lf 16239836559396) (lf 17351060346042) (lf 17351060346042))) (node (node (lf 15277104901262) (lf 25809682456) (lf 15277104901262) (lf 15277104901262)) (node (lf 5730834862954798110) (lf 14182002491432) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 115297) (lf 28368205880) (lf 115297) (lf 115297)) (node (lf 208137) (lf 8175441552633898) (lf 208137) (lf 208137))) (node (node (lf 16103756350602) (lf 28502960186) (lf 16103756350602) (lf 16103756350602)) (node (lf 5876288089845695494) (lf 6768205708162102) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 16270021161) (lf 7329775102217224) (lf 16270021161) (lf 16270021161)) (node (lf 218447) (lf 16242520913976) (lf 218447) (lf 218447)))) (node (node (node (lf 6977933276680327) (lf 45696558) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 63796915) (lf 12527377345560) (lf 63796915) (lf 63796915)) (node (lf 13040393805) (lf 28487245908) (lf 13040393805) (lf 13040393805)) (node (lf 30729779) (lf 11702191019028) (lf 30729779) (lf 30729779))) (node (node (lf 14430743) (lf 13426116558906) (lf 14430743) (lf 14430743)) (node (lf 50688665) (lf 7260783699850270) (lf 50688665) (lf 50688665)) (node (lf 23374409) (lf 15347303863334) (lf 23374409) (lf 23374409)) (node (lf 34022746348) (lf 8390120394250276) (lf 34022746348) (lf 34022746348))) (node (node (lf 87715) (lf 27421874206) (lf 87715) (lf 87715)) (node (lf 13150432353438) (lf 28487231528) (lf 13150432353438) (lf 13150432353438)) (node (lf 117443) (lf 31197024316) (lf 117443) (lf 117443)) (node (lf 204069) (lf 9020278805920810) (lf 204069) (lf 204069))) (node (node (lf 6589011495) (lf 27701320776) (lf 6589011495) (lf 6589011495)) (node (lf 14114132489) (lf 17341768857654) (lf 14114132489) (lf 14114132489)) (node (lf 29152811) (lf 7330462296989704) (lf 29152811) (lf 29152811)) (node (lf 207763) (lf 14319173532732) (lf 207763) (lf 207763))))) (node (node (node (node (lf 75397) (lf 209263) (lf 7331843934292030) (lf 75397)) (node (lf 32124526247) (lf 30120394836) (lf 32124526247) (lf 32124526247)) (node (lf 104011) (lf 14593526638650) (lf 104011) (lf 104011)) (node (lf 31871060172) (lf 8387367857063944) (lf 31871060172) (lf 31871060172))) (node (node (lf 44906123) (lf 54101582) (lf 44906123) (lf 44906123)) (node (lf 7664854567) (lf 8880638412233752) (lf 7664854567) (lf 7664854567)) (node (lf 109267) (lf 28355622920) (lf 109267) (lf 109267)) (node (lf 17350255036628) (lf 11704338502692) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 24870465173) (lf 14595952257100) (lf 24870465173) (lf 24870465173)) (node (lf 17205419660442) (lf 14040012724254) (lf 17205419660442) (lf 17205419660442)) (node (lf 63059) (lf 15349989276714) (lf 63059) (lf 63059)) (node (lf 17346916961) (lf 15965226039334) (lf 17346916961) (lf 17346916961))) (node (node (lf 8104935922943110) (lf 64552) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34410429624) (lf 7261198164197422) (lf 34410429624) (lf 34410429624)) (node (lf 30722629) (lf 17623919951980) (lf 30722629) (lf 30722629)) (node (lf 199997) (lf 15966568216624) (lf 199997) (lf 199997)))) (node (node (node (lf 9710085) (lf 215971) (lf 8390129521055848) (lf 9710085)) (node (lf 8386960926004366) (lf 7188490004479000) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 11688645605233732) (lf 15418965672000) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 32139484334) (lf 11289068849166) (lf 32139484334) (lf 32139484334))) (node (node (lf 14177456166022) (lf 83582) (lf 14177456166022) (lf 14177456166022)) (node (lf 24878337687) (lf 12803044298782) (lf 24878337687) (lf 24878337687)) (node (lf 8599858840176788) (lf 29967808526) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925770114281528) (lf 9019315927932964) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 41760403) (lf 30115953760) (lf 41760403) (lf 41760403)) (node (lf 17062723119) (lf 23386938408) (lf 17062723119) (lf 17062723119)) (node (lf 25475661) (lf 14527773057072) (lf 25475661) (lf 25475661)) (node (lf 201607) (lf 8174891796815914) (lf 201607) (lf 201607))) (node (node (lf 14103628297) (lf 27428165686) (lf 14103628297) (lf 14103628297)) (node (lf 30791799493) (lf 14179597589550) (lf 30791799493) (lf 30791799493)) (node (lf 62771943) (lf 6696318960945160) (lf 62771943) (lf 62771943)) (node (lf 211273) (lf 12668290232370) (lf 211273) (lf 211273)))) (node (node (node (lf 10231303) (lf 215423) (lf 10231303) (lf 10231303)) (node (lf 50422446) (lf 20430475288) (lf 50422446) (lf 50422446)) (node (lf 6020685853485732878) (lf 8880645391555660) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17343765041) (lf 14312731080718) (lf 17343765041) (lf 17343765041))) (node (node (lf 40184467) (lf 14591925725230) (lf 40184467) (lf 40184467)) (node (lf 16255315481) (lf 11978426833950) (lf 16255315481) (lf 16255315481)) (node (lf 108231) (lf 15349987703844) (lf 108231) (lf 108231)) (node (lf 17346910781) (lf 7331428127767588) (lf 17346910781) (lf 17346910781))) (node (node (lf 7824008685366414) (lf 28494047256) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25954186911) (lf 14595394670632) (lf 25954186911) (lf 25954186911)) (node (lf 17622443339984) (lf 15971286831160) (lf 17622443339984) (lf 17622443339984)) (node (lf 206101) (lf 13079533877290) (lf 206101) (lf 206101))) (node (node (lf 16015915) (lf 33871689786) (lf 16015915) (lf 16015915)) (node (lf 60661447) (lf 13218596552758) (lf 60661447) (lf 60661447)) (node (lf 6489131342348980264) (lf 6204150064894984) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 217429) (lf 8175855748545592) (lf 217429) (lf 217429)))) (node (node (node (lf 9293627404848132) (lf 47744566) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 48588437) (lf 7190414149841944) (lf 48588437) (lf 48588437)) (node (lf 15192072783) (lf 30096285792) (lf 15192072783) (lf 15192072783)) (node (lf 64349875) (lf 16237689075732) (lf 64349875) (lf 64349875))) (node (node (lf 40185479) (lf 26221273146) (lf 40185479) (lf 40185479)) (node (lf 8471737899) (lf 12803060560926) (lf 8471737899) (lf 8471737899)) (node (lf 31769177) (lf 29974100006) (lf 31769177) (lf 31769177)) (node (lf 6886012574028577854) (lf 6274522836128806) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 10280713976038404) (lf 41476126) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740696625) (lf 30097850408) (lf 8740696625) (lf 8740696625)) (node (lf 118467) (lf 32804497468) (lf 118467) (lf 118467)) (node (lf 200999) (lf 8600952555753514) (lf 200999) (lf 200999))) (node (node (lf 14911036967) (lf 52490312) (lf 14911036967) (lf 14911036967)) (node (lf 5912387943877871624) (lf 13219133423674) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248619) (lf 7330599735944200) (lf 62248619) (lf 62248619)) (node (lf 218465) (lf 17617720998972) (lf 218465) (lf 218465))))) (node (node (node (node (lf 75399) (lf 216433) (lf 8600955240108094) (lf 75399)) (node (lf 25681548967) (lf 55639124) (lf 25681548967) (lf 25681548967)) (node (lf 54368971) (lf 15418160365626) (lf 54368971) (lf 54368971)) (node (lf 122479) (lf 8599298724896776) (lf 122479) (lf 122479))) (node (node (lf 53548164) (lf 58803808) (lf 53548164) (lf 53548164)) (node (lf 8470160935) (lf 14588963235864) (lf 8470160935) (lf 8470160935)) (node (lf 109141) (lf 14527762571272) (lf 109141) (lf 109141)) (node (lf 64874167) (lf 8315216164049956) (lf 64874167) (lf 64874167))) (node (node (lf 29173822089) (lf 17344739735628) (lf 29173822089) (lf 29173822089)) (node (lf 16794286651) (lf 14589766969374) (lf 16794286651) (lf 16794286651)) (node (lf 63003) (lf 15971283161130) (lf 63003) (lf 63003)) (node (lf 17346904641) (lf 8175853332626470) (lf 17346904641) (lf 17346904641))) (node (node (lf 14103629349) (lf 26889195566) (lf 14103629349) (lf 14103629349)) (node (lf 36419) (lf 13217526480942) (lf 36419) (lf 36419)) (node (lf 64344805) (lf 5850382196022280) (lf 64344805) (lf 64344805)) (node (lf 211265) (lf 17615841949744) (lf 211265) (lf 211265)))) (node (node (node (lf 39129733) (lf 199555) (lf 8601373730987116) (lf 39129733)) (node (lf 12869161) (lf 10878107794456) (lf 12869161) (lf 12869161)) (node (lf 62233291) (lf 25802895424) (lf 62233291) (lf 62233291)) (node (lf 17343766125) (lf 8385169639098382) (lf 17343766125) (lf 17343766125))) (node (node (lf 13380115) (lf 13425302336536) (lf 13380115) (lf 13380115)) (node (lf 33201942195) (lf 14589757509662) (lf 33201942195) (lf 33201942195)) (node (lf 61017) (lf 14522132745252) (lf 61017) (lf 61017)) (node (lf 32831091) (lf 7331015810904100) (lf 32831091) (lf 32831091))) (node (node (lf 49100427) (lf 33874049144) (lf 49100427) (lf 49100427)) (node (lf 17062196791) (lf 14180660309032) (lf 17062196791) (lf 17062196791)) (node (lf 32815693) (lf 16247773255728) (lf 32815693) (lf 32815693)) (node (lf 207763) (lf 9019316733239338) (lf 207763) (lf 207763))) (node (node (lf 14107824649) (lf 47767606) (lf 14107824649) (lf 14107824649)) (node (lf 7473132551373956) (lf 14591916025902) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62770887) (lf 8385168833792008) (lf 62770887) (lf 62770887)) (node (lf 218441) (lf 16241715607602) (lf 218441) (lf 218441)))) (node (node (node (lf 39654023) (lf 83523) (lf 39654023) (lf 39654023)) (node (lf 10770410849977362) (lf 7048852026711064) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 32132931215) (lf 15420576284748) (lf 32132931215) (lf 32132931215)) (node (lf 15194169905) (lf 8600948797657102) (lf 15194169905) (lf 15194169905))) (node (node (lf 55915157) (lf 26218127406) (lf 55915157) (lf 55915157)) (node (lf 16255308313) (lf 7260508821941278) (lf 16255308313) (lf 16255308313)) (node (lf 126687) (lf 15972892200996) (lf 126687) (lf 126687)) (node (lf 6849983639570135100) (lf 9020278000614436) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 25461273) (lf 33862776856) (lf 25461273) (lf 25461273)) (node (lf 25684700847) (lf 26876612648) (lf 25684700847) (lf 25684700847)) (node (lf 17622443339984) (lf 16385214307384) (lf 17622443339984) (lf 17622443339984)) (node (lf 218393) (lf 16240641865770) (lf 218393) (lf 218393))) (node (node (lf 28604971) (lf 27699223616) (lf 28604971) (lf 28604971)) (node (lf 10890808901) (lf 14043232376886) (lf 10890808901) (lf 10890808901)) (node (lf 31333140680) (lf 6696731277808648) (lf 31333140680) (lf 31333140680)) (node (lf 213335) (lf 8177092699136056) (lf 213335) (lf 213335)))) (node (node (node (lf 20437077124) (lf 51213370) (lf 20437077124) (lf 20437077124)) (node (lf 64317077) (lf 12802255254552) (lf 64317077) (lf 64317077)) (node (lf 15192072777) (lf 30097862752) (lf 15192072777) (lf 15192072777)) (node (lf 16808995443) (lf 5992772710976548) (lf 16808995443) (lf 16808995443))) (node (node (lf 41758343) (lf 25812590656) (lf 41758343) (lf 41758343)) (node (lf 5660817894048293914) (lf 7261196016713758) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 31765017) (lf 16246160021542) (lf 31765017) (lf 31765017)) (node (lf 131713) (lf 8315216432485414) (lf 131713) (lf 131713))) (node (node (lf 5299825684777029154) (lf 45636648) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17331157561) (lf 33855434792) (lf 17331157561) (lf 17331157561)) (node (lf 120483) (lf 34418262076) (lf 120483) (lf 120483)) (node (lf 199979) (lf 9023439901874218) (lf 199979) (lf 199979))) (node (node (lf 14914706987) (lf 28507678796) (lf 14914706987) (lf 14914706987)) (node (lf 28104297097) (lf 7261749530628154) (lf 28104297097) (lf 28104297097)) (node (lf 65918635) (lf 8175436989231112) (lf 65918635) (lf 65918635)) (node (lf 207203) (lf 16245742149692) (lf 207203) (lf 207203))))) (node (node (node (node (lf 83595) (lf 199029) (lf 9023168513626180) (lf 83595)) (node (lf 32128196267) (lf 58784864) (lf 32128196267) (lf 32128196267)) (node (lf 54367883) (lf 17342305728570) (lf 54367883) (lf 54367883)) (node (lf 15195741743) (lf 9023160460562440) (lf 15195741743) (lf 15195741743))) (node (node (lf 23529856651) (lf 57411) (lf 23529856651) (lf 23529856651)) (node (lf 5588619561984091174) (lf 15413596962840) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 6128983214411523140) (lf 17622152314888) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17345866345) (lf 6274934884556836) (lf 17345866345) (lf 17345866345))) (node (node (lf 14868143221896) (lf 28505333844) (lf 14868143221896) (lf 14868143221896)) (node (lf 97855) (lf 21237915678) (lf 97855) (lf 97855)) (node (lf 108235) (lf 16385210637354) (lf 108235) (lf 108235)) (node (lf 17343758913) (lf 8317827772620838) (lf 17343758913) (lf 17343758913))) (node (node (lf 7661178377) (lf 30110433326) (lf 7661178377) (lf 7661178377)) (node (lf 104131) (lf 13767280726062) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 10188751906824) (lf 62245573) (lf 62245573)) (node (lf 222127) (lf 8388197859500080) (lf 222127) (lf 222127)))) (node (node (node (lf 84613) (lf 213919) (lf 84613) (lf 84613)) (node (lf 15183667759) (lf 12527360036888) (lf 15183667759) (lf 15183667759)) (node (lf 16245767640260) (lf 14183087250504) (lf 16245767640260) (lf 16245767640260)) (node (lf 15195755089) (lf 11701385712654) (lf 15195755089) (lf 15195755089))) (node (node (lf 47001235) (lf 17343520503832) (lf 47001235) (lf 47001235)) (node (lf 8668024526163094) (lf 17338547064862) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 36375) (lf 14523474927652) (lf 36375) (lf 36375)) (node (lf 66451179) (lf 9019865683750948) (lf 66451179) (lf 66451179))) (node (node (lf 16530959) (lf 39866392) (lf 16530959) (lf 16530959)) (node (lf 8470158879) (lf 14593515615272) (lf 8470158879) (lf 8470158879)) (node (lf 48671) (lf 29977245746) (lf 48671) (lf 48671)) (node (lf 220075) (lf 8386135469876266) (lf 220075) (lf 220075))) (node (node (lf 25144678027) (lf 25818595386) (lf 25144678027) (lf 25144678027)) (node (lf 101959) (lf 23385399342) (lf 101959) (lf 101959)) (node (lf 119401) (lf 6274243931687944) (lf 119401) (lf 119401)) (node (lf 218445) (lf 9021516830253106) (lf 218445) (lf 218445)))) (node (node (node (lf 43851399) (lf 41453086) (lf 43851399) (lf 43851399)) (node (lf 49114803) (lf 6767926803721240) (lf 49114803) (lf 49114803)) (node (lf 8389164252630158) (lf 17344721647692) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 6633810031209914416) (lf 6203739358644244) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 55913093) (lf 15419383005238) (lf 55913093) (lf 55913093)) (node (lf 10985779033821208) (lf 12528184224798) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 126615) (lf 16385209064484) (lf 126615) (lf 126615)) (node (lf 34023009005) (lf 9021514951204900) (lf 34023009005) (lf 34023009005))) (node (node (lf 22051) (lf 24469072926) (lf 22051) (lf 22051)) (node (lf 13219823971502) (lf 27680349224) (lf 13219823971502) (lf 13219823971502)) (node (lf 6381115388755739682) (lf 29980392508) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 218399) (lf 7331428933073962) (lf 218399) (lf 218399))) (node (node (lf 28604965) (lf 50393152) (lf 28604965) (lf 28604965)) (node (lf 14114132549) (lf 15417621921846) (lf 14114132549) (lf 14114132549)) (node (lf 120427) (lf 8315212405953544) (lf 120427) (lf 120427)) (node (lf 221527) (lf 9023166903013432) (lf 221527) (lf 221527)))) (node (node (node (lf 26883461764) (lf 51216448) (lf 26883461764) (lf 26883461764)) (node (lf 64309909) (lf 13764327936024) (lf 64309909) (lf 64309909)) (node (lf 30253882057) (lf 33855961200) (lf 30253882057) (lf 30253882057)) (node (lf 16271067733) (lf 6696460157996068) (lf 16271067733) (lf 16271067733))) (node (node (lf 78361) (lf 26222853184) (lf 78361) (lf 78361)) (node (lf 33738815155) (lf 7472852006637598) (lf 33738815155) (lf 33738815155)) (node (lf 59093705) (lf 14523476500522) (lf 59093705) (lf 59093705)) (node (lf 17347443265) (lf 8315628749348902) (lf 17347443265) (lf 17347443265))) (node (node (lf 24607805063) (lf 52465704) (lf 24607805063) (lf 24607805063)) (node (lf 33849905) (lf 7049404735319086) (lf 33849905) (lf 33849905)) (node (lf 117349) (lf 17620555857982) (lf 117349) (lf 117349)) (node (lf 197939) (lf 12668021796912) (lf 197939) (lf 197939))) (node (node (lf 5444222897855679502) (lf 33876408396) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 31327621769) (lf 13768892911674) (lf 31327621769) (lf 31327621769)) (node (lf 32825965) (lf 15961199507464) (lf 32825965) (lf 32825965)) (node (lf 204137) (lf 16386402865212) (lf 204137) (lf 204137)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 201071) (lf 17623895038012) (lf 4650039322884967428)) (node (lf 32124526251) (lf 54063182) (lf 32124526251) (lf 32124526251)) (node (lf 8177644761352328) (lf 14181206105146) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 34019330765) (lf 7331424369671176) (lf 34019330765) (lf 34019330765))) (node (node (lf 104075) (lf 53577292) (lf 104075) (lf 104075)) (node (lf 32797444244) (lf 8880500973279256) (lf 32797444244) (lf 32797444244)) (node (lf 108115) (lf 14522662278152) (lf 108115) (lf 108115)) (node (lf 66448115) (lf 6204153822991396) (lf 66448115) (lf 66448115))) (node (node (lf 23360025) (lf 26894725192) (lf 23360025) (lf 23360025)) (node (lf 13081846043802) (lf 13765134815262) (lf 13081846043802) (lf 13081846043802)) (node (lf 63069) (lf 28364535850) (lf 63069) (lf 63069)) (node (lf 17347437121) (lf 8175441015762982) (lf 17347437121) (lf 17347437121))) (node (node (lf 15829952974498) (lf 57384) (lf 15829952974498) (lf 15829952974498)) (node (lf 34544644785) (lf 6768204634420270) (lf 34544644785) (lf 34544644785)) (node (lf 30726757) (lf 17623383081064) (lf 30726757) (lf 30726757)) (node (lf 205113) (lf 13080339183664) (lf 205113) (lf 205113)))) (node (node (node (lf 5509637) (lf 211321) (lf 8390126299830352) (lf 5509637)) (node (lf 6697148857535630) (lf 64632) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 11687544482993220) (lf 15418962001984) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 32139496654) (lf 5992632319232014) (lf 32139496654) (lf 32139496654))) (node (node (lf 27829018247) (lf 66143868) (lf 27829018247) (lf 27829018247)) (node (lf 25684176551) (lf 17337742325784) (lf 25684176551) (lf 25684176551)) (node (lf 16796599297220) (lf 15347297571854) (lf 16796599297220) (lf 16796599297220)) (node (lf 6777925770117435448) (lf 8315628480913444) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 79507) (lf 30115946592) (lf 79507) (lf 79507)) (node (lf 8740695583) (lf 13217510218792) (lf 8740695583) (lf 8740695583)) (node (lf 128667) (lf 28366108720) (lf 128667) (lf 128667)) (node (lf 67485888) (lf 12117460672554) (lf 67485888) (lf 67485888))) (node (node (lf 14105727525) (lf 25012237366) (lf 14105727525) (lf 14105727525)) (node (lf 5840189336398889988) (lf 8880503926069294) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29151847) (lf 6203737748031496) (lf 29151847) (lf 29151847)) (node (lf 206149) (lf 8601228238968880) (lf 206149) (lf 206149)))) (node (node (node (lf 69127) (lf 210303) (lf 69127) (lf 69127)) (node (lf 10703754299202600) (lf 14176633770008) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 14918913551) (lf 17344184246344) (lf 14918913551) (lf 14918913551)) (node (lf 17343765097) (lf 8315625528123406) (lf 17343765097) (lf 17343765097))) (node (node (lf 9716662359303172) (lf 30115938344) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 16257413687) (lf 7259959066123294) (lf 16257413687) (lf 16257413687)) (node (lf 111303) (lf 28362962980) (lf 111303) (lf 111303)) (node (lf 129661) (lf 16377276037156) (lf 129661) (lf 129661))) (node (node (lf 15281266963606) (lf 26883428376) (lf 15281266963606) (lf 15281266963606)) (node (lf 5733016363414871070) (lf 25799196712) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 33866321) (lf 29978818616) (lf 33866321) (lf 33866321)) (node (lf 206095) (lf 8316179042037802) (lf 206095) (lf 206095))) (node (node (lf 16105366963338) (lf 30113579066) (lf 16105366963338) (lf 16105366963338)) (node (lf 54366919) (lf 7471893155181622) (lf 54366919) (lf 54366919)) (node (lf 15194165801) (lf 8174200038640648) (lf 15194165801) (lf 15194165801)) (node (lf 211285) (lf 16379960391736) (lf 211285) (lf 211285)))) (node (node (node (lf 70153) (lf 45647406) (lf 70153) (lf 70153)) (node (lf 32664022707) (lf 12527378918424) (lf 32664022707) (lf 32664022707)) (node (lf 15187877453) (lf 17345794863188) (lf 15187877453) (lf 15187877453)) (node (lf 6669628066400871474) (lf 12114507882516) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 14433815) (lf 13770116599866) (lf 14433815) (lf 14433815)) (node (lf 25818393752) (lf 7471889933956126) (lf 25818393752) (lf 25818393752)) (node (lf 31765077) (lf 15348109172774) (lf 31765077) (lf 31765077)) (node (lf 34426185964) (lf 8601226628356132) (lf 34426185964) (lf 34426185964))) (node (node (lf 91811) (lf 27690310686) (lf 91811) (lf 91811)) (node (lf 98881) (lf 30094180392) (lf 98881) (lf 98881)) (node (lf 117411) (lf 31730751548) (lf 117411) (lf 117411)) (node (lf 207141) (lf 8317828309491754) (lf 207141) (lf 207141))) (node (node (lf 6589011471) (lf 28506630216) (lf 6589011471) (lf 6589011471)) (node (lf 5912387943877872708) (lf 7050093540704314) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62773995) (lf 8174887233413128) (lf 62773995) (lf 62773995)) (node (lf 211297) (lf 15968447265852) (lf 211297) (lf 211297))))) (node (node (node (node (lf 83589) (lf 211313) (lf 8176268870715454) (lf 83589)) (node (lf 25682075279) (lf 55631956) (lf 25682075279) (lf 25682075279)) (node (lf 20748875) (lf 15418156695610) (lf 20748875) (lf 20748875)) (node (lf 33885115596) (lf 8177086256685064) (lf 33885115596) (lf 33885115596))) (node (node (lf 53302923) (lf 55658068) (lf 53302923) (lf 53302923)) (node (lf 8470687271) (lf 7895888303269912) (lf 8470687271) (lf 8470687271)) (node (lf 108227) (lf 29966235656) (lf 108227) (lf 108227)) (node (lf 33354359) (lf 6696735035905060) (lf 33354359) (lf 33354359))) (node (node (lf 24870465161) (lf 14595960645708) (lf 24870465161) (lf 24870465161)) (node (lf 17205014647962) (lf 7895476791712798) (lf 17205014647962) (lf 17205014647962)) (node (lf 42523) (lf 14526160865322) (lf 42523) (lf 42523)) (node (lf 17346916929) (lf 16240104994854) (lf 17346916929) (lf 17346916929))) (node (node (lf 6587436581) (lf 24473267246) (lf 6587436581) (lf 6587436581)) (node (lf 34410429616) (lf 7894516866514990) (lf 34410429616) (lf 34410429616)) (node (lf 30722597) (lf 17624163474515) (lf 30722597) (lf 30722597)) (node (lf 197951) (lf 16241447172144) (lf 197951) (lf 197951)))) (node (node (node (lf 18098693) (lf 217465) (lf 8601235755161704) (lf 18098693)) (node (lf 8386960926002318) (lf 7258858749180952) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 11688645606021700) (lf 25801318464) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32138435758) (lf 7329638468569102) (lf 32138435758) (lf 32138435758))) (node (node (lf 14179603649670) (lf 64579) (lf 14179603649670) (lf 14179603649670)) (node (lf 33200369319) (lf 13765120643102) (lf 33200369319) (lf 33200369319)) (node (lf 16796195850388) (lf 16247764342798) (lf 16796195850388) (lf 16796195850388)) (node (lf 6777925769845846072) (lf 6697284791723044) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 41760395) (lf 51179632) (lf 41760395) (lf 41760395)) (node (lf 17062723103) (lf 12806265531432) (lf 17062723103) (lf 17062723103)) (node (lf 32817757) (lf 15352406777904) (lf 32817757) (lf 32817757)) (node (lf 203659) (lf 8315629286219818) (lf 203659) (lf 203659))) (node (node (lf 7663276553) (lf 27696602166) (lf 7663276553) (lf 7663276553)) (node (lf 28641168005) (lf 7895891256059950) (lf 28641168005) (lf 28641168005)) (node (lf 64869095) (lf 7329637663262728) (lf 64869095) (lf 64869095)) (node (lf 213321) (lf 8175442626375730) (lf 213321) (lf 213321)))) (node (node (node (lf 18619911) (lf 217471) (lf 18619911) (lf 18619911)) (node (lf 50422446) (lf 20432572440) (lf 50422446) (lf 50422446)) (node (lf 6020685853485730830) (lf 15420572614732) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195218481) (lf 16236883769358) (lf 15195218481) (lf 15195218481))) (node (node (lf 76435) (lf 14594747181102) (lf 76435) (lf 76435)) (node (lf 8739115545) (lf 11978428406814) (lf 8739115545) (lf 8739115545)) (node (lf 126675) (lf 14527769911332) (lf 126675) (lf 126675)) (node (lf 16807942717) (lf 8175853064191012) (lf 16807942717) (lf 16807942717))) (node (node (lf 17055257) (lf 30104666136) (lf 17055257) (lf 17055257)) (node (lf 25954184879) (lf 15420031537192) (lf 25954184879) (lf 25954184879)) (node (lf 30257295568) (lf 15972897443896) (lf 30257295568) (lf 30257295568)) (node (lf 211225) (lf 13491852310570) (lf 211225) (lf 211225))) (node (node (lf 28598827) (lf 48823354) (lf 28598827) (lf 28598827)) (node (lf 54365831) (lf 13218600222774) (lf 54365831) (lf 54365831)) (node (lf 6489412817325690920) (lf 6274518809596936) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 218453) (lf 8316593237949496) (lf 218453) (lf 218453)))) (node (node (node (lf 4758337233296296964) (lf 51211318) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 64320179) (lf 7471889128649752) (lf 64320179) (lf 64320179)) (node (lf 13040392777) (lf 17347405471840) (lf 13040392777) (lf 13040392777)) (node (lf 65922739) (lf 17612083853332) (lf 65922739) (lf 65922739))) (node (node (lf 48050839) (lf 26221280314) (lf 48050839) (lf 48050839)) (node (lf 8202774059) (lf 12803062133790) (lf 8202774059) (lf 8202774059)) (node (lf 25473561) (lf 15349988228134) (lf 25473561) (lf 25473561)) (node (lf 6886012574026480702) (lf 11704606938150) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 30644978820) (lf 41480222) (lf 30644978820) (lf 30644978820)) (node (lf 17071673) (lf 31514664) (lf 17071673) (lf 17071673)) (node (lf 118435) (lf 34393335356) (lf 118435) (lf 118435)) (node (lf 202023) (lf 9023165023965226) (lf 202023) (lf 202023))) (node (node (lf 8468059687) (lf 33875359816) (lf 8468059687) (lf 8468059687)) (node (lf 28104298121) (lf 13219135520826) (lf 28104298121) (lf 28104298121)) (node (lf 65920747) (lf 8175024672367624) (lf 65920747) (lf 65920747)) (node (lf 220075) (lf 16244131530812) (lf 220075) (lf 220075))))) (node (node (node (node (lf 83591) (lf 218023) (lf 9023442586228798) (lf 83591)) (node (lf 23533014671) (lf 58777696) (lf 23533014671) (lf 23533014671)) (node (lf 61709003) (lf 24996012090) (lf 61709003) (lf 61709003)) (node (lf 17075330667) (lf 9021511193108488) (lf 17075330667) (lf 17075330667))) (node (node (lf 73231) (lf 58769475) (lf 73231) (lf 73231)) (node (lf 8470154775) (lf 15413593292824) (lf 8470154775) (lf 8470154775)) (node (lf 15727897157) (lf 14311929716744) (lf 15727897157) (lf 15727897157)) (node (lf 64868023) (lf 8385584908751908) (lf 64868023) (lf 64868023))) (node (node (lf 12664958429320) (lf 27431599180) (lf 12664958429320) (lf 12664958429320)) (node (lf 32799291) (lf 14589768542238) (lf 32799291) (lf 32799291)) (node (lf 6237280849675981850) (lf 16246161070122) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17345864289) (lf 8316590822030374) (lf 17345864289) (lf 17345864289))) (node (node (lf 7663276583) (lf 27426068526) (lf 7663276583) (lf 7663276583)) (node (lf 38467) (lf 7191379175313454) (lf 38467) (lf 38467)) (node (lf 61196997) (lf 7328125834763272) (lf 61196997) (lf 61196997)) (node (lf 215361) (lf 8316592164207664) (lf 215361) (lf 215361)))) (node (node (node (lf 43324037) (lf 201607) (lf 9023586199198828) (lf 43324037)) (node (lf 17064495) (lf 8877339877325848) (lf 17064495) (lf 17064495)) (node (lf 54893253) (lf 17343111034944) (lf 54893253) (lf 54893253)) (node (lf 15195757137) (lf 11426507803662) (lf 15195757137) (lf 15195757137))) (node (node (lf 39660179) (lf 14594741413912) (lf 39660179) (lf 39660179)) (node (lf 6697699689188502) (lf 15414394376222) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 45591) (lf 15346766466084) (lf 45591) (lf 45591)) (node (lf 32831035) (lf 8175440747327524) (lf 32831035) (lf 32831035))) (node (node (lf 79509) (lf 51182712) (lf 79509) (lf 79509)) (node (lf 8471207455) (lf 24457014312) (lf 8471207455) (lf 8471207455)) (node (lf 49759) (lf 16383601597488) (lf 49759) (lf 49759)) (node (lf 208131) (lf 6486179362923562) (lf 208131) (lf 208131))) (node (node (lf 87595) (lf 47771702) (lf 87595) (lf 87595)) (node (lf 8036082504795268) (lf 15416546082862) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770855) (lf 9018487536109576) (lf 62770855) (lf 62770855)) (node (lf 211277) (lf 17616110385202) (lf 211277) (lf 211277)))) (node (node (node (lf 43848327) (lf 42807320) (lf 43848327) (lf 43848327)) (node (lf 10774259678340642) (lf 7471064494922776) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 8389164252632262) (lf 27411931212) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6633810031209926736) (lf 8601223675566094) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 40184453) (lf 13425310200886) (lf 40184453) (lf 40184453)) (node (lf 10981929802813464) (lf 7893827524258846) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 114327) (lf 16246159497252) (lf 114327) (lf 114327)) (node (lf 6849983639568037948) (lf 8177090014781476) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 19804110994456) (lf 39910424) (lf 19804110994456) (lf 19804110994456)) (node (lf 25684700831) (lf 14183613110312) (lf 25684700831) (lf 25684700831)) (node (lf 52837) (lf 17620554285112) (lf 52837) (lf 52837)) (node (lf 220441) (lf 16378081343530) (lf 220441) (lf 220441))) (node (node (lf 16015909) (lf 28504533056) (lf 16015909) (lf 16015909)) (node (lf 14112034373) (lf 14592986097718) (lf 14112034373) (lf 14112034373)) (node (lf 31333140680) (lf 6907837511914504) (lf 31333140680) (lf 31333140680)) (node (lf 214359) (lf 8317830188539960) (lf 214359) (lf 214359)))) (node (node (node (lf 13764332424324) (lf 50364451) (lf 13764332424324) (lf 13764332424324)) (node (lf 48581269) (lf 7894513913724952) (lf 48581269) (lf 48581269)) (node (lf 28105874121) (lf 17347406002272) (lf 28105874121) (lf 28105874121)) (node (lf 16271074901) (lf 6203878945082404) (lf 16271074901) (lf 16271074901))) (node (node (lf 48053911) (lf 26222850112) (lf 48053911) (lf 48053911)) (node (lf 5660817894048289818) (lf 7472302250819614) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 59093717) (lf 16383598976038) (lf 59093717) (lf 59093717)) (node (lf 17347443321) (lf 6486041387098150) (lf 17347443321) (lf 17347443321))) (node (node (lf 5299825134215644166) (lf 47737896) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17070641) (lf 33091624) (lf 17070641) (lf 17070641)) (node (lf 124611) (lf 15972899016766) (lf 124611) (lf 124611)) (node (lf 212269) (lf 9023989657692202) (lf 212269) (lf 212269))) (node (node (lf 14910510607) (lf 30118297676) (lf 14910510607) (lf 14910510607)) (node (lf 31325522569) (lf 7895068232945722) (lf 31325522569) (lf 31325522569)) (node (lf 61707947) (lf 8316174478635016) (lf 61707947) (lf 61707947)) (node (lf 199017) (lf 16383181627452) (lf 199017) (lf 199017))))) (node (node (node (node (lf 99979) (lf 200053) (lf 9023443391535172) (lf 99979)) (node (lf 32123999887) (lf 61552) (lf 32123999887) (lf 32123999887)) (node (lf 105037) (lf 13769694548032) (lf 105037) (lf 105037)) (node (lf 17074789935) (lf 8601222870259720) (lf 17074789935) (lf 17074789935))) (node (node (lf 27824823947) (lf 99952) (lf 27824823947) (lf 27824823947)) (node (lf 5588619561984091158) (lf 20432609304) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6128138514200037396) (lf 14521858541582) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17345866297) (lf 12116655366180) (lf 17345866297) (lf 17345866297))) (node (node (lf 14868143220872) (lf 28505337940) (lf 14868143220872) (lf 14868143220872)) (node (lf 8740697655) (lf 21239488542) (lf 8740697655) (lf 8740697655)) (node (lf 128723) (lf 16795916888106) (lf 128723) (lf 128723)) (node (lf 34560393921) (lf 8319477040074790) (lf 34560393921) (lf 34560393921))) (node (node (lf 14107824679) (lf 45670446) (lf 14107824679) (lf 14107824679)) (node (lf 100933) (lf 8880229048160302) (lf 100933) (lf 100933)) (node (lf 62245541) (lf 7328538151626760) (lf 62245541) (lf 62245541)) (node (lf 198981) (lf 8319478382252080) (lf 198981) (lf 198981)))) (node (node (node (lf 100997) (lf 215421) (lf 100997) (lf 100997)) (node (lf 17064489) (lf 12802238992408) (lf 17064489) (lf 17064489)) (node (lf 106063) (lf 7895894745720904) (lf 106063) (lf 106063)) (node (lf 15195755057) (lf 8174475721856014) (lf 15195755057) (lf 15195755057))) (node (node (lf 7400970914441363) (lf 26212367384) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8668436978551958) (lf 21239451678) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 60951) (lf 15348108648484) (lf 60951) (lf 60951)) (node (lf 66451131) (lf 13078728570916) (lf 66451131) (lf 66451131))) (node (node (lf 5155429569463331854) (lf 23393754136) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062194735) (lf 24995984424) (lf 17062194735) (lf 17062194735)) (node (lf 115423) (lf 16246163167282) (lf 115423) (lf 115423)) (node (lf 222127) (lf 9019454172193834) (lf 222127) (lf 222127))) (node (node (lf 31590276779) (lf 26892341306) (lf 31590276779) (lf 31590276779)) (node (lf 20746823) (lf 23386972206) (lf 20746823) (lf 20746823)) (node (lf 16270021223) (lf 6485350165793800) (lf 16270021223) (lf 16270021223)) (node (lf 210255) (lf 13081412925496) (lf 210255) (lf 210255)))) (node (node (node (lf 52240007) (lf 51199006) (lf 52240007) (lf 52240007)) (node (lf 48064147) (lf 7049401782529048) (lf 48064147) (lf 48064147)) (node (lf 8389164117101710) (lf 15421646356564) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 6633810031208865840) (lf 11289874155540) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 109205) (lf 17343528368182) (lf 109205) (lf 109205)) (node (lf 50688695) (lf 6768202486936606) (lf 50688695) (lf 50688695)) (node (lf 8670640303869078) (lf 17620549042212) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34560404205) (lf 8319476771639332) (lf 34560404205) (lf 34560404205))) (node (node (lf 26147) (lf 25005945886) (lf 26147) (lf 26147)) (node (lf 13219823971486) (lf 27681922088) (lf 13219823971486) (lf 13219823971486)) (node (lf 118501) (lf 28374507580) (lf 118501) (lf 118501)) (node (lf 198945) (lf 8175853869497386) (lf 198945) (lf 198945))) (node (node (lf 20630351139876) (lf 33873262656) (lf 20630351139876) (lf 20630351139876)) (node (lf 10890807817) (lf 15417623494710) (lf 10890807817) (lf 10890807817)) (node (lf 29153899) (lf 9018899852973064) (lf 29153899) (lf 29153899)) (node (lf 210267) (lf 8390123078604856) (lf 210267) (lf 210267)))) (node (node (node (lf 11279883) (lf 52465731) (lf 11279883) (lf 11279883)) (node (lf 24742807700) (lf 13764329508888) (lf 24742807700) (lf 24742807700)) (node (lf 28105611464) (lf 33855961208) (lf 28105611464) (lf 28105611464)) (node (lf 13097123769017444) (lf 7329778860313636) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 14955031) (lf 14045667956808) (lf 14955031) (lf 14955031)) (node (lf 25684694683) (lf 7895064474849310) (lf 25684694683) (lf 25684694683)) (node (lf 59093657) (lf 15348110221354) (lf 59093657) (lf 59093657)) (node (lf 17347441265) (lf 8175028698899494) (lf 17347441265) (lf 17347441265))) (node (node (lf 31052357287) (lf 53516328) (lf 31052357287) (lf 31052357287)) (node (lf 5769115597764849712) (lf 7471617203530798) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 28627557) (lf 15971293122640) (lf 28627557) (lf 28627557)) (node (lf 210231) (lf 6908804953305136) (lf 210231) (lf 210231))) (node (node (lf 5444222897720151054) (lf 53541964) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 31329718921) (lf 7895343110854714) (lf 31329718921) (lf 31329718921)) (node (lf 29678157) (lf 16236078462984) (lf 29678157) (lf 29678157)) (node (lf 207209) (lf 16798721298492) (lf 207209) (lf 207209)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24d874d3b7c2ce2b48ae20c6802a1344eaf00980360c68ad6134494b0318315021c0862524e9b4128ff509acbce305426709a82660114e7f2b88c5139cc26618544b32cf8c15123c4b212347771cc88761dd4e6b1c98b1a24d8751219c866294404b0b0a0fe0129bca2cf9c220ed9bf5398d06a3be4e5f39f8ead064cd060648e6a4114e5702f89bd394c7321dd4d0b03189bd340cb5a2e94cff02e8311331d06a3b54b0f3978edd16dcbd22f58a5112cced641a8ef50c1caf601183062bd804634b81f215f418f41b8ee9012c18e16d9c0e10482c283f8b0e6cf8b4670a818e83b8b3220284b20129be67078d422be8abe3969bb233f9c1601787260b0830e0c4808e02e9b2e03f8cc63959c0e1589bda05a8cca0038d023428e51331c5122c39b3e2d19c2a063a0ee2cc880a12c804a6f99c1e3508afa33f85b670385623314e5b0b0840239682de2af8ac283e4cff0b082ba0af9bb26f6840239682de2af8ac20c384ba33f4e5b00480160c48ad20e24e571769bf533fc4020e145b72c3a0ee705852670a804a6f982c201e82de2cc8b3e7079c223508cfe16d9bf5331dbda3328cc63408efa342d06a40e45b76cf89362c69be61b48d9e342903e3968f0a81f85b533fcb3e7088abe06382c2144830e1009bb20ea9bf5331c16a12a481709586151f0c2c20b7418f0639c2a149cb460bac2c283f418f6e282c206382ea8409c1d0bac04a6f9851e7039bf60ad8b520cf82ea3638d9e3659c2270b8b3e1c28c162ee8bce2f69c266ec83e61489b2e03f8eb23b68e5a3ba862e0dd452310784990bac04a6f9833e2d48d422c08b0e6cf82ea2e787a612c8d0a40e8e563b5804a6f98d422c08b0e6cf833e2d482ea2e787a612c8d0a4108e623d28b9614985221478ce62058ab61f09c152adc7320228b4a1db47c32c39b3e1e984b20129be60cf8b0264b99261c9873e01787c21eb87522608fae39c8f824268ab62ff9c212add00a3f88b522c082b664b8b3e3068bba2f38bda2ae9c266ec95763318c763ac8dda311881e22548172c39b3e20f881670587260178751205c04a6f9851e7038b0e64a87320228b4a1dc895627b881621d9c21205cc8e70b870a39344b324a893670584931cc808a2d287710bac04a6f98d422c0851e70384b26f68b0e6cf82c23fc8e5a401903e3428cfe24a89362ad9c161cc808a2d2877620f9bf621d9c2230183aa3199bb2709810a17d8406317418f6e28b0e6cf804a6f9a0ee70587262c6805e24da1067078d422d4833e8428d0a363818e3b58e563cf8fee1d48b9620f8bf63079c21063dbe60cf8b520ad82ea20583c60029b3e6f984921b385b281f8f120638e6b39a8e99842c33e2d482b640e903e3958e5a3b58f0a0ba85b20f186ce12461070b0a1032cca0ff01e82dd12cc2b62c39b3e0129be605a8cca14684b23be8e563cf903a83b9c161c98b1a0178936340874e35087a62ec9c1d2c3c2c20208b0e7088b3e0b74b0f020804a6f982c213884fa6fd9bda70a8d9e0af8cca2c382de2af8ac22cc9c1e3508cfe40e8e563b58efa83f9b8a84084ae17485de6ec810a0e3610314485160c3841270360ff0af833e146881600284b183ec312009838983cc99615f4f4727c89553a4d04a3d1404b0b0a0ee705a0f2005804a0209b3e13584f26f69c2a6fd82be05a8cca24d81923a48e563be84b617485de1759bb2703a0f7101838183ce0ee70582c20b784ee13584f22b08afa2cf9b3e6f69c2a6fd9c2205a89360af8cca3678d0640e8e563be84b617485de1759bb270384060e160ef0b0808a2d282dd83acbee047838d839cbe60e24c2727b8a9d307cc1e2b08c253acc2ba02683e20bb41674248eb1058c1620098165838e0e683888e22319409839e0e24f588ce4f2547b168858e169947952ec59616a94b9838d3e64fc88d64f160df0258b520bb5c1b4a393a2580c29e4b1555f5b896de33d96c13d9c98a26182523aac11e2944e7b3368b2a3464e77415905a3cb4bb72ed955e5818b8a580497b417906239d8e7a3d98eaa1f5897a0845baf40b8f6555dd5760f99c261ee9c1955ddbb21ee9bad2edcbb655d8b8655c4bb72e38b9258e4bb32ed8abe2ec60db0cd831e6d860d729f88f220a88b1834c24a0a260a72a0a0a5833cbea0e260cb2f78c4d831cd863608af5830c25e01148172d482f1202c8162638809252c7322528b421dd4be31cc886e2d281be1dd4bdf2f88bde29460bf093825201160bb280823982dd07a3e460b341e8fd120ec83a22f4f8b39e8f8982bca821e3882a23b88b182aca7e23da0a71e388b92a6ca7e23e8a99828cd7e372609f6dd9bc20cf9bcd317cbe60e44c5b3178ad231646133ae8fde428423f0e0838a0958bea2fb8a5108bc23e265822d183c612293860d2f2cb4e2f28c41826cb2a2e860973028c0e2bd6093098828d823c9ea1668d51822cc7a31b9ff5821d3ba50c8a070a992dd258c9122588a062506083092828d81fdb3e0819be581ec1060438a51) (ReplayFast.packedGroup 6 0x3d54f6b3f78f693eed06e3ee4fe741b903d3d0d06e3d04f1b41b8f193b1d06e3b14fe341b90053ddd02e3dd4fab4168fa93f2d05a4154ccf41e8ccd3ecd07a3ec4f7341e8f713bbd07a3bb4fb74248fb53c9cf264064fc73c990013d4cf263d4478b3f287893a3cfca3a34e873f28e853c3d0163c34e974058e952aed06a2ae4fc341a90093c7d06a3c74ccf40d8ccd2aecfe22ae4fbf3fa8ab93eecfe62ae4a2f3f18a2d3edcfbe28b4fb33f08a2d260cfb22604faf3ee89813eacfae2604f573ed898139bcfaa260478b3d58789003ce6e00362ab2d482f30ad82f1133ca6e133475727c87558a9c24a075828d378ca76378608f348a08d6fdc91a6fd618b29fa18939ac05e39a503b0b2903933fc2c633f5bdb0b29bd9834ca8683460cf0b2a0cd20eca8220e4c5f0b28c5d1d9c7321d947731cc8771338c922338417f249817d0c5c2c60c5431b0b183190e0c2ca0e04aa729f8aa52a7ca7e2a743130b183110c3c2c60c3430b0b18309257c91a25749532468951256c91a256476b1cc87691dbc7321db48b32a088b12aaca7e2aa47a31cd87a10e4c2ca0e443870b283850e3c2ca0e3438b0b2838922dca8222d48af2a088ad22eca8222e48bf2a088bd6d7c04a6d744d30b384d10a5ca860a5428b2a182890a3ca860a3623327ea2313bec2ca3be504b0b1904983ac2ca83a4a9b27e8a998a8c04606881d208c4aa329f89fa2a8629f02980ea00581598a6c24a07b86b60a6ca860a660832a1a0818a5c2621ac82932a182918a4e19e354628f01980e98a2cb2a346a2872b58ba5899ca5e3598d1e89962830728541255c91a06f895589ec9ba08d623329fa2793d8e2323d8627f4218f7b3f78f793e7cf9e421610384087cd89ec8fa2a762672768e1a89962771658d22354627341d8da989bc82a89ac8f221e62678798da9898c5c2878625f39d86fd896dc2a1bf625735e8d762bd62532938dc9893d05a3d8624b356904e423d09229d908e37660f735c8a7619a8d263764f1783d8f15891c59688acd22356494f27da22924fc91224f475b25387561d68c19890ca7e2a8623f1d0a03988ec77e1f56237330905688cd05a409622f0b085010b7c5020b78505399c00e3f28e6588acd1685242df02082dd889c9b608c62133568c32884905d3e7cfde3e7622329f89fe2a85b9770d9b6a0ca9b953dfd0923df621f35fa13d885ca76347a21584ac2ca84a621b19fa205885cc3632f8de2849901d25bc96e25a85411d5c91a1d55be72469be5884ccbe40ad02e40a620f2e28d59882cd123725c172a19c15824ca86824614b246a149827ddf60daa09d881c2e615062034278ef340b8ef1879cd5241de1e641d61ff8728d516cbc19e6cb61fb26d89b215d61f73398dcd87cc82a29461ef143854a1424f3b24681be3ce61eb2998f91879d07a4144573100856f15b89ba15c4f933598d1e24489ce33d8f91878c1aa077a1df27d8235876c91233d8941255cd1625560ff2a1a0fd875c9fe874c1de170a169873c4ba17085053e4c9423e48f9e41e8fde41490964218d4a3758c6636861cb82d9051871cd1e7094f472468f45870ca0208d61bf41e8f1586ec9121d0893986dcd6684461b301981293bfd0923bf61370928a8607589fe820a0d22a8870684d827186bc256856a1ab13d8271869c1a6868c25609c619f849904d866c77e3e9d0923e989813cec9f62554f373ce8f35865d09e3e1d02e3e16193172822d863c5ca1c8618b38f8aa1861c9e2831cb86356437f831837d84eca761a1a139860c6921c4617f092a13185ec1a608b44cf27588ea2a4437f1aa861618684ce0df61772d98ba985ce07a011616f04e804585ac1a608d616735d8dc1858ca861a6a091857ca4e3704f034168f013a9d05a3a9615b35f8dc170adc2a423615724689551d5c75625361532c98c15853c91a2534fdb3f78fd9852c1aa25540fb2f39b3d03dc0f600480f9851c4ba183614335b862a36a613f12e861584ecc36377613708e810202981a184cca861a881ee0a34f073ce8f0584be0f63e4612b2f68389849d092423612312e8575847ca763498652376611b0698271845c1aa09c611329d8d261a08dd90dfc37e2bd41a3068819a011610f41e9075842c7da840cf9241e8f5d3e5d05a3e560ff1ab81ee8245c2729d8d6637e9c26376a0fb41da0f741e9095839c1d608d60b382c907581fc1de08d4ebb3f78eb970bcfda3f7906170ad0923ca5c2737e9c233598da9705c1d68244c2729f8c256fdc9f22545be71d589516f6c10a10ca0e56f2c0da3b5ced641a8e812dccb762dc89bd6eccbe6314494b0b18b762525b8b2c98ba56cfcb2630642db0ac82d96cbc076011411b0468a5164bc10a83d4eaf0b38ead64ac01204a5927109849955dcb262d98ba5412c4162d98cfd411d30e4c28e0a4c650432d68c5140ec11640e4f4f3f28f4d40ec40a0e24ff73318ec13fbc4da09c4f1321a8a513c2c32a6e24efb0428bda0e34ef71c085213bac726)) (q (ReplayFast.packedGroup 6 0x76883b675f64fb0eb83b27f464f77509f2e0ee9f0d93ccb3e1f0523349392062359231900ce2e90064ef93b85e61759ea593bdfce1779ebd93ad38e4a182a24af64e78f48ba5938c2c20b29d35937c40e2f98385936c34273b64d727ba241533cb5e34c49635338961934d2a22399291836cd1e83664cf2968a91932ca5a2398a91052c14a04f804592cca16224638f288889185bc81e30c88568e38dd506ee48a92ca082092829206e81ea85b64c7354a19e37564c324189026f9c9f26f964bf27c881192ecad22e8637f01da37d92dcb868195cc36e6820273060c392282960a481ea83064b3820a48a092899607a8292254810201f804592bcd6e36a64ab040815d929c69a1c764a335c908d927e3ee370649b2918879925c69a0988615924c2620a4648f26589b6203641b347a419922c25a078828d921cd2614f64831a6829191fc24a09c647b2e680da3a18ffd91dc8aa2406473207889991bd53a37f952d91ad42e37f9439919cd7e18562b707aa2b5918c9ce27894f1251cd2225150634188d59917e45e37b8dfe510645f5148e16511645b1a98295866ca7286649831f39bae260645735b8bf636b64530548291913cd668b6644b2b88c19911c24e09c62c729887428b164433008dad5f2cd2234797c960ee44260e8e02609644337b8e1a60a63e30e583b20eb9ea9576c3a20e99f1d07dc16e07d558357695821a18672568558356086765bd55db419866a1a0958553acb86405506719e866219f95dd3e8d4ea0a895d9397c9da91047af24487ae3e38fa282d8fa6397905208487b6355496334994c912fc77e12f494737fa3e11ece19e35647af244896225187b20848e9e3978fa641987ad1ecc7b21f18fa64138d55910c9ce27a951d90fca62250643b2d88b5e26f643390c88b190dca5625058c3238a109277d52627798c190cc44a22b642f0a8963990ad5460a8963d909d7be37f97b58f4cb2a8f4641b380a419908c3a20eb9e69907c8e6423d08e2a46413347a411906ca568cc64171d0893d3e7cf9e70864133489375903cd668a4e292376640b3478d225ec64073f68a91900cd5270b8a91533cd1e34894cd8ffcd1e34897bd8fed2a68fdd2de0a894318fcc9ce33d8a668cc63ef29382718fae08e8f9e19e83d63e38a4a0f56fdc75e06e9bf5423d08e3f363df33d8d518f6c01603b400f3d4800d8f5cc3637863d32c98dcd2aecaba3cf44b32f684b18f3cd7219c8dd98f2c10a0e263c702ba28d8f0c73a29463bf03388098eecb4634647af1eb8d558edc98e22b63b319ca2ed848c9962648692848621f098a21d8ebc6928eac25688763a715b8502396860d3efcfbe3d387498e8c41a315639f16a8b8a357639b3d48ed18e5cb3a1db425f097813e0a2639304b82891e8c7a226f62c724ea2c6217638f3de90a1872e1ca352637b3f2a24e3ea8d5a1f581c2160a379418cf56418638b073a1b68e1cd268e0cfaa426637f01f89518dec0ce08e63771e388ad8dcc1de08e636f2078fb58dac07e1da63672d087718afca5627188de1d0a2bd8d8c29a04ec13a05180458d7e25209c635b2e4a2458d5e0be09c62af349a2ad8d4cce68564b4b2d28e518d3c1d68344e7b13f8e7a143634b26e82398d1c07e394634328888558a8c1da8a8633f1e389018cecbce306633727b8955842c742298a10a24f633387f89418cbcc2a375632b06f89518c9c07e1db63233e78da18c7ca760728d263d590a2375631b224a1963756317052a0d18c4c10204a630f27e8a9d8c2c1ee8346307033880d8c0c25635fa2f98bfc0a603b62e73858d66347a2e58becdc63708a522cd8bd630662f721c81298bccbf221762ef30d8ddd8bacd6637562e730c8dd534ac87a01f8771338cd2a1308ce18b8ca2237562df81e81298b6e112867a08d079cb2a8268ad6346417f079817d8b5c06604a802603b62d335c8d1e3808dd988ac59a88a62cf1e388b18b2cb36305501b26d88b107cc1f240662c73dd8f998b0c89e8658ddd8afc93e82d8fd22a461032988742840893d28bca2e4284f8b3e290318aec1be34662b707880458accd1e8abcd66376621b0a282621ae44bf3ea909a379417f12f817d885cb421db61eb20a88ad84ec95e2ad850d837e0b624f60c738ba0c5399ce663ef60db35c8dd952ec78a3ef50932cb876d41ec81e224506f12e856d41acf7e224505b30d867e3785057359a13940fc06a01c895140dc0b226f502f2fc8da1406c1e6011475b2468759405cdfe8854f9337f8f9125ec9e625e423f0b2823d402cd26886500737fa1e92f8c07a2f8500316894b93fac3328364fdf0d0a0dd12bc2be12b44b70af84b512ac2be12a42ef0ad82ed0bdc2b60bd43770ae83751d2c7261d2474f1c9874d1d4c7261d449472448945225ca722254943244894124ec91224e4a9329b8a91376ca76376427f29e827d377ca763774dd729d8dd5379ca7637948a329c88a1227ca72227489329c8891226ca722264a2f3f78a2d3d5cfde) (ReplayFast.packedGroup 6 0x64ec27a65859370ce83220cf993666ea5ea6c2566b67d9ab24bb833a0c8833e64e565f2a08a864b38a864ae96332a196324b656376ac851e67d56333828c326c899f21c3851e6aa561f12595f218e8a8228d8a3229f8a86597a13e186840e100966a656963258795ae30c99f21479aaa1c3963637f9b21656ca7e1a0936559aca7e50e565f29f943a18e8a8229f8a8659795d258c961e19a8c3256ba562106840268e565f29f86764e355f328d8a3218e836e18695f2176965e95d9669645ca8229fa4f959aca3628c863a0db861a128849657c85da597827a560934e105a561597ca864af55f312584a228d8a3218e836e1868a7e2a1965e172955a645a4ea6b585e61069a7a13595f1597d66a6569a8e597827a65759db511999338b944d657ca864b9565f59a995a12584a228d8a3218e836e1868a86597841a6b5991f09e991e30c92d9647ca822a192cd59bca822a1957230c9565597c63a2a1a562676851e647a55e597566b12584a218e8a8210984166b5a56267699166a3851e647966e59d8c3259a591f0ce83220cf991e664a5ea6b259171288a3628c863a0db861a29f8a861c385ca977991557cd9da6649a320caa5726b255eb2a08a8619d95ea30c95f1650ca8609e95bd560d95a0e883aa650a61665750672a1958295f9b1a419866e5e563f78fd85b9989d34a4d08e024ce65af382a5ad6c6ca8695f906656095b9612cc3e61256f329f96d65bc59c36c69aea0ee99c1988c61a987c10a84a661b0b382ca1875a3368c9a120e99ad168cc3a20ee9a313f7c2b63f74fef3fb86156c3ca3628c84d66c3661328d8a3209c84da6c3c616101861d698c4ba1b159136449a616bcda5e0eb9ac169dda7667083ae6ba5a9f13b8271691d9f669d831e0cc833664ed9c264ea5ea6c346fb0e599911bcc6ce29f8e4e1b384a21be86ee1bc9a751beda521be9ae9679dad269483b266459d36ba9a460e899c166ad9d26a799aa0c899e56a7c33e0d5996d674d9d26a7832a6625a1b9849af23be9a1a0e8999a985c07a93c66130ea83ba686999a983c10a0e3a60b01ea6072b087c1980c10a0e044b733284b597acb32692c06e1f059332b48c19645ca7e2a19aea69185da93a591364499320d299a9644c34e97a5907645990665f835264459070d783466415917692998a0d2991597fc5aa165928160ed83a60d65fb1a787110c0cada0c08045698d97e644835a69865f702b80e957bcb660c555e357b874257865f34b986464e765a396895f55e2c6765e259cf97c9a4a65f832267365f397c996e0d199d197cc32e0c7998997bcb6602b831597ac36664165e786a8dc1978cb6e0c365df8fe8dd250e8e2e90a65db67c9aaa0c899b9958c9aa26ba561975c0ba0c265d31a197e5642d90a67399120c9997d642d90a0c78332641590b642834a65b65cf5678c32563657f2a19582567a57e5c265cb2218bc984fca3628ca13d971c06a03c65bf14da5be9729a4a0c8835297165bf14d997e662832e0d7996e96f9905972c31e0d1834a674a5be64565c714d99ce96f9911970c0ae0c465bf02b8b660c465bb96ea5be65b834e67965bf0cd831e66a65bb65f9a620ca99cd96dc5de6a056d75b58df637b96d15b5d6ea38096d596cc092036657b95e957e19e967595ec68619f9555595d55259582a251d555b2a185be556a57a555867659d4ff73fda58196bcc326c855a3197865219295a196ac68219a95bd969c09695a65a319997e5967cb6e0c4659b38d8e1e63b65972b48ba5964ca7e393658f2a08a86040a54d962cc7e961cb4e2e6658302683f295a657f199971595eca8619a866655f4ccf3338e6d95dc6824e7655f19d9555556ca86556a55e5a065732d68a822f38c4d95bc20a035656b2d582ed560ca8656065670408159958c5be15f655f1a0965d956c2ee955cb9a954cfc63b9654f0298159952c5ca85a65474ac897f4c282a249e453b138827114dc5366a79a4a0d3998914dc536698835665f45370d1836266a421714e897e14d41f708581f5950c11610b838994fc0c602e88b194ecbda40e443f10f838994dc0da3d48e8994ccc3e37748971df88d2225521b487921a011652f3478dfe375652b27f82358accdee8ac40731fb8b2e01c8771949c9b61f882318b1c9ca8b1417327588d22a4411305c811201163b335ca3b1948c1ee1a882955a7cb8a2e1969d90ae42a63864c7347a4c5468d24e49491ba46391a22e285960b99e0d947c40e0e2651b06a8951945e51275b9d020ce9b61944e5120c883526e365136fa8326783650f40a8fd5936cb3a2d08dcd6dddb760d383360d99b456dde4da0d6832a6dd64db9369b4d942e50a7a99d860e59f19942e50a0e683ae749650b75283a27965dff2f9a3c96f7cc0e3715b7b6f7835a0ca9b796f7ddfe0c99bdd757c50e05d84d1744dd5e1769d11941de1a74083a2779640327688e690065037b783a277164ff4948b8648164fb21c8901750de5275083a27c364f793da4fa))) (q (q (ReplayFast.packedGroup 6 0x48b8d1e3e48d4a060904e868a12647486768ac59f71cc873a89a52271cc873a89a9225677d14a67999dd67cc9fa23d8a9d679c7326738cf644859df2b28ada2e8913e2fd9946676e05e2e19101674c69e11759cf27ba14d672d99a34659bb30ca06966cc732666c9ee8ca591f6479b960d0835a742597f1cc966d657cd8a29459472b28ae64348c15556ccf655650d36518e3e4349935463c1be345a35d434d94638f8dea1cc966e434913e463912245291622738a56347995e5608fce849997e35ca1a643a597f4238dd619d8c3243a911a65dca825f5595f1cc873a23088e621e910d463c73259b9252496923634789ce069a35e8688ce6475867635c8dda4268fca3528b8a463595b8109f3231ca045655cd1e92850d3172994644f995a36f8bf237a873a2b98aee010873600f8ada00c82761c481a6141a1a208b84d2033a1d21a789c2280815631488be4348472655595b651870e85e99461198bf21cc966e38f8dea008803244f995a448995e03c596331488bd657ca5645287321cd8ada2b28a022e990c62008b8a2308cc29439581656c4661cc87362b68aca4949236273995a6578ba646388022e288c233090263f2a24687491b9657c02200c80f1656c02200c994f28080f1651c73a2b98aee0108af21cd803e2b68aca00c8276651a22286381a6172846609ca1a208b871a293913e0338dc658d8bf2306887265384fe134a1d21a789c2280815622c995745291024468b863d8594f0088aca1f0594764e9935650cfea431593764d913164ec02200f8aa62a8993a23c812964ecaca2b68ba22b98c4e458914a440913e4468c3237fa4b564dc2a242d59232938dc5647dc3679083267705913296a40159ae4fe4934feb6dd966a3fa9d020d29b8d642c5fe294590735f8dc55f5c73a24796f309596d735f8a5159bc9f694651ef47b8e36384926d47bd1ee38091f959adb766f39d4a0c99df558dcaf658c9636382926e2bd565f26a861d58dd1322bd563338b8dfe496522f48b92161d09245587c10a0e34f63235a23a3d88cc1560c9c62a4555b299a322250535f6dda5124d79d6e0d79b614d7e5127524db337ea11d369cda62838db1419cbfa32e443f0458be610f4fef27aa3e688a45371bc95aa53486fa26a85361c446fb3fb86fa68483ae65d46fb0e686f93fbda5265f83a267f49ab042a12a1a58ef914dc5361bc8a3628c89aa69da5e629f96d65bc96ee38696d926ac53656a86f228d8a321c1935e3fb955914dd5aa1bc8536673990a96e85be26a870628d8a32534935e963a572117a62241949ab56a86f214d99ce172a5ba6429a46534958226a8a8e56a85ca29f8a8657ce46a8fe55831fe88728b5453756a86f2534958216fa5be64185361a7a58e95ca13e3be8459560c6f2534958255d991157ac0120098129560d5aa1bc806602ba5ee03a85ca14d54d367994d20eb83ba69a54d365f83b666c477701f8b3a1dd535f6669aba0eb9a5526adaf266846f3534849626a84224d79ad656095ea108840668e86f22a187026c384d696d95bd57ac41210899f22a19aaa64d92b1560c49626a8412108935e67c840668e9ad65348a7e26b898a56086961c09aaa64d92f225f85de08d84e26a0535f26a935e2a089ae26295aa1c095ea57c82a25878c3285a9295587c9ae262a16a4a855f34d78a7e57c8c3250b55f32a08a7e50155eb4d78a822a195ea30c92cd57aca864b655ab1bc8a864b095831bc8a3629f93b20a882720699289534c49626a8422101935e28d8a7e56094d209c81a625f966d560c9aa12887021c28496108841e10184124d7a5da57a8a3256099d257c95aa6458dc668c944231a99b157cca8229f88862a3940556ad5aa66855eb29f99d237d8df250b55b318ba4e956ada260e89ac1560d58265354d36b59a3a0e899b926ac49626a9aba4d795aa10384026bd99de68695b2534a6126a555b32a0930230c930d56adaba28d8a321869a194d7d35e2a195b256a92e556cc9ae262a54956aca7e50e82a24ab54d30cf83220ce9aee666a5ea648535f1bc93c126ac6f24d793c24d795f218e84961bc8a3628c89aa1068416100861a6539a3a57a994126ad35e1bc89aa2a192c126ad35e18e86f226a8a7e26b867656aa13e15f97d617082a253455ab1a093514d7d5f218e8496587935e58d965e95895aa19d86824d355ab18e965e9588a822a1966a103963255595aa56c991e30c870e67c99366aa56332a08a8619a9632572591f2a08a8656aa5ae56c566b18ea5626728a864ae8a7e2a1866a147a4ea1729a09597ca8610684161009a3a647994d58dd35e12595f22a196361058402653827a4b9563718ea562657939e19993754d7ca864d792e64d7849628d8a3218e861a100840a84f96361c3937609e965d58dd35e1258a3628c863a186840284f961e98496365f0966a5f1ce2e5f156376769635597d94614799554d7c49628d8a3218e861a100840a103a13e5878a82597868264e935e30c9369) (ReplayFast.packedGroup 6 0x35b8b8a98e8da19b1c62e8f89d899b0cb362ce895d304cac62b88c11735dcd60809bed9afcb8a25f66bb3638e419adccf64c1587f27389e261f66b3339a43d9abcbda0e1497b2e489799aacd7228ba0f59a9db0a084834215066a39798d519a7c60e9a6c10a04a6697359a69330095599a3e64a425668b9a286761a197119a2d82a19b97759a1cb3634666837ad9e6a0eb9d3599fc79e22f63bf19da3bd99ecbf28b1666b16a897d96dc14e011644353797b735b97b583cc99283c417f093817d8efe2b2359a0fa5ed60e7354820690f594f96d9ed562fc67683657b718ba4415b3c10a492c07a04a4e67399924a4ed952f06981d683485ca864a0e60298066653524b39993b65b3a3be54b988627aa47e060a17e5ed924a49381be06d98be298a4163e3a12699b869a638a0f660763bf91fa3be99a667734797c18efe47e060a2be4f556cf8ef96ce54b576f06fa47d5b3e17e5ed81ca166924a493a47e06d98e299b86a61a6976e607a0f64268f0240296cd999e31283463bf8efa66a8efa6663398f4650763bf296a47e06da662348818227692a244d913e511859a072a66e18e869a4e48d7283d908e425909a230a0b63f28ea624f9b0a084873e2dea3bd99cd4e683d954599bc24a99ca081999e66699b66730a4810205b666f092827299ac1be50766672768a5a91f8182250a0b6414a66282392a1998e17e4da633f203a33e2024e6739993b51e0c7821dd8809864c1a6864665f280a65b019857e995c0ae03c6653069a651992e10e82d8a6a2738cf624ea64a884665327da14a845a40682f664f22d88be1e3890984ee13a855664b2118da184ec9f284e4e671e181a684685ca08b825239966470b084fd399c066255c83e04a48df23793d5209cce63ce478799092d91e0c9f225545ef0dc85ed1d6cdca27c8759062c182842418724f818a061a2123ea893a20888261e1878233e8cee39964a319da4a1990d42e0a892a198fc2a253d663b41d896998dc47a1908c3a1bf8cbe40a8f315e5cb862e292f956ec64e1919795568d5a256e95dd98cc48a49e623788d8d5998bc18206fa3f259e634340790228498f723768a0e8d0662b1aa906d988c9ea1698d59984cd4a979d07636865df23893a1976dd4e5769e5d96fdf8a7a385de7d865bb7b9a00a0e89dcd7ddcd22347979d7dadc9e71983a27205e7779d9ec27dd85de7f45e777da9eaa1759e757dac5e61769f6996dde8e3509ee596bc73624789bd96acbfe32e658f6e28b2664c62a3265a2a195fc406100857d92ecac292e657726189a208d627b264a279889c7422e4a0397c4df127c989367335f03263a2257bfdf0a7bf884a7c047971e580c956ec64656e6573029a56301980f1852d66e27da1497deded27de85de7fc655f09382ce1348aee82f654b50d82a64b8652b4b482a65066527280966e06a87ea08c540723988ce501651f391a241884c9122988fb141acc323538cbe259906a4074d5f91c8f8a32f4d4f347a21125acd4e25a8d5d946c8e22e19c21944cd1e93fcc32378a19691c555b273955993ec50e13f8cda13464b70508839918d14e50991566fda0bd915d41e44d913e6fd8045906c646193934d901c1da0388231852e14a2d0a37e1db62f38bca35d824c6b28245baf2389bad6cbdb2e09c6403347865e70963e7095a39f06f82718cacd1e35c8c328c65baf29887421f6c9ea8618b86414905e82d9bae24f82021f6632318984861bf622b868807688a626b3478a6233d9c2588acd7e186a21f0de812987fc6aa8ea61e7339a16985bc98e2a7616b27b81be8556103840939e194934d84fc1ee1ada08184acc322338cb9848c6261bf610b298a41505bc1ea05b8045840c63e1929375831cb8a2e1948556ec63e19295b981ad276811c2a64a76037276a419790ca6a91558c327298c177dc9ea8e75d03275a0c5708c9ca8425b97272a1016c8cbda30643030b183016c6c65296a505b3499059078c1e20a25b0f263a525576c39657649df39789dd415cdf24155b0b27aa2291e2c72a1e25a7b3819a79560ca565604db33598db16bdcb5a6e241f702a81f56bccbe69475aef27aa4616b5c5be8485acb1aba21d64bc2ca64b5abb29d90056aac1d68585a8f27b89516a0c9fe8625a7b35c864a6945a6b17181de94a5a5730ca38e3775a533478dd93f5c4ce23a8fd6691d02a3305a3b33da1fe24e5a33234877e2245a1b347a1e67085a1314384fe3368d19682c2622a196d567fc2620a259e71cca329677ce3e93559db2e2a05d672e40642159bb1728711651c02200f812948bd0968438da1489cbf647fc8ce85b4f9343487322bb8aca6728f9244f99462b98ada47f92262fd8c4e452911a45899e666e5227434915547fd0d2455914a47f921b88c910d47fcaca2b68ba244f99466798bfa6764f9344f99464348ada2b299f22e899f647f922a48999e63e451ff67c90d267791553e4ce161cc99ce008804200f803229e99f648691fe29989ce2e1a036)) (q (ReplayFast.packedGroup 6 0x214c852282885d031c0c6160804a216918e3a74ea38499a513a7d53660998ee27a8d1e35c86768a4497b4e3867650e485b1b38e66012943620fa58e9b08c1a2f58bce09c825204a807e8df9bf6257898e242969e36f88ae501a0490d1c34673540c7012883e031943515ecb8681240c7345a139012c04a2168ea240180c63a7807633d857a060883e13685be9a7858218e87068908aa2270967a25e40c73a7807633d8ce615e97a253094922fd883e0315493524859a4d840c77f19f8a04aa69a0409e8e031870a5a0c39a7c2497b54a96ca5ec98822e29b0a23880d225e4e9f15e81825e896822fd8cf65b08cf63a7568316085be33d8bf64a68cf690296da5a086761a0978d5a0e2b24268fca5a056c34a68cf65a6c5aa4c1568327a96c2356567b347a2b24268fca8618d5a53fcb8a5a654df867a185424da464204e9f3a79f89401c85a3a8a6bd335ce421c847e71f99091216c04a15e8bf629a8ea253f885a160818229e8cd63478d66401a6a227a9299335d42a273a1da82d931a4ab905277d4cd3136861d216ccd215e8bf60608a6a20f97a27f08cd601d885a48b827a8c49cad216c1825308859335cbf629a8a7a3354cd315e8bf60608a6a363883e021a6de8a281b613a84fa13d94de9a7863a1a4922e2169fb22e18b8a5928cd1537cbf60608a6a537863a5eb54df2fd818229a8a7a5a08cd7335900648b867653785aa59e56837e29f9e7d89fb21758b8a5a08d1e98b485b29a8859335cbf65b6485b5f089ce876955a3e6a0b62888f76414885a2158742230a30e3355813273a1d95f0d52a16697b15ebd22e5b6d39e35b955a50a54ff012857a2fd8d8e53f96da5e8c83e9b456db390a07153fcea2012857a2fd8a6a363883e9b7a28a13d8d8e390871a818863a2e2922e5b6547f79da4e9334dfa675ca3f23344ea306f8049229c8a62944cd75e8a08e53f4cd30188b221d38f4e3b382d915ec18229a8d8e06f8cd6160857a3a88cf655785be54897ae34881c6632a1b61a0909a3348fca3c0a6a53a8ccd606f858206085be60c4e9f18b9389335c1be51f818206f8cd63a88e9e53097c260c4cd75518d6633554c31a4a18212ea3a53a7ca6a3a78cf6604a3be632549352485965304ea306f84ea06d8ce60608ea15f0c59a5eba6965f05833139a3f254898ca91397ad4d7c5aa4c3524b264899615d4ea320f8e9e095a69a183861e1a48d629b58cd53a7ca6a300983255698ca604867648b4cd79a49521334ce9e3a8a12682da2b287698c925fccd6362404b98e897e0128cd220f924a29a8bf64d756c32e293054d7cd8e30785be1608272094824e868812a004807a019850a1348ac62b58ba60c596c24d7870e3faa6b54d7d9da4d754e702980e948bcd6648b4cd3868a63a539858209c824216f947e33454e7012924b09c825220f924a143547f33d941d012c97e868a63a363883e339a6de09c824201285be13c84de8a2947e2fd94c65b0870e1c194e55b0caa25e5a061539c272094a1a2539535f592935e9a889ce27a9491592cd223479675539c38e79da50a2e292f1531cac22b88d1951fc582334c57a29e98321398d52414a64a5eb95228b698c915ec9ce27a9521139cd2299d404b25fa63a363883e9b7804a8a2852668484e62b08bf615e870a2a89fc68189ce6081a0c515ee1a25878bf609c825220f8cd215e535f35b8d665a04cd304a80660d18cd22e29dbe0d49c31334d4a651f862e19d9fd115edf8a7a383a275c44e7363a1a28a28272094824220fa6de4c38a7a20f812a3008066139a6ba5b085aa19d94e5139dfb275c835a6fb4347081820a6d040c77e7827a725404b3638272093883e9b7a1a21c4804a2fda28a1498d8e68484fe2af8ac22b184d21a783863149fbe0318b8a76f83467cf40c797684729b19649012cd8e1c4863a09c82520938a4a290824220fa3469b78ce68688a7a60ca28a4c3935e0b084e62d1807a3468ad62b88aee334a0be012a6ba16aa2b29a39521012c7224c398321c48a7a012a6d654894c69a3a671012c2c229f883e1a781f2314857a33f80c602b89be22f89fa2a5a0e20129efe0d99fa94d7da1213f8ac6134856286c935d5b0d83229aa6ba8ac9096843a64a91085aa5b066bb55185aa5b95fbf7c29fb231f9fbd547cac2684497f1b38e662fda63a363883e547a6ba9af897e307a07125fe6be9ae870e9b49f4e120897d9afccf650666bb363a6de8a2a6ba9afa061547c6ce3998bf698e8d8e20fa6ba9ba8c1e7f19ce681c820633d951d9bacbf6363883e9b79fc673982064a766e7019a6999b8c59a4d963472d0a3459b7cc129a1663b98ea6db27b883e09ca37e09481299b5d36a8b694459b3ca6a217a27e368583335b8d6660c456715a856626f663b86886ce3998bf69ae883e29aa6ce9b4858225fa63a2e28ce68188f462ec66d33638c1d9b3c83e84e8ce69ae86ce09d8e662fd8a6a868871a18ea4ea50e8d6e48bd22e8ac66cb2628a5198ec27693a897e) (ReplayFast.packedGroup 6 0x53b9cd6027818a4a5881e42192ae347865e4a888ce30ca4fe3788132427927e3e1907a25c9f9a4a68a626589286259858e87f9281259d29a29888ce30c8d1e378909e3e1907a259909a3f290963dc881e3548ce67bfa0a1658ca7a0919961405c48696a418b421809e4a8818a4a192ae1979f9a4a689ce67ca1a24a381822e188e26e5858e1bd928287f90157e6e336421418b4ab8d1e69e9096426909e82d8fca40a99f24a389e22e188e28618d4a1bd8ce6330a3362fc929a062a35d735c04a73594ed421c09e42192a97bfcbf22155087735809e421929a4ab865e18ca269421dcd602790864a5a1e64a88f7a8f992853dec8ce2fd881e29a8f7a850508767c908577dc65e8ac508729a9cd602790866bb929a4ab928e1d08cf6197a2b284b8939735c09e4a2508720f94b93ded0863de8855676cb866c241874c18cf64c5409f0a79cd616693b606189fa02793c24d499f29478a9e4eaa3aa87f88c218e99da4c95cd773593b606189fa027825627a93c267c82729478a9e4eb93aa34781822308a622078c328cc8ce68288bf270688564d48f6e1a09535757c73e2145cd78f9809d061c83e02794ba4ed818697789ea86881824eb93a26e5ca622e1a4166e5a0b625d90528615c1b35f825687f84ba7065c3b268899a0325c1b987861d5e8c18286854bb06f90ef27ba37e5e8409f0a7809e4de418709d82060829c1a94693ad027c09e8cd81860918a7a4f099f24eb8d7219d94ba4ea41874f093a243d90ee06193ad027c29e02793bd061c742298891209181c627a8a7a3478185027dcaa70e937a4f0809e4eb5caf35b8bf69b35cab27ba51d027c09e19d90966945c930e59d9570ecd6635b97e53aaceaa08f5ab3348858e35454ef6ac804a81194ed6d0c81e88457b729a97b56acc29e6a55aaf1438b366844dab33d8da9698c61e69886196a5c04a4ec5a472e188e232f596335c8a2e69e595f2dc8315632caca2b68ba55e3ddbe7ec832278f567b2b68aee34ca5ad53dcaee2b9873a657549b2b28ada2e851279a6a3121184b4b2b687362b9873a658484f2b38ade2e9404b20f804a069a192019812a09482711f6c9ce8cc40c7288884d027ca7a0918d6e992404b01280c6027949a1f68b4a20f8e3e86289fa1d98bb24a3978e4a650174ab901649f4b4b01280c602792aa1f6d49a20f87da8628e3e27e876653d858221680f62ec89ea5e5a03a4498b4a25e953b1d0937d449d31a44993e153de18a27e8e3e03d8bb25e598c92d2d3ce4e28b8625e47db1f68aa22d247db1f68466526870e53d89fa67c8a9e230945227a93165048b8a16a8d4d53dc83e8da8bb2509953a4f74b4b03d8bb253d47db27a949a1f68b4a67c94523478582504931616f8c322e29372356868241395378498de12d2d42659e93dd1f6d49a1f689fa67c8a9e23087125098912298863a5148b4a1a5941267693452d2ca7a4e69536504408b0228b491f6d3de2389426298874254887da3479451676c13294458cb7ee820a70e57cb2e289795e3cb8688f567b1609bae16f97c954ecb861d09fa2548c206082a51953dd31644993dd526c83e54e92aa8628e3e27e8766548949a53d54bb2448a6252e549b5268bb2889553b510a18a38f89fa03d8bb24c391264f555370918d7252ec81e28b9a51525d38a33e93cd449cb920349c3933ecb9225e47679368765061cd7219d9a52425909a82d8185208ce3e1c8409f031804a1b38e663978822160809e54d94962168b8a538953a25ecd1e35c8676892409f208804a25e882203185821b38e66027943925ed436216c25686884da5b048432b0a595208d29e99a943a5e380c61b38e6620f882202782561a5a229027ce5e25e809e4e3482350e88425e380c61b38e6620f88220958d7e2168cfa1c29ab26aba2f933ecd7e095861a0428cf9216e3ae216482339782769a2882133ec2566a49a9608f8619210c8424a74cef0608ce68bc48435e3884209586ce399a1829b8a3fe1c4943a1a5863a35f81c64ce936659e905a339909a8288f0226a853e129861d211c7fa2ec484303186ce3998cee166936603186ce09d8e6633b871218e8e5e1a7943a93a8a7a0918d726948206425909e506933a82da21240a8a6230da43e24f8d42211884232b4cef1c4863a397827650e882393a809f34781c629e824635c9a52425909a428941a449912e82da2123f28eba244881e208a0e609f8faa33e8cee0279bae3568b7e52e5883347a3d560cdd5e14057c30408155031c0c6339a16a5f058272b08ac636257c35e3918e0318ce620f81be3d1c95e3d1a6c28c947b33479a522e287b15e3c04a50d40c75e380c55ecc30a0c380c22dc57af8029f4e0eb9dcd5e8c9ee855a2166a3503f7e6827a724476f1fa903e1db578f06fa6d95b6c26e29456cb2d0a325031c1be03156c335f861e18589aa1c18dc559ee08e4ce904e8499059530cac691250070eb9dd13a7e02a09e9ca9217cbda0e340c786880c5216c6861a09701)))) (q (q (q (ReplayFast.packedGroup 6 0x970823985ce19e36c58ff0539f9938ae17238a98fd842ca5e388909161fc25695755a390695a13b7c9c690d4eaf276987d158c9ca842425b280a405078c25a078442b158842a17d8eae3b78391632c9e28de51a363291a11ebc9e61eb61db29da389873c77a25da32e22f58ff6198e1263f4fd72e38fd5872ceaa18661b33598dad695cde225d9a5561ad77a30c9759617d86a382985d85cd86a37d986585bc79a22c500b164900985ad54a382953d855e0ae1099df57e6c82a99f437f1aa9f9a0df4e5301f8e51852c6868ac6143247a3c184eca5e36b612f8ee84fd81fe07e4e84caf2e18cad839e00a7ac839e7c9607f23a93b5812c2fa98a60470b3a645253d3be25393ad3d2c82a22d4e973a58f4980ec92624884d1424cd6e2fe909180aca8287c5fc77e59fc60ea9e957efc4021835fbb3c48dc97eac0f62ec8fe97e9c87221a88ad050c14296d5fa394d87497e6c2fe1175f773d08ff17bfc1f215f417f067817d78dccf63525df720a88ee8dd4f4734581be3d18dcd707dc1e76b832678d5cd7872894172bc9a2076a171184c61209f5cab35c98416ebc9928d25a972e2a245548d5226eb597f0b382c213f8502060a6b1394ce528828b3a3945963095a6193c9cf263b9587301296b1610cd1e8924ce3338a0963724ea34138a0e3a8583f0cca5a53cac48a2e28f2951dd47604c948d604c2ce0b2860d603c1be3458f4646357f3114845a5fac0ba0c557e7073867a88157db3598d1e984506327a859a34890615f2dbe613d87555cac66e5ca579b2b48c155e2d78a23a88d2603578b5fa88da5fc56874268fca35253578aca12e3e651072ba8c15424c62e36b4f2f0829ba5191c0a6011454319186ce3de82a601286461509df64268fca347829e1b392925e2a23272a9aee4a68d5229986e6900475f273a3dd191c54277d90a63cd829e0a9827681aa1a64e3930a168847e19145435a197ca27f979a0a9a1a60128a9e230a41a1d7a232441909207391f218c858e1bf8f2e3f28d22150930e86192f9150c5425e5858e1bf8f2a3cb8cf63f297ce4f3454350793922998cf615050934da93564d886321218bfa2e18cf64248da5441c9fe2a7886e59b475f443935a4e091061d793ea2738a6633d9ab241da1411d7d66e852875e99457cf278a3595f2d6865e682a609d81a601293664fb858e193a1a64e3862a4c2847e1bf8f2e3f297ce94a89ce5f257cf3ce9be633993d2278a2755f2ccf66ac579b5a1a1d60a994395e2cce633da16a4a656b730a881d5a1c29e4ab56771e7a0d556ed4264f787424fe54ff4d1847a51054ef06b822d525c07a042a6060e251f311f84864c351eb170a07d471c1828fc51b302e8155460d27e11e92a141ac2568454f9b29998113dece468884f332788b861df89124184f2b8978969376ca668504b432d098722e496b52d0cb8a2e19695207c8f285ba1e91fac8f22a7476f1d899cd1cfd28e2359295027c486419404b027881e253809e53b881e20f87ea012a14a27f81aa20f966e2a7a1562d0876e08c81da08b8ce61cf87322309bf6869a1aa82f91c647a9cae47c481f012881e4eb87eb207809e53b89fe2a7883e069a1a6376966e8cda156852997e6fda5261fa8ce667ca406074822e86a825282fa45691890e23de9111376c09e53ba1a6875881e27f8a9e2308f2a23d8dd93cad362163941e50a94023cc9305376cdda1639361376d42a4f389e25259305223cb8653f481f02794ee27f81a62078f2a012888e53b809e875a1a6207a22227f8a9e20f892a391a36a0698bb2460953a7dd82761af8f9a35c8dda4268fca4258f7229889ce230897a3548ce68bc874241a983d3e6d7da3e697cd460c2761af979e61098625f986663e6c7422e1a01d207c04a22394ee027a1d686981a629889ce24489fe29e99f2901827209093c22078f9a160822e039a55e13f82c282f91b2165918154ec6825e2481f5e698465f6881e9aa508b095a22941acb8a5a14f9b4bd97ca4de4cfb6a5a35d223c88e53b809e06989fe33e8f2b160822e08d81da9584cfb3ca865e22394ee027a1d6012827686986be273892a20fa36a2ec8cfa5e5897a54ea01d33ed30e4f58cfa4e44f2b53b809e875a1a656e888e01282761af892a20fa36a2ec94464f897961d0a01d223c09e53ba1a687589fe2a788c267c888e3ca8f77168858e4bb4f2b29889ce2448f2a3dd996225e881e2e293013ddd3864bc8f33207848a2e290693cad40a4e4881e658488f02794ee875888e168858e59d488f53b809e875a1a656e99f22738912511937634881ce505888e4e740c73e38f9a8498f760318dd93bfc1a6873454334885a218aa14241c907e4228efe3f28f36150896a0cd86fd223c2462338a7a8c884863ca8f320598fa640a827e223a5a96e5c47e1bf5a9793c8509191c64684854ef0279a9650e865e869938e4c29a7a1689087189847e8964d1369e8d0f70aa32125ccd123438af5259e2020fd418b2068fb1027c04a) (ReplayFast.packedGroup 6 0x2e1812e04c93ce82a94011ede0fe4b445eb166a18505bcdfe507411350881125078dfe50a41135089afa506938a11d93ae448911e05b89c227a89e2862929a4f39426172a23235b93ea5eda12241c92d284981d6044942a18e9a5105bdafa17a942605b93ea9129afa50684764eb8e3e2a893ce6a0929a4e2a29250a936235c866a16698422e1941d17adafa506938a35b862e1ed92d2091a1224faa2324f3941e2fe8b8650a867662f897a425858286fa10e17a8da61298ce614181a65a69299848dafa0124f1719ca1223c5a3cd287d09686fa1211edc4764eb9afa506942a3478a764e28d6e448911e85f824a54b93624a6827219aa0f616681ca06081b6425909a428984299ba1be8438ea61a997b608493364faa12288c8a1e4f387b63d55afb6be9429893c5ca1c6610b06da66d6bedafa38094216bed41e4e29afa4d8a0f64288fda425a10e84293ea93289da508610b05ba10a50962071a98711402d00a4c15afb11d93ae6bea20582ce0b29335afb07784764eb85be4e2a17e069a19287492d289e8a0219da65a6be869e4cd6207881929988ac4764eba2070a8a20578cde324b4620785f92d178cc2a25065afb0699afa91f92d16bed38a09194226be9426848a1be42598be50a5afb11d93ae6a0941a50889da4e2816e4fa8a5a50a941e35c8d1e90757b36be97b278c612335b862e17b5883849941e50a98825085537359a2ed11dd5364058dea11da4524b4501711d92d22a29016509942205b804a4fa50175088d8e11d85424b4447711da2064f34477508941e38c84764d8a23227e99f24fa8a9e50088c250aa12230c909e40a9015881d4225078e3211d9362348858e861904e849942a848ce320928d22194a2168ab9a7a4cd94264e286b205ba22911dd42207ba13e820a0fe4cd863a50a938a69e8e064298f36875929a169847684854eb11e94e9044c9fe88181120a3447711d9305884c9fe2a75d038848fcd1abc6ae8a95537506a44e0a9a38a4b44ea307ba081343cd7e095a51905bd42a508941e05b93ae1218d0e4a68ea28e2a5293a8cd1e383a23227f93ce2a789e22e188c223c940230c8d4e32f86de54d901d343d42a5088d1e507816e4eb8e0e448911e16982aa0a7941a4b4a2324f3a186413a12669ea2164e293361aca4fe8684caf343a0f505bd4228938ea24e2941e50a816e6a0941a38291224478d1e069a47e09c92d22938252093812662f8dca011909a4278bf20968fca40a93ce74088ea1608cae08b8c2a30c80a67e69401893cce63a8938a05b9a82506941e50a91224478126893824a09ba0be4b4825a19d93ce1339421893e11a05b4ea3869816d038c1da038a0b9133c9da3478e0a2e184ce3a88d4905bd122447929a05b938a35f825694492d20a8941a29f8e3e86299062618f1105bd29a93c941e50a8d7205b92d20a8941a88c8e3e50893ce6bb8aa637f9a522e188c223c909a25e9402893a51f082a23905bd42a35ca4f25079122447a17e91f8122049936299b816e34986a6834933604b8c360dc84722598de593cd42a947938a19a867693c651f50a9122447a5124b486828eb9361946cf12641651391f869a93fc12699b64f34b4a17e4d85c2b70aa0f5918e00e765a4570e99eb5914e2220a79299913c2aa4a6644b01292d1910cd6637c8dd590fc1ee0a35cab19c9ca988fc8ca933a23e3f34fbf1c98fbd0e2c38a1a5838d90dc42622a8c59906c42e2d98cfd905d29a4c180d24f347732cb87718efc84a1ef8749638c876963585f265855a252584f61798e26138e2e37f9859252c94a0c580c226f621b479925638792511fbc7ee8ef4ff73fd82d91b1e21a1b145433878541005c02600580f1902e40a3808e1a514640b50e8dee50d6407009801603a640353980a68a981598ffc22a1ff80f52c7c7f22ec405b2c7805a0b663df2c282d97efc3220b647171a485be98a84ba7ef87158f0cdfa86c63bf2cb8bad8eec6a69145a578498f7e30ca21209e9a558e9c0a692a638b092a1198a6c1528a6637b8cf890981ae06a4a2636f70187c67f8401f00e801e04a635f0188f422ff874920dc83622f606f00a8036057586331f8c9681b585f61798623838e3a63a58636368e1263d584f6389862380984d638ce0638c8e36638585f6179851865c8ce944439325283162d9880d045c1160e45c2f3868dee38598e1133c9da2e184ce70b8d49044c23a08d80a601a81110e0c1160e0489f865889d8d6cafe2d487ca3248b998d2cb063f7a3331d2a32f3d08ed98c8cbea0e3565f095965d8beca86092a141884cf7e849a2118bcc9ea1698d518a4c6a28a2c5be1c661e3171a1e189dca4e0939cad0fec2e60fe48b722b88b61e7815589ac09a0f582ed892c24a0a447a32dc87a1891cbea0e1623f29c8a5a8db62273498e124236217196a3d55f9cd2216597e5884c89e22689768b848a3378a19622862070758295880c7c61d24c5f17d8c5d87fcbee0e261cb35fa1c984be12e14161f3)) (q (ReplayFast.packedGroup 6 0x52be13652c45eb877a0f64268fca34994ae17a96fe425a10e877919a29990915bfd09682da1de35c919a1a9978238f9b1e2a988f25d2929a15854af1a994ae49f9a824d154af877a0f64268fca349919a1a99342467c9ca2e19e35466d76e87786a21a997625bf919e466976a8f3a3c284d94ad8f3cdfe5d963c3349a0f64268fca17a976564ac10264aa4a9877c6a61a6932106cc1b2877638f5db81115ccd76e5cc47cf34e87cd6c7c6a631686a25c197825d6986a8628e3e6c789c227ea31e1df97391eccd721ec42df88b82dd8d4c2064d562ef172a045734cdee68c5b3b8bb9cd20829b398bbc2060809be18b8c12e83444bb0988d7e1a682921c6861618684ba9294a232368c3228862c32e198418a5cb8698d628b1df88d630ca38e94b5a471a7a2895ecca52218a2dd537cd1e16994de5ec54eb19694e9256c1b2256507b171a3713e2d8ca42648c71df88c611e8c3a6918f8a41e43ff2338bf6359a3c230c83fe41c6293075a09189fc1528a56277109842289251233478d664484d0b0738fa91e8cd0a1e8622b1028381880c7fa24261f31a7a5c12acc0562ac5b832279b81811c1a68115c8777c9c860f89e4d871c54e97844bb13784b906ec6a606e61c3868a47e1b248b7092a66601d8271058c8b605847e721b87e52cbcb2e8c961b7106a59d852c9be157995d848cb520d08b9a9548eb182ac0ae8f1831603c81de870608b0d0a089785c066040a5721099e1677d8129822cb521f180562c4a34a3f78bfe9554eeb0178ee97ffc0962d483420bc5ffb39a805e24d819578cc0aa08780e9785c41e9005d3f0ca8b52026a55912dc16a12d4e972d482ed065ce960654d7b3078c1a35ea079064c936017816a332819117bc62617b51b310591b1746c06603b5d0338c804972bcc3e8b04a237409581225ce0227688d228888963df8f863f3909e2a48a0e6944a232768d1e2888a0a423496f3c0896d6ecc1aa91f5b0b8348a8600c803e59ea13e057413f88481d683488fe076813e6bec1a291f5a3333d8d1e9034f4734581be2578f4621d8dcd05cc17230f8fce3dfa1268b89a316b2c1c63ea4daf89f8dad62bce3e2a95883075a459112ddf6112a0ad61de2a208e57e74c3931a37f93111f8c9be1f882392c1c2ce0b1856d2accb0688049b72ac82f1269c9a626389b6266a43a1f88ba95edd7b673f834270757b70b4835a70742ef0bba5522e557b33818d1e37843e78049eb60f99e255e6ca6633da1c55bdcd8e150569b5138df650c41db076a315046e0ea2f6811a0e3568738f8719214c742214403b00b803a05746230b382ca188563f82d8f99589c0ae97156230758289576d43e4b6854251051f347c92f612093b550ad2c2509c04a4e9541b5068bb5508cb8e4f6541f07690352d0cb424c498ae2e39875506c04a2d054032af97994fad4c68b253cf0b182ca11543df17983de14a96f54ebc1d272b48a7229962630e963d229cc3e30d96210a0c282229536309586023aa53374cda08a7f98c667fa53377fb9ffa324a0054c1d3068f895da793530774f9d8a0e79d19264c1de172a1d2864899299752d37e59d960c89e254a6c18291f522726ba275447c1a614984fd402cd1e5a198bd353c01a134497725d8d4634f9ffd25de016350a001227c3520ce9cf515cde160c89d8112ee53a1c38dcd11dcc32227a2e50ffcf7e849907a25d8dd505bc70e15c4113508942a05b900a509942212e929a11d93ae0448d4e1a493621a5933618e83fe620904e8d4a08d402c11211d93ae353942a50884ba4a686924d881ca1a692d21a59336852909a3c09009353d42a50884764eb83fe044871a4c18d4e4cd85be4d8871e1bc911e4b497e63c0909a8529225447d3064d893360b983fe508811211d93ae098828e265942a19f97b237b8e02509a18a5064d4f11d93ae0ff81121c693061c78466160942212e929a27a941e2e2911e4b482620a3a3ba265942a5008dfe353a2422369419447d42211d93ae0ff81121c693065078b8a16f936212e929a447922786b9425447d4223859b0a413a12686d942912ee1a604443ff044a1a64a697b650984ba5ed9426508911e506941e2e193ce50a8d6650794220ff93623488dea67ca23250093ea448ca6a489511f04484764eb929a448911e5a657b74a6811211d93ae448911e38f941a5a6c2a24b4938b1a6a10a91f44bb11d93ae50a8d6650794220ff936216689ea3488dea0448d5a610904e1a0867e84992d24cda2e6098a3ba50043ff11d93ae044869216f9ad612e906e18383fe077857634b8712100a1f10ffc11211d93ae1a484ba18385be41b83fe14087b739687110ffc11211d93ae0ff8abe2b5a3ae34643ff4a6811211d93ae0ff8e3e6b29e310ffcce604494261ed942227a811211d93ae1a485be41b82e212e860e37a938a88a83fe506538b04484764eb90571a484ba18385be41b84021c443ff508942a347941e0db93366ec86864158c36426909e3f28ef235283fe) (ReplayFast.packedGroup 6 0x59e863a16389c227d923668c9a0a49548d342f81720a1978247544bb3e0909a8a2417342f817258c828612e90e9225e14e13e895112ec69a924a0fe12e803e00c815e00880ee2a2914a4468ada2b288961058bae43191262418e3a1f09c1d225c02200c80ee2b68aca0c58bae43187c23fa44bb12e8ce61cc8dde48184ba4528a860448cf648244bb5d890b6044914a85f84ba29589da4a6894282d905282390dd05cd0be0a1817247292160a190be05c914a44681d68a9a0d218e812e23491ce22591dd234d0be280977d05cc4ba452911a31888d247e8d1e5bf91f629799e626589f247881728249195234cc621cc966e2344c632a296fe392916243e91562bb8aca5bf8d1a04484ba4528cf631882aa47ba1a645951ef8a490b5318d11a2b98ada0f18c3e318a075405d01648044bb47b914a3808286477914a3808e1a37a84ba49c521b29f873a24796d5485c2aa45a520b5f59155375cc323498dd5481c28643a51a32e3a239464e0fe59e518b24d9cd93e2cdf649b42870a1914915ecdee496428715e82863e2993515ec2863e48579449d1262e18b9246451274828b8a462502f48e8cf6498501733d92113e2c73259b828615e911a3e491623478d7209187321ce913204489da2958e02244a4a288f98be43488c24439096455887a8438cf640b4eaf7ab9e620eb9d2d2aadea279583ae748428715e85d224780320a18a7e42f824a2a4d4f68628996594463f29799ca424428742f863e2a485d20108aee15ea17e134824a2a18ada2b2803259e8ba60c582863aba47e86a84ee2aa870e008803203a99412aacaca2b68ba6174911a1cc802200c8dce3be80ea92389063e28aaa48c9f793e2caca2b98c193abc5d20928a8624794f50a1c57a85f8ada00c83162a4911a0a18e425d499e6397871a18e86a63ab91a10a1c57a1cca17e2a18a9259e8aca2b68ba600c802203aa48e241a2fa0c58ae6313873a00f8f8a0a1815e1c6912636d88793e2d76e8be8d62397911a892863a44c8eaf38e91623808d1e4238e3729581112aacae62bb8af22b68aca58d8aaa380924d2a4c57a00f8032265a0d252da08118fd63215ed0fa15e914a2a48eae446913e38c913227e8f8a42f90de38d858e18f90b643781ca27aa2fa35889fa1cc8736458973a8fb984242681822de8ea63f3e3060844f8b5c290bd3abd13e740921a44c4e3b236913d38dca864054a9343e8a922344ddf27ca14d2a4c57a43e8a025df974515ec57a1cc966e43e8f8a526966a234c2aa42d457b43e8f8a377949a4468ae62bb8af22b68aca15e920248e96362e18c4e3938e3a491457b43e8f8a377911a15e920648288da38d95823f3a12669e921515ecf8a43e8dde3ab911a6168e3629588d22a48fce8499a7a5268906393857a499585b3e2949a59ad66a2bb8af22b28ae62b6924e58d911a4968c4e3938e3b30ca065377d11a497925238e88da48f95823f3a126377926d418c1ca418501707596793e2d0fa3e2914a44f911a5e0916219290b630c8e3253791013e2d13e45290be43e91020a7911a42d8b86235877e38c8a721cc89fe59b91624059a7a34789123e2578327f977f0759b095ded766044576b7ad9f2a0e7a00d5d9c1be25745ef19085ed5d8c9f2679575f6a384fa673575b437a17e42f563307596315d5c526141563300f803258c523348c88d223693d55d4cd7235b92715d2c58612286fd377c64a37757470a990bd5d0c12e72b573f072a38683d573b83d936a377cd7230c8ddd5cdc0d26fa57331cc873a21e572f29f8256850570b00f803207ba13e057a0d15bfcd7e5bf46bf09586bd5c1c9f625456ff2a1826285056fb29f97d5594e08283486a692a495b27d895958ce2a683494b71a9815d52cca3e28c89bd52bcbda95052eb5dd864260a51ab46a8e2a63a51ab966986e38698592aacdea2aa91aa825963249951ab70b98fa38b98ed469c41633f519b2c087c63ba45eb02087c112fd76e1a9933e1a9934a12f86a64d044bf1a984be46685ea877519b27689ce5d745eb18e8dfe836909a3f286a21a9931e6a592e912fc6a612f89fa86293465db85ea1a886a618e919a4da977e46991aa5d88dee2739a3216694ad466e1de35b919a17a86a21a98e1652c970a5da97522738a6633d8bf6368907e3f29a9659654b317a84be46686a618ea2b2425a0b652c929a3e654b3385974644899f25d544bf46685ea12f86a618e97365d0972e37f94b25cf8bf629a922e33d973152cc63a87784be1a9974217a973637fa0da4268fca1a896fa86289c26a59651466c4be1a9a2324ca45eb12f86a617aa2325ce45eb1a985ea5db976517ac6a612f85ea5ce978227ea18917ac6a6299977a1a997865d28df28778d7212f86a21a98bf65ce970667c8d2647f975912fc6a64d286a64cf85ea1a98df237f97821a986a217a8dfe5c18d2637aa1de35c8a7646689ca244863a6a0a18a52d89962a981ca22d88f261a84be5d645eb1a886a64c786a617a933d))) (q (q (ReplayFast.packedGroup 6 0x68a835635196ed16cd90e0d493190a3c28e16bc29a12742e30a69a0e00099c61ba82e216b8b66970990e0d4964e30f968916bda2a351984a5c942e368386ea30a80026718a3a26688be4129a2a35193b90a3cc2a00099c628e899a0a39a161c29a420b888be4129a2a0d58d464c442e30a680026718a4226882e20a2a13297542e30a39a160a688a6261870a8909a424ce8e02566428f30a829a2908a3e268863a186828e0b8867216b958e30c959516bc0026718a3a26688be12ac10246c42e35618c36575429b00099c62908a3e28e899a268841a105841222f994a685829a18684aa09e95ca0b895dd12ac00267184121059a16652827a00099c62488a4228f841218689266839a161759a0213482fe0be89a2105829a2668a3a10688be12a95660d591ba6e29a2912ac9a200099c61058a42104829a652841a68d888668882e255f83560d49a2a64382f31fea5610b8c002671841a68d8416652888668889a229084120a68c3255c83560d49a2a211990d083c27a49d41ff3509311028c7c65a8400324682f20b88ece3a184aa6878062028851a68082ce0008646643809607f40030c882e212a9a1e018994a3fd9a3600080a21449a0e083857f0eb99f9083c9a208397e669044af6909a2a351a3f5083c4221c286c507fc32295b40a368382e212a9a1e0188eca3c383221b984ae16c85ae65981fa082820e07f8076028990d15ecb2a8ae40a329089a226180a268a94e603d828a1fe8a9e95140a33b38f4e3b08cc61609902243a2aa34d808e028809a03b8e6e65287a682d86461d2997e1d344af1b9857912aced23f18ece3a18322246807e12b9a2212a9a2a01c877264387a6014809608280dd12bc07e24687e621b9a2a8d1876a2d49a3e1e98d422e744ab246877668b807e2d48c922e68b961e98d428d99a3d0b8c91a0b8891a0bc400324680020bccb222c59a1e1dd9a2d000c0023b68ec624682e37ef80626878776002d1ba6834003685851e0c8891a0028e623b080028aa82f268a8aae7ef80620149a1e01c990d000c32224680020259fbe8f7990e2c89a2a01c9a1d002da0e685851e267858226882e215f83222908a3e248892618684d268085d612a84ae00289b5191c0662478926040864546fd1ba66b83aa65c51bb0ee83a268b51b7261a6c946bc3263c9cb569608f2631051ab2af8ac231451972468a51055c03200f8155464d1aa3848e0237b985545fc9ca86e4553154855652c517b4f188e64f44e1346a8e123818dfa63951775128dfa51351731809909323d33a11e942d31acc6a7d08c8e7d24c6b31a8c767cf49bb26e985d05bc70a05b516f015a3493cacb228d74e2738c8f292c6ca6638941932c6819145acb128ef5167383a215449cca661847532c88751448c446871511b2f3a1513bacb1a3ba4c5f10e8c5d2d2cb4a05c411f047a1fd437d9f605c4cff10b8cfe2b4a5410dfd3ce0df43072c18305434c9ce7354f2b1688f29431cdfe8ca4d5f2338d5d389c9ce68e409f389809d1cfc73e4a84fcf37b922d3e4cdfe8654f8319795391d4c0621d44e4b2d9a1f297b4e3b0bf857d377c0ae86d4dd71ae84be1b24c6301f877621da4be8e54baf7d8852a7e7432f0cb8bae82783620d79b8d2ebc32e6df9dee0d99e0d0cbc32e2eb83320cd9be92ebc32e6f083427c1432f0cb833e0ce9bcd2a4ca8629489a20a349f32329409254e4d24a748d328080e608c47db73b9d520fc9c5115ec20616b454335096dd139cac68a14477389865a54d42870a18e1a38092710a1c57a49541730a1817211d9936869920511dcf9205c428743e828605c914a15091550a1c28605c84760a9913111dc17243490f90a1d6fa48141c32e2848232f417345288d20a1847645a84e647285a642fa2fa35889ea44687321cd91de381817226581c207b91ae8fb91da194a11e0608c32610909a5378b7a3a98fce47341730a1847613991ca45291de3818d1e42f824a05c91d6234916a169a2fa358911a820828a18e812e694909a3f291da861a196473a23247444e742f828605c8476475824a2a1891e00c8a9111dc8d205c90be2a1914a11d91725f59256139a17e85891ba2658d2216699e648d87da060857a8fc47db91f90bd139c47605c90be2a197d6495914a234917227a91e688685a613991ba34887da27c9236254875d27cca865f592561cc895e3399ab2254e17249647db45c91ba34891e6169a21a49581828fc81be48d44e783f90bd11dd0be83f90be098921a234914a4468952265a2425cb99e62a78dea35888c2391a482868812e060847645e91be49c926249089ea30c8dd6244909e8c78f861dfa472484a23248a447713987da11d917e6ae916d1f6d1c26ae91b511dc9ea348859a8fc924630c8476448a4c61df921e88c9015139c4e64da902e48e91761668a661f6495342f803e00ca09205799fd234d0be2a181d6234895227f9191254d0be2349aaa07581722a1914a1ce891e479925a381a0fe70591ba) (ReplayFast.packedGroup 6 0x591cd1e29d8b8612e877e63256331c1870a7be5607348858e35655d7347a3d68679a95572cb9262155c73509f191f9d1aa1f955c31df940932fc8d62e18cbd566c77e3ea84b9565cce699e4e7738c9a9639d97490b6cb220b6447b11e9166196a25932fcc3232f901e3dfa1268a2559311e916630d89650ffca6a0ff511f172911d167c6ce16754f731e94f5563c9ce73449bb26889b955cc3428d6516b0159169554c06682a47e328087e154ed8128424dfb095a1c90ffcdfa0ff54df37f94dd4ebc9ae4eb42832a08281520cd7e59752eb52092e9467ce1646755372c29d3d53dc3ee97248c738c88c553cc0ce5ed54cb22183f23c946238ad862152dd44e383943d1ddc47a4d2462309886b2188877552cc8b205c4baf2eb9e11526c5b63055483196864a5c4547b20d88fd51dd5c21d095c54f3c8f287a5307053967549cdc2a5d2526f60185625fe52631ada43d3e7cf9e250525b2e398c1495cbfe2fe98b1491c74258146db7f686da7e5524311e934148ec86229452375e2981e5e297ee5e288d660249e723589e548cc98680a407301c887948bc15282b506329c8d221668b86235a1861df904e4188f7e92c522b83ea3b1487cc022ff98c5486e64e24052172918a4a1854a1b2918dc1184c24635c86761844a172868a15468c8d68a54ffb3fe96e92dcc36a0d59b651e8c7a22dc8d31285ca168c641331a1813272b49e727980d246852130ca9e0547ddc06765835a80051ef473831e0c992052aacaaa47d83a247b51f747d9d8116ec3360f5848e16e520b0258b5291e52076f183a26e65203733839673251fb35f861d35dcd7613451f72aa839a75151ef7a883967c551e79a091e67249f29479e4220e69d5922bc7361ce88ae05c51e36488dce86a872139cd30639c91e20e683b674a51e375383aa7434e734c1a3e20eea5d9131c4c639c51df0428efa8c88dc5476c10a0e2517f298917d475c0622c88ff5474dcea73b839a73d51cf4739dde0e59df1473c3ae0e89dd53c8cb0e3c851cb0f59ddd470c13a8304853238885146ed1b686251b346c82020819ba146cdb360829cc5410cbce4105193042a32115dc9a226785751f5e1ce1f5516f2dca5c13fed6e22e196a53c3d30e0449aba4c64ed355f957255e9aba55a4e7f13fa4fa09c802a61f4ad72b58e7d3b3d30e23992fd1dce57a1dc96453b2c5ca03d4ec33918aa5184c8ae22c8c2a04b86123794e5f194a225392c8f22a94e2b2998d6637e85a63478cf689c875d167cd3651e859d388de927a58d3a7a2459f16785865324e13092a2b68c59b2d25cc9728958dc1374e06a37482aa0a792d5374d3b236bc2a24b04d3734d948251e949d34dcd36598859a5a44d37162947a59c4d2b22a88fd035c0d63b5a5a528acabe64c4a272cc8ba5215ca2628a8dae2154c578ed8a9d277c9de39789c6274953126dce2226d4b9f6fc9ba61799bd52e5c6625644b2b7009c063649bfd2abdfda7db85e67ad49b7239a0b279049230c99bf9243cb8a80042ef0268b520f582ed229e4ee7d9481365d81711f9c8f220a8d291ddc6b28d8438310d83811dcd65a1a095511dac50e36f9aad1d3e23239046eb6c19b123509aa11b1c33616e45430d88541111cbce2cd8dbe30544431538442975431b2db84460c64193268898608e40a3246899a261880e204886e02240030009972149819268f86c600099720209a3e643899a261a0ee13b87c26879a062cc9a2a2038d420da80a11b1c00265c86c68419a291b1d966000997283b9a1e24d8192268898608c899a26181922de880e6439a1e1f1891a08094f1064c192681800265c8a4228f86c613e9a3e692a5ea2af8b3e1389a2a6838dca68b9a021878d4236796ea60d833e18985d6671986668580ae970869e0c546c76598192681800265c891a692a5ea83b8b4668a9a1e68f893635096c60cf99c695da3c5064c00265c84f268f84ee6599a4a83b8b3e1359a1e68b9a0e6808d9e06445bb2d4a26916ccb0a0ca8b522e645af2908271002c3da60f400300084a2002457f3b68ec68f744af4648e1238a985112ac98689042e31f1916d0a3c87230740030a38ce600280026818a4228f89861c0870e685861a6908dc28909a0e365892224985be1349a0217598390a3da3e0009a06290a1a9002d9fa0eb9a0d000da0e15f800267182c6248891e0a39a362db8dde64380520d485ae1b3800a2f38af62be8b262cd82da68a9a3e3b28d423c3820a16e429b2f38c550a3c29a12782e20a3827600099c61c29a1609e84aa65242e30a38c2a0a68002671858228e899a268898669085b23749a160b884ae4128e4a65288be643823a0d4820a51d44af2619a428909a0e1ba828e09d9a2a2c283562d38d4631d8b963fe8f0e12b428f00099c62668a3a30a86c622f904a68a83560a3829a290a5d6127a13255f46c70a3829a1d3990e0d486c51d3c28e0a68002671a5c22d99a2a0d586c75af965a30e96e516cc29a00099c669085b29708b66)) (q (ReplayFast.packedGroup 6 0x3c116003805a0058e3a76540176ba9ae2016806604a8196800810e04082529a69eb60179ff200588de28aa2ce83240172c29ff272880266b89aea8048c7a22183ee2f290123a680160d5832a03ca4067e59e26280821e1f740172d38b9a1e98015065cb2635e405f065805a019812a0409ca2043a69a7ad8a8a6b89aea88084120178c1e240a002936a64e7f88dde0189e262d4857e3ac4197985805a019a69a479405b9858059037c8863c9405f35e8129016c05e80091f60169ff27019ae26ba99460078196202807e2ce8c628b787922f4a256308405f0169ff27019ae26ba8b266cf8d7a16d826e73782022a288de04a895201f8a026c38805016dc06765805201784662fc8a8a6b89aea23089ba24289023078a2a1e9878e34a9eb6037a0022c2805a30aa4762f3a33a728a4da7f8880e2708c520f1841a789a1220b88cba943a4c9016dc0601487a61e39aea6b88d2a30780de800849e2cda4da8058dc27f88a46993810204a8076737805a8e69199127dae26ba8d7a306812a16d807601f824a92388d295140df6b89aea2c9a33a6cfa01216d883609b904a7379e260f98202025a5a63b580dd017e61601741971f292f9017d1e69a6810a2178076868400f0038066127852604aa0ee80580169019fe21e981fa0699cde24d8eea0178195127c49e76547df170995d104c0666b89aea880a0020d5832a104455f15789bd127e00e019a69a91544137899f9602b816b78c80f21f787f685240938039f2a0ec9d95003c116701884a01e8cc6841a00210483420da852683b87c27899f968059fe22af8e5a13584ee1c980564699eb67db9cde72882ba03f816a466809200344137018a8a803849e1e9a1068008afe01ea69a04a9eb60409ca21049e2684883e28229fe22f88c927fc4be301e812a0948be209c441301e812a009a69a6b89aea14987c23738abe2b08ac60c58312104a146362a2dd127c07a04a81027288092242849e7fc4cc7212807a9a697692add906477449f2ad849e7f8805694d916927cc9f24fc484b8038116765884a0ec9f29212dd96701a00e6b89aea0e99eb6042884a0c9932d212e00e76583a67ad9c062a2884a3319ff29a6807e7f887a60429af2804890221f84962ef83c610284027289e2646ba5823ca8ed9331c7a60e99eb60429af280480526b89aea230927272880920368e82331a5824cbde26100823d49cc10a6bc903a1028bee8dd9929212ca8a212890a7fc484b2129fe2487c07e9a6484b127a00e212969526edd967019ae26ba91f60c983527899f96240890a2d98b1e26e878e26f855e13994cd45ecc669614e3b2cf9a4934acc1e8c0a4de9aba4b62174b2f1ee8749237cb2e23988dd2cbd3f223a93c5127c7ca1efa0022cb9fe1097dc0676591f60c98b2685d9e25045c25e1278115323c4e273748ab841a0011d9dae26ba976a198c10a08f449f6b89aea8c0921d0c6c4da868425f09781150a0c31a50b425f6b89aea8c08e39076c10201d8129075c06653941171d99ae209281d68908aa626589ee27ea0820a2a36a7f8966234a81520a0a0120459eb6076825e12743d305f8045097c3d24cb81121d09329076e17e12fa5d60f941172fa8115075c1da1d9942e097a29a07593b2323849f1279f290c6c6624fb425f07593b2092825e0548319198c8e245e431b0a4863a4e3943a4d992724c2425f1ae9fda4ba831a591971d076d42e2409ff250193ed075c6ce07681d685f825e62a97fe62798a25e995023fb8b8a5ac425f092a3ba075a17e50c825e7fc89524d9859a594425f092a3ba85f86ce399825e8929fda91da0120c68c365c4866a5c0431b60a97be1989775097c4be50e8c3680488aa728828a07a831a78983e20f59eb69379f29075c6ce07581db2409ff24fb940639998d9075c1d609781da44c912a6be54274df80d24bc52470698dd1485d8724c4476756e96725798dd21d992160a79619485d4264ee4767485a2429358aa251889c21d99fe2583947649185a659d5247585924658a547751d95cd59dc64a35c8bb661052179358aa21d99215586d2a60129291518e4d62a8876651855e756e967659c95e62a8a24227ba36a2ec80f6800a36e2d0804a4f655e757998ad583d61a58b8742583567b01293fd579e2422a88b1e579567759c92d64fb804a8fe567388896764b5967282156776b89aea846a19229380668b7567301293ed59ad8220dc9771518dfe251694621d09455598e0e223f9ff1597c64a4af52174859fe1596ca6a86c55e72eda00156ece3a487d21e307a00d487e4d62a8a36a7f895ba4fc921e1d08c0262355bb2fe95b938ecc1e8038e3a6378bfe62955e32b18ae230555432fa8d89485d5e2579482f5f497de33d97e10e2c82e83a838a4854e3b2fe8c026274d2f34b8e39543d50e5508c02541550f2fe8bfe543565350e938e50c942e4c2933a27a8b8a72a564f5938c3630c9719593d84630f9721591c67219f9791285cd1e30c96461df8a15) (ReplayFast.packedGroup 5 0x7f683c62c58bbe20f9ade6b982ee0b592d2211a3fe78c9ff290e8c6e2218c42404900e2c38e923f882f6301852e14c852a0ac87ee7f842b30ac87261d4874a3ee89ca33c87aa35a8ccd0bbcb162ef821e7f8826621b8c6e7fc421f0188ff5016e0128038bbe003883e701821e0bb9eb60aea1068008afe2d3a0ee7f8a36e01680563ef836a1499f9680584d63329f6d0bbdc068038bbe005800e20f8e5a789a1068008afe319834201682676b89aea099421f7019d9608782ee789426721b82667fc94ca72842ef804832680383a67ad80522c582ee3fd9ca10bbc0166b89aea099c40a198421f803821e765405b701805a7f8421f0e99eb604280161009ae26ba823d037c416029a4aa77da571024df6e39a8cca2ae4017005a616024401700580de7fc80927ca800e765821e8008caa4799bda10f88769879e267289fe20f187ba54d421f02480162f3800e2d691e6446843e3be8d7e3138dc282ba099005c0de7fc8092005800e22b8e3a8049f2a20f9ae26ba9d9647988767f880622c8821e800834e1ee874a7dda589087c86a3be91722f682ca9878066087845e02982663c48d7e854421f2c982ca98780ae97ba41a0198efa099837d037c116024c2ee7fca00e087a0022bf9f2a325809200580de1049e260cd8b525da843e72886c63b98fc62e687ba10ce0ee7f844132dba5c210c9769037c21e0bb9ff27caa00e8008c9602480168048bbe5da810a1049e260cd83da0379ca21d984361c791f1104c8ae01b82c202b80461f08abe05f83150bbc21e0248016003a00e8009f2a325806e20f9ae26ba886e2189fe20bb976a0429bda10f9dfe2f99e26728843a0e386c60958eda5ec8f42182841213c84ee8058e6a73744137f69e267db852a15b93690bbe00e8008afe7ca8c968048bbe1049e260cd976a1d98ab60bb84f213ba016257955d0bbc10a8049f2a78983da80083366b89aea7e5849e728845e0bb8f2645c897621f838e13e94c65d7a4c1127df2a10d87221b6968d104c06e7ca80ae03aa18e47c421f005a5ea024405f02b82f1005c05e9858015045c872003405f80380167019f2a5da81167fc805e77f9bda0f19e26841a0023f7a55255c405f804a0ee0174117701800e20f886e7f8805e8049dfe6f683c678982e222a405f7f88b12701800e20fa1068008366016e36e2ac9f7645e4017701800e0249f2a765834a014883e21c88767fc9fe22c887be1d291e63d48e8a96c80da728809652b9e25))))) (q (q (q (ReplayFast.packedGroup 4 0x804800e765821e80080de789887221d80627fc9fe23d38c7a1ee8ffe16c40632c2883e21c88767fc9fe20188b2d037e012087a0022d39d962c2805a005800e20f82667ad887221d9ff27f88c7a01887ba1d28f3e3d38fc23ff94f62e69ca203791f5099c2b2016421f765805a8048016003883e2c99576789821e0f9887221d9ff27f882d670189a687a826612592d27859ca222193010b5cb22018832602587be8cca5690acc016100a61d099c4961289e161c08461087c05a0039ae26ba8bda8548d0e3be405b8048016003883e8038bbe016821e7ad82ba0e99d9601ea1061499a4a800a01683b8abe2be8b4e7f8872609982b20249e250ace00e804a00231980ae8f183161709f9625d943d099dfe21c9a00e804a0023198dce805883e0ac9e260f98266023809a03c9ca277d9e1692a42b38f1895a557421f8038bbe20f821e97a9a4a396a0ee8008ac22be8b467899fe22d3903a80582b61c99ca202683f209980930cf9f9613b84d60249cdd099c2b63198b4e2efa56a3a58eda3f88fba33a8c05087e00e2ef9ae26ba9d962c5810a08f840a1009ca278982b28008c660ca82660879fe10acdd96019810a6b89aea08f84027898b561029ca20268406) (ReplayFast.packedGroup 3 0x23c05a005800e80382668008afe20f80de7ad82ba2f1821e765808e149a0ee8059fe21c980fe7018dde7898b5202440ff83b9fe20d0836a2ac9e267e58f3e44884ee1358e627379f6e2ab84b5023c21e76580de7ad8bc620f808e7018dde7898b52125a0ee7f885268058dde78980de7ad83c6785842272880fe3ac8eda0638f420dd8e6a3238aad023c21e765883e0239e260ac9ff255c8ff23d08ab210c42b30379eb620f886e7f882e20f8a436728408f033841a2db831283b808e7f8a36e2ac805694d42670168016803a106765821f91580df1039dfd016c05a985805a)) (q (ReplayFast.packedGroup 2 0x380fe70180920459eb63779e26765886a0639ca2087a0022d480628cb8eb1087cbce2c98b5a26988b2313418f109849503fdd96023800e03f9e260249ff2025805220f88767f88b221ef9fa1045c08e0168016103a61d03fc05a0238016003841a2db829a20a809294f8311024c116) (ReplayFast.packedGroup 1 0x3c08e985805a005808e0039d9601880927018dde789832a6bda001024dd962f380ce0c991f60979e262d6904a82ba3a1018c08e0168016))) (ReplayFast.packedGroup 0 0x8f0ec9ff5018c0ae0198169016ca8e50b401745ca601)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,20218437193225),(3,67174460),(5,7825388855975083),(7,104611),(14,27694548623),(18,8812358572575),(22,30098645073),(23,31327604361),(24,7825389793922697),(28,4259610603434644617),(33,32936921749),(34,28507736741),(35,8319468705964581),(39,12956454058762305),(40,15971291318920),(49,1611509854265965989365822),(53,1024624368480483019780),(55,62743211),(56,27026076295),(61,52506761),(62,32140284620),(68,108628),(70,8812409389675691),(71,53304491),(76,1182883747329690066463),(78,3500961729889246852),(79,4060431046515703449),(80,3735818307338051204),(82,3735817413582200452),(85,26218151055),(88,4294759099380866698),(89,211743),(91,4636503600351501995),(92,105667),(95,93843),(97,17345794075176),(98,7519155002404807706),(100,28368253576),(101,8354737674623115),(104,6836921314907270),(108,28636689046),(110,7507628783387807),(112,6633810581368905769),(117,39919241),(118,53553807),(120,41756302),(121,17350252669128),(124,6838365632402564),(125,12528190827145),(127,15731028520),(131,10878094946319),(133,10911423485731878),(139,24736245896),(143,15283955259018),(150,27017947271),(154,33885641444),(159,10066995192540174),(160,15420595683409),(161,17347424092793),(162,21381065870),(163,66181841),(164,25543128206),(165,25543126158),(182,20075358734852),(183,32808988850),(186,116901),(188,31327588998),(189,10351222040579590),(192,8139638313653380),(193,586227236880787430946968708),(194,24473325190),(195,30917876903),(197,30917873286),(198,49115827),(203,8175442374234153),(209,8316176096614425),(224,25684432527),(225,31455796395),(226,7226772282758794),(227,31455794826),(228,3898195630326878342),(244,6838365628992644),(247,3357093644141876775),(254,2787442124183280833038),(255,2292234433139606076),(266,25682597543),(272,25684168335),(273,34558303981),(274,14252499107503),(285,13449174318350895),(286,1182883608858062778415),(291,10387094950403112),(292,28506688165),(298,67224275),(299,33881686145),(300,33885083301),(302,14786179920862793),(303,25954172462),(305,33604335251),(307,2292093906378330686),(308,16655125669522),(313,124649),(328,25819964047),(329,125605),(333,114340),(334,47008410),(336,8055238718001),(340,8846147426546359),(343,2051487104609281724054),(344,23376050819604),(345,4006810751191576243),(347,13081444705446),(348,3752846776486359593),(349,14525359287986),(350,17350255039125),(359,24467505721),(363,108180),(365,16318115456154),(366,3947873821806095),(378,59853461),(379,11056285351697946),(387,25550480554),(388,984165112332262958710294),(392,1182384329753501452801156),(399,2310248834067898427),(401,28362481289),(408,29851475115),(427,25146769049),(431,13219822910619),(442,4403832719413408364),(444,114353),(446,29976777892),(453,17618139180719),(463,14183095640600),(467,34560121545),(469,32805067465),(470,8918858818235081),(471,6777926045398510136),(474,9058698645293204),(475,16798347274957),(476,12530340101672),(477,11974130041393),(480,8917963847602824),(481,30106267760),(482,14256690570497542),(485,7083486392946823),(488,1144864175959615192256150),(491,293118359199224309131521044),(492,605636461780104488185897),(493,6803665254698661),(496,59853444),(499,1550128205238847148428356),(501,124174238938622361375354619674268168),(502,2198338930803937926692),(504,2273154701307704062614),(505,2208645245936615133358),(506,30255718093),(514,15970888681608),(516,66422459),(517,33604335282),(519,32002907853),(520,17416277291184),(521,55915125),(523,4547100730407026746),(525,16386830994574),(526,16383070510219),(528,120553),(529,61186697),(531,119459),(532,11688991352199753),(533,1182847226776231639067),(534,34007774905),(535,31858448010),(537,4511953607518947994),(547,7472847048200788),(548,11759150178276422),(549,29046966437),(550,11759150178276366),(551,5851883828957705),(552,605636407630738981682190),(553,4186037739807864891),(556,14321487285390),(557,53558934),(558,16383207115918),(559,16383071587470),(561,2183723492885955119),(567,27432895057),(579,4619857605115017257),(584,4184132683693313573),(590,11970670340647492),(591,11969020535539732),(592,11970670340647444),(593,1173552080064493678647),(594,4439649723683007655),(595,13214707394624),(596,15420583092760),(597,36243533),(599,32805062804),(600,12527379213848),(601,6903389177123722254),(602,13238136269230136),(603,14818745019035174),(604,4620603775853364386),(605,9023997977327673),(606,1182883713795790499871),(607,17351061132474),(608,285798488128400087401924630),(612,25953922713),(618,31860293291),(621,2255782325351905339),(631,30120423513),(633,11548249968366105),(636,14183622034001),(641,21237908033),(645,1021444646541236860132937),(646,34426185931),(647,13484212781604378),(648,2310319202811289102),(649,61197477),(650,62246604),(651,6903813594526815258),(676,17207031053978),(678,34418825929),(679,59093200),(680,67224265),(681,67224272),(682,14317318129744),(683,4618383304041723963),(693,63823534),(705,25549696675),(710,2310249386641492024),(711,61190865),(714,4620287241299982344),(720,27432899148),(722,51207310),(732,4257177645632221737),(741,2069175407332450659870),(743,3429010235613804040),(747,2180145022593368354871),(748,119496),(749,26885018142),(759,16455554409626),(772,33886689996),(775,66181836),(777,59091664),(789,16385489084106),(790,62758062),(791,16449637537418),(794,4295746323644473904),(811,1182883429637264535607),(815,2310319754713010736),(820,8808968439280789),(821,17347423596720),(824,2338025325771463683746),(827,3066721281963168401429),(830,17418823477380),(831,44912271),(832,62771940),(834,3885168639929294024223),(835,9024615133846203),(836,1182883714411179570744),(843,8140671397224086),(845,13218607034920),(851,16655125669509),(855,1182631125187361529870),(861,8918919739434642),(862,8354394077239435),(873,13378874294458428),(874,3507191623460580272700),(875,13215371395097),(876,26267918565943),(884,30115183768),(885,13150432353326),(886,6849983638756688443),(888,13449243307596862),(889,13449173917031486),(894,8916930097936046),(900,7296518385898628),(904,2365586930112693301290),(905,2183831380850931753),(906,2292234983697578009),(909,55624285),(914,34418826957),(916,17419637725381),(917,4439367835568381575),(918,23801450149),(919,1173569424516829970999),(921,7890111710665280),(923,7498148007314492438),(924,31721608356),(925,1118066744190846397993),(926,8882501906942100),(927,6556962062936196),(929,207625),(931,207631),(935,4403689086428172319),(936,49901215),(937,215833),(938,8811376977467034),(939,8385998045109290),(942,219935),(944,33881956544),(945,201509),(946,26894234249),(947,27405885992),(948,4547098385200462868),(951,23380216818196),(955,213805),(956,217903),(957,25684173455),(958,62223531),(959,32798240409),(960,215863),(961,222007),(962,1921456566119264700936),(963,14585338023956),(964,8812409389685402),(965,2310320030256750106),(966,201533),(967,199487),(968,163623),(971,5990697171964953),(972,310057506562612858984886294),(973,222017),(974,64072345),(977,67238613),(978,16383207119502),(981,7732335187937758230),(984,605507100067750834626568),(985,33611404939),(986,219977),(988,213837),(989,24459379257),(990,33881948313),(991,211791),(992,6768205724679711),(993,217935),(994,13417644879969),(996,2292093695651249166),(997,215893),(998,23381431069204),(999,605636533943530016765972),(1000,6555171318448698),(1001,7444104811786046486),(1002,7588219999861902358),(1003,7786378383466204182),(1004,7516303143849202714),(1005,7444245549811274778),(1006,7083676930625537058),(1010,215929),(1011,2292234987869616190),(1013,1182631054339324796969),(1014,220001),(1015,20217631100425),(1017,201589),(1018,8174891275718697),(1019,2310319753499799065),(1022,17344184242728),(1024,6767926818665001),(1025,4620000817442748977),(1026,1182883714622579308063),(1029,4547101281371875912),(1030,14321487261326),(1034,217969),(1035,8881056499690096),(1037,4439367835568378503),(1038,31453435535),(1039,4186038148366626847),(1040,32140284590),(1041,58786344),(1042,31319215759),(1045,25953136303),(1046,13449243306257967),(1048,1182775346340869467673),(1049,6633810856246812720),(1050,55932569),(1051,13081847623334),(1053,195449),(1054,14869359047304),(1057,6904022703861952553),(1058,17413457933999),(1059,605636479971047367548990),(1060,13378874293663803),(1073,1173551972242430659643),(1076,1182775522678407211540),(1079,31734471363),(1083,15490524221588),(1089,33885112483),(1094,33885641449),(1095,32934028441),(1097,9023586195264049),(1113,13449173378826799),(1115,4006810747964042377),(1116,7825388855981739),(1117,33856745537),(1119,23380213668425),(1120,11977607111192),(1122,4256613390003505724),(1123,66443477),(1124,65893547),(1125,17209721459866),(1127,6777820217000372809),(1128,310057459832522876631412783),(1130,62769838),(1132,6485626675287065),(1133,33611420826),(1134,8918856259699354),(1135,16246161098813),(1136,3501490389229839492),(1137,2688657583746099768),(1138,3068292482136298511),(1139,12117488454693),(1140,6204154121833508),(1141,3910212324706831),(1142,31457640107),(1143,34426156203),(1144,17626205094576),(1145,17615853013120),(1146,29039080084),(1147,6204154114495013),(1148,98353),(1150,17411173078170),(1151,605636479972149027708493),(1152,6204151678650900),(1153,6204150064892424),(1154,1034912703361620644356),(1156,3320497155124253221),(1157,7895335326208031),(1158,8389301825016974),(1159,53578411),(1161,6836921584397956),(1162,13414058934171183),(1163,14252499099295),(1164,17209048799898),(1165,7895482452451898),(1166,8811376986659482),(1168,11973324735025),(1169,30115183765),(1170,14937676148402),(1173,17344720069229),(1174,2038623004407375880),(1176,24607800986),(1179,3139628479499732284436),(1190,81429),(1210,7894104549655103),(1217,15489719164551),(1229,8390129546748476),(1237,4477021452532756),(1239,16269734425),(1240,7825387378531499),(1250,13357531612319),(1259,8809446384152196),(1267,16385488820934),(1274,33887214292),(1280,66181863),(1281,15420841304653),(1286,3681985045241057888),(1287,4439367835569164935),(1288,13760031150633),(1289,13768875061769),(1290,3681703570264342592),(1310,4295709562501172366),(1311,1116547954585756675682412),(1312,8917958608647858),(1316,7471614260455481),(1317,45700773),(1318,8882778942317722),(1324,14320815146638),(1325,33878081),(1326,30254930120),(1328,63822540),(1329,33887213268),(1332,31733932196),(1335,1173551974303207291929),(1337,20438651524),(1338,2292093695784419887),(1339,24736239749),(1340,4186670233060135433),(1343,17340694561329),(1347,17344728455704),(1351,8882639345895572),(1352,1182775522469694706201),(1355,50675353),(1358,13357128957589),(1360,17351060321451),(1364,15830219565193),(1366,2310249455769659924),(1373,62247591),(1376,24206461151824),(1379,4477021452532792),(1380,1173497928013821269006),(1381,8636469107268169),(1382,307639654923383807198138902),(1384,12806291751487),(1386,114368),(1388,7894102416882237),(1392,27678249543),(1393,4185541234463371824),(1394,4042270470658375721),(1397,605636461780104487132713),(1398,33864343617),(1400,66184941),(1402,104583),(1403,31320526470),(1404,15414409101920),(1408,13765120655897),(1409,6777925768231027255),(1414,7188074471636504),(1415,61437099),(1416,21381067406),(1417,26887400073),(1420,9055672137183280),(1421,2236279510273802961521),(1423,28672830777876),(1426,24459406888),(1427,7261198177066560),(1429,7893277783120936),(1430,6849983777409636924),(1431,6555167948570142),(1434,7894104555962411),(1435,55937177),(1438,7186424942346271),(1440,4257884081841532971),(1441,17416277294264),(1446,30098651768),(1447,7895059513266784),(1453,30253357679),(1456,8914934144787610),(1458,32936923333),(1459,53565093),(1462,17209720673429),(1468,17415879103675),(1469,16808968735),(1473,28639834772),(1482,3464895261824546335),(1484,31730014915),(1485,2143141754107294929433),(1487,605635974511324186832409),(1488,676481290797688955632687),(1489,26213925441),(1493,24742808212),(1494,26223078430),(1495,30254925989),(1497,64072388),(1498,9023440718200892),(1499,109215),(1502,64063572),(1507,2180901626505864466473),(1509,26875322985),(1510,2292234983697579068),(1512,95765),(1515,8601228251555948),(1516,8811376986633348),(1520,23395376774),(1521,6412437473772086),(1522,28642218681),(1523,13238136257932841),(1526,605636534121103834003544),(1529,66088),(1530,30917873295),(1532,4295532332011577002),(1539,66431692),(1540,49903267),(1545,33888783034),(1548,8601641915870372),(1555,58818689),(1565,1995749638349062213764),(1568,13286388871822),(1579,34016174273),(1583,13449243308357151),(1592,62247621),(1599,16383072362119),(1601,34426181819),(1604,2183901962205174328),(1605,62242513),(1607,4295601049061874729),(1608,34426181787),(1609,32128459407),(1611,25684435627),(1613,30115967007),(1614,67224259),(1617,104643),(1619,2254762350482360162346),(1621,605636461217432907840571),(1622,2199422119911302156368),(1623,4006810749037784198),(1624,65631907),(1636,17347175009),(1638,59091652),(1642,8178123507583017),(1644,59091651),(1646,25953919129),(1648,17623919970432),(1652,4294230028402379918),(1654,6777925769435049497),(1655,34016176833),(1660,59088585),(1663,25140472974),(1668,8882158309558420),(1670,605636534121101682309176),(1681,34410426031),(1682,59853449),(1685,7444458926604590623),(1688,4510367900752231578),(1690,15487834337940),(1693,17622162819200),(1694,26267917517371),(1696,34016166553),(1699,30254925972),(1701,6777925769438981673),(1703,48581274),(1707,8882776784849044),(1708,6777925769841639991),(1710,4477021459884564),(1714,3885168639929294011929),(1717,29175936695),(1723,14595412521561),(1725,62773993),(1734,6768202503454263),(1736,31869474987),(1739,13353362199686),(1742,12664283625497),(1744,7516303142908893722),(1751,14311925762056),(1757,6203878968185385),(1758,4185614698131509797),(1760,2996169743513440806),(1762,62247654),(1765,5769115597764849705),(1771,33200091784),(1772,55918233),(1778,10384342939601924),(1783,17626208783053),(1785,28642218644),(1789,55939717),(1798,34019309239),(1799,2143575159334322085929),(1800,1876493624525727752),(1801,1173624208233972661308),(1806,14522127028359),(1825,3176526907431739439),(1840,3176525669672703001),(1860,1755653242558547256356),(1862,26883461766),(1872,6697148184820784),(1879,22841335521357),(1917,31998188233),(1925,23802486409),(1932,24869933700),(1949,8316592448919611),(1983,1163494918183321801921668),(1984,26749511816),(1988,4402421487757457456),(2010,8315216172996622),(2022,16383072345223),(2025,16387099433670),(2026,7048991368884265),(2030,4566455713324964506),(2033,9023441791942712),(2046,8050397425685),(2047,20217633197577),(2061,2292093904227692564),(2062,28368792755),(2065,48318105),(2066,12875286273671),(2075,27694540431),(2078,33612735627),(2079,13769690620480),(2080,49888918),(2081,30115183736),(2083,13238136269205017),(2084,25144671894),(2086,32944540872),(2088,34021169339),(2089,16383207117454),(2091,27836912270),(2093,213845),(2094,13837351070856),(2095,13353362459780),(2096,6838846670838916),(2097,7047336048251416),(2098,8424900260371610),(2099,33734350474),(2100,41757838),(2101,15489719176334),(2102,13449243308358715),(2103,14678217186379796),(2104,27702431825),(2105,8601228253128764),(2106,53310635),(2107,101029),(2108,14937676148390),(2109,26268053304887),(2110,196477),(2111,49114783),(2112,25012240959),(2113,119461),(2114,13357122403989),(2115,213885),(2116,13449243308617247),(2117,55915673),(2118,79001),(2121,211839),(2122,3396511228766843607600),(2123,8883120382239892),(2126,6849983639568040508),(2127,48062111),(2129,25550483114),(2131,32805857988),(2132,33885115625),(2133,14252499100335),(2134,34426185915),(2135,34426185883),(2136,25953123990),(2137,34426185971),(2138,10462706057752),(2139,15902170780814),(2142,48312968),(2143,50687647),(2144,13288006053552),(2145,6777925770116633144),(2146,34016178369),(2147,34410422425),(2148,50672264),(2150,7444104398663094806),(2152,95892),(2153,95897),(2154,64320154),(2155,34426156729),(2156,6849983777409644604),(2159,213819),(2160,25683385492),(2164,56716953),(2165,59076249),(2166,1182883853432964804127),(2168,28639063705),(2169,59091573),(2171,16792158029972),(2173,34426181749),(2174,13700725567154),(2177,13287601299103),(2178,34022742245),(2179,3470297994299720101929),(2180,59089049),(2183,14043917932164),(2184,67224217),(2186,25010984591),(2187,32797451427),(2188,59087561),(2189,310057506563106747073982512),(2192,67224280),(2193,33737497771),(2194,49888910),(2195,34410429593),(2196,34021169307),(2197,8918925657080994),(2199,6795936312805322800),(2200,55930521),(2201,2292234987866716216),(2203,16248049867460),(2205,32124526239),(2206,33200091796),(2207,27832180383),(2208,5588619561984085017),(2211,39916166),(2212,25144671897),(2215,14177458527881),(2216,3500503713500958852),(2217,49888921),(2219,13449243309407287),(2221,6836922120737924),(2222,17350255036565),(2223,4510276845343252),(2224,605636480077699454630968),(2225,4088820295309897),(2226,33887214314),(2228,13449173777284155),(2229,27432923273),(2230,1182883750152150728217),(2231,17209720674436),(2232,41757711),(2233,13449174320472655),(2234,13449243309436014),(2235,50677401),(2236,6777925770117415449),(2237,31864460420),(2238,65635999),(2239,13764333998724),(2240,9024615133845691),(2242,48053902),(2243,59089097),(2244,53550724),(2247,605636479688952568639001),(2248,33737496202),(2249,30655221957),(2253,66437845),(2254,32140282060),(2255,4187236624387901576),(2256,3405734601147296029246),(2259,41759374),(2260,2292234983696790041),(2261,13353360624772),(2266,28507738309),(2268,14868151087752),(2269,16383207118025),(2270,4187236625059776648),(2271,56732293),(2272,6903672856501586966),(2274,81561),(2275,81492),(2276,21381065743),(2279,109210),(2281,27694538377),(2282,34006988471),(2283,34007774903),(2284,13449243306260015),(2286,14250881662618),(2289,43856009),(2290,61430955),(2292,34426180325),(2294,13764332950150),(2297,109243),(2298,2310319755110411801),(2300,2310249386641485844),(2302,30106267768),(2303,31329710729),(2305,39917193),(2306,33881653881),(2308,47772279),(2309,14595412502537),(2310,31317642895),(2313,7893823638519862),(2314,15414409100400),(2315,10873812861465),(2316,7332601490144943),(2318,8213862748890262),(2320,13449174319686254),(2321,75923),(2327,66126457),(2328,9023439911321660),(2329,17411578094746),(2330,30098649696),(2331,7891762054217752),(2332,11759150178277902),(2335,81556),(2337,5588936221332890646),(2338,49888915),(2341,17205822317727),(2342,17280318675652),(2343,34426185876),(2344,605636407174237379393055),(2347,6849983638758520891),(2349,16383070527115),(2350,61723336),(2354,12393710260367437),(2357,67224277),(2360,17614097110052),(2361,34426180326),(2362,15418168782906),(2363,8175853869495859),(2365,16243344099390),(2366,6556962062936210),(2368,4619860497108357181),(2369,8174478958841894),(2370,15966585571432),(2373,4185825808144715817),(2375,3027142627266276913689),(2376,25952075406),(2379,13449173917819502),(2380,6886012574018337839),(2382,31856088719),(2385,30106267688),(2386,17347414390849),(2387,14177456166025),(2393,27690344070),(2396,52502153),(2397,28368253588),(2399,4438028557263656598),(2403,62247628),(2404,67485376),(2408,3465319681634631223),(2409,10351839440555529),(2414,8601227446249580),(2415,4257884227614307896),(2417,26882675334),(2419,3717099046569794590),(2420,3465313213546520095),(2425,6795940444041697372),(2426,61164169),(2428,12803062137407),(2429,22454276740),(2430,13287603134639),(2431,12527377609257),(2432,48848043),(2434,120485),(2435,48846501),(2437,121509),(2439,62217387),(2440,6777925770114269721),(2441,30110450222),(2444,10460544131608),(2447,7047334836080671),(2448,30104674335),(2451,8389301556581518),(2453,26887393924),(2456,25945759798),(2465,17350255041236),(2470,53565060),(2475,31858449579),(2489,53565065)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28665,get4 s28665 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28665 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73824609f88823d5418b07382460628611482e48a04ea24947dc12602451d333da3e9473c69a54ea47d188c322786437b0de862143bc1aa43b91cb309886e6a3519b119919a32751c30ed839e7a99eb23509e8146bd76a0e683b67ba51a791891a677483aa74d51a70e883ba7ba4ed73b59f327cf8c6e7d04ed73b58c9231e9f493b5ced67cd4c9f6568c8a327a059466cc7e32aa04d326cc86326a0593c2d4f27078f0a6d7517b0ea9c4d259c47230d83728ec86722595177102849545ad1b20d183aa6ce51239808e71225e0ee2254f4f3d3953d41dd4e2536a2be53548df59f981660b97f64969801031c0c615842832378281419d8ae2a888fd3d4ce0a5ee467b3d4867940de16660c4e6327a8e61400cb8e6244b072c19001404c25618650030639efd35ad8f662d98d26258d6a5bb4b4b2d2944d3efcfbe8454fff8d4958d3fdccf63f34f533fd92b619f8f5119ed3764b9867a4d24f831438176140459316a85924db466f19b95d219b971219e979125be45e3e0944d17bc5960b9905a19f85ee25b90991f8c7e22ec4f833e094493fdc6823d44ff339996113f8cdfe25e4fbf06a9bf63ef4fc760895d201297fd3f0cb8a2e493f288c93d53d7d2aa3d794353efc25a82f4e571a0958d2e5c1a2800466f2e595ae19b97012e5c6662e54d9b37f8e551e4cd9a70f47531e487513e7c4da1834f8337c943d37bcd1e37ba3f133accea5524f7f54c946601295013d9d21655b431b0c6860d3d7c2a24b84f534c786864ae4f4f39995053d0cd1e3598dee33da5e61d74b4b59e92e5133cce613341570558b493cfc5be14141af06b822e01ac06e01a850d3ccd6327e54f2b85592c93c9cc369104ee70b3a22d06cc1b208b8ee600aa4fa6928ac6134a12d2f1c6a62f14eeb5e594213b9c23628080f2006806e93e4ed73199f39382d36a38297c53b3d1de47943fb11a83f9377c9767e54abb2628ddd289cdfe2ae48332c58a250e2c8320e24eb3196959111ece0e11e4a233828a212e6c59a2e648d337b88d127ccdee27c484b249884932fcdfe32f4e7f8688e7d3a6c3424824857284885535ec12235e4e9747391d104ec15205c813917bc67e57545870689f2911fc47e16143f70dc8d72190846e30da3b2425909e86f8ef217b83f6090a391310c64a3104e9330f896694c4e8b2fe847232c4e834aa82aa4ef4e6b4d181525044e6316aa20d395cb8a3fb4e3b0a992d938bde0a73e83526e14ddf261823e8918f6536ace160124b0f37c8b0d2efce323858dfe61b48933d68f5e3dfa0b6224494333d8a661d7907692b48932508891282d5a22ef4943282894135acb8e7084d2b06f81111f7c12a8b78102268a0d1004c01200c9d19004dd1a1f7801200b80a60b5458716186fd344d32684f935133cca765cf4ceb51c804a5444ccf0448cc70609ab9323c9fe8dc4c638ada081310c67619c9589301d42a4ee4bbf2efa5a25e74be34f08a2728992c12efcf822ef4bcb278a2c129cca723cc4bc792291c12efdb1a5694b9b348a2812d4ccf60444b4f87981112cbc1122c8cab652e4b17197965d2c4cc32695901e4194b0f2fd96592c2d2820a792b92becafe2be94692bfc29e4a84afb0a792d92aec64a3444ab7666886e3094ab30a792e5289c6764de49f32738cf62998f9d272e0fa26e49bf82089962a749bb2998da9269d2a60a792dd25fdb326ca832a6c9495b4f680d24a9490b5869275234ca6633d89ce68648af23993a5003c1a200347ab4ce933e4ca88da82b93310fadfca7fb83ea7a8455f01e87a9156c55a15748ab27c942d227c872242484b0938a511fdde9e73289367ac46bf09286bd1fbc7361ce94b11f7c0268f643871a4869e0e147ab040a2f51d4e46e54c41a306887511e4e16a1d9ce2e3809545068c1a238299911d4e46a50c409304880911d2cb6693941170459f1a7be836a6f1448f4cf940a30f9445002c3da123800902ac0aa40d46db8ff9e3290e42bb0ae9c851b1c36a0d09e0516cc9067e68909167c4061c6457f2d98a2515cc066995453315c9f8114bde827e283a6758452b3b393090f4c3d26e09e050f4c3d20c9889e75843d36d583226f843770dd83d27e1832276144b776383a67ab43cf0f39ff5127db566ff83a66e943d30f4837510fd5ea04097c204a843301da47d0d7c35e7fa44131049d866d5836a758441310483520d59bf9104df860d69be10f9d00216793b90f7de9a75f83a67f443d30cf832a758430f0c3830a2af80121f043cf76183a67a9437f71683a671e43777869cf60d59e050d7dea20e99d810c4d1763878e0651442fb77c83de7bc42ef362897e33785050b8d3c237c93bd0b5e2b683442bb0ae9c7a0f29c6d0aec3ce47242b301ba5f502dc15a02d8e5505ec17a134429b4c0929603493c9099c98e22f425f902969a512421f8888aa203d40b702d8159068d42e50f8e02511418f0be83d105ac07a8c441170459bfa0d79f85045c3660d89be103fc39e7a04093068a355) (ReplayFast.packedGroup 6 0x951a3fa04585420e691c20d99ed511ce20612f830e0cb931215084724c345431cd85420eaa0e65719ef9150de667928d42796444b1f08ac25878b322cf8abe0b0844a88184be0c38542075a4060b545430cb931215091c22299bc5150c73670c9c3e6fb8472150444b18e961e83b86ca951a3fa93a844a0cb81160c595ea2298f4e524a5bd229d1c21b1c3aa6e6444b0ac81d68a380f611595ea1128c4d055ca1e13e81b61f08b3e8288ac25878dce38f8dea3728b322af84e206f8aae00ca0ee0b087124888f7e8fea4ea79d81563f182b2785a28e03d846257aa156313415779da5461b1831657aa49a23081560ea88a679c836a79b48a7175a4ee0da9e85055c112229a4ee2e2a42a4da866a05548a77d9836a7d646c73e886c62294fc72e783aa6ea85d66e74fa379d83aa3e885d679c83427764fa32d083427784f7f1258711399c4fa2d19a4a08b4e1b15ba0f213891e92d0e0267af83aa7f34aaf1ed8a1e06d84fa1f08b3e372919228784fa06d87c22cf8dca3738e3e37a8b321ed84e206f81a606085be85fa0ee1b38aae18e870a1a791aa2d08e1a3d38e663df9e5e7bd9f1e1cd966a1778fa13dfc48211c96553d3e49a951a3fa93a88c21cd84820554e1b3d3a49a951a3fa93a88c247081562e28e19055e42a055942d3d3c6ce3df8e673d38fc6399a42e6364fc758482a26274f7f2ff8f7e5ac95620a894893dfc4822b681160ea9e623199e593d9c3aa7964b4334a8a1d2b6e40604a4aaf1f08b322cf85be85fa0ee0b08712492856e87ea3c6203818e044947e2ab8fc63d98f7e3cc8ada93b85aa7d7418f048818e1254aaf1b38b4241b82a22ab8bfe4b2506f1b38f4e41d8bfe93b951251686767dc4b432d08bb68af8bfe98f4a1f09ca6160ba8b4689447b71a485be85187b641b4a13068a00d0adc2b619ca3b22848a1d0add22a424402300882b50dec0220de4fbf0088fbd2c1c0222c141430088141052c0220524bc70088bc5024c022024418f008818d0b5c0220b54e130088e1125cc02225c524f008987548fc0224e2522f008a2b504fc02204f522700893ad338c0223385223008a109484c0228a8520f0089b2d07cc02207c51cf008a0c146bc0228d55163008a2550c1c0220c15157008a0bd2bdc0222bd40470088045452dade1c19a8544fdaca12e48533dc885144cc20627c510f7018c766fe51074008ff9440e0c653e8b8e5274b9340098f22e4988d400cb8a4004ff72998ff543ec4e218350df0e6994d1cddf3e1cd9f0942fcace44150b76d29cea0ce9d1540bc3ba40b9bee0c89b9140bc3520c99e112e8c3a22e850174059dbe0e89ed5405c3ba0ea9d253fccff20d592113fcdcf60cf9d61188df861889d853cccf322e38b8a6224f8b8109e3a0cf9fad3ccd5ca636408f3cc9d860239f193cccf320eb83ba7cf4f3376f83b67524ecf0e69b49386de5a0ea9f19353dd9277383b67554d1b17d87111cec73a39c4cfb310972a57d4c6381f93b12e8c3526ed47735fc87712bcc1220498aef0088c612b9c3526ee4adb6288bfe6364acb66799a22944aaf3fc963922ac8aa5018aae23693ed2abd4064f942678908266419495746d8a9d24dcaea0b282c22b38c1639c491f0688aad204ddb276d8dbe76e47ef2fe9e751cec70a469473335f9961195cf128284287940a00105cc1a27f6404375e8f320e89e9500fd8320b78d4e1f04033172a11a86481a6293806639f87c2985a209008c03200899b244c403300c80221cc966e2a291ad00cd76e008d94600880422b98aca30590dd008c0421958286008803e390812a2b98aca0108c162bb8d1a05c87322b680325cc88ee2e8873a81ca03e81887ee204923e48389361f19ce69719c41204c0422e190151fbc04240b925d1cecbfa44f47373509f4d195c042455428701086561cd828649a47373868f89195c0420a19251010c04243e873619589562a28172452804a44388f20a7a21242d47372bc90bd195c04243e8af2195415729591cd010c1722bc80320089946010973223b90de03ca19246b40432bc994605587ee2bc8956204994605581722a0873a247873621ca4329858ece36d8dbe294826e1c488120088aee0108cfa43ac5be1344af32558112651914a458881243a8276489a0da4268fca273a2fa358913e2bc91028b0a38a42d85a66769221489c64a19a92235d690f9392d1a613e8dcd2bcc1722b98ada77d922e314495737a89562bc925e4888e4a489924d392ce4a05c4af32b68af22bb8aca2b9963637a9939255c02200f8955489ce0249946f748986ee1bd9f89489df1e1b99f091eec7ba70451f70ee9d5946bd93642f47ef05c873621c9fa610987ed196d1ae5da9e6a0ea9f51195d74644c42bf0af95865c5865e5c342bf0af865697442bf577865a56f42b709691f5085c2b60af8215485c1be27d966e172a2ee8df873208d92268e741bb092a3ba05c81b9473c9da6554ebb5e686e6563488320491cd062cd723498189184ceba)) (q (ReplayFast.packedGroup 6 0x74c41e7079a09a648920e2d688391d0e2d68da849e08292a237f8aba1d09fdd2aed2a22ff95110f3d0160f345ff39985fe2ae489727b889525dcdde25d9f8634e9f91464e30e2ec403700d8bb145fc0f602b962669a8315452e232307403727ea18a128401b00d801a04a51230d59d060ea9ce93fecffa0ea83a27684ffb74783ba7b04f4301994ed199e6ae44846131998a6e349a0f692886124284e6709c80769a64e2b57aa28d1d1e3361d1437b0b283792f2cdfe2f24b932e48ff937cc4f239942b737c82b51f3c1a61f345ef37f85ed37bca663d0460b3378609379c2c637943f738383f52c4cdf22c44a1737f8a15065c122065474304492921d0928d155dbbe29f83a28b7807a6db423755996ba01296ad08cc6266e541df29086be077823208d806603c855650749f318c8e291b4d35627c86d237b51338e781113ffd3c22f88ffd3f0d2066d34fb70008fb60e683aa6994fb7693839e6b34fb30ca9b853dbc0ca011452f14b8f6e74583ba7a34f6f0e883aa75c460b18295411aac6aa8514d3734d997a66b83b66634d3734d83ae0ee9a6534ddace0ec9a4d2cad1be0009ace0e9998d0f9c3e634d47932ca8f6e1e49c453dbcd963679c413b5ced65e14f5b26387e93b5d67a5674eb706d819e0114e9b9458ff23a6902e0d0836a73c4e9b40ba5166d4833e6d14e4b3a68eb63929b4d3adc3b20ed9b553a6dbd26d983ae6ff4e6f0a792b1392c3ba6f14de704080ba0114d5735f9fb9153c1124e887424e9454b4de93c219c9325151c54a1518451116c54e1164d0f2d68b66114413b04e82d5342d3b223993b533bc40a101a249327cbfa3d74b0312192d9153c54e1154a5f04b8965062cd2607390960629099209c82604446df2978d1e70986de8994aff35f90112adcbe60e346cb2ad86ca7cb839a7b046cb0ed86c92addfd27a6839e7c3494309886b2919493f3b5919a3258c9d24cc1a26b8492f21c8aa5215d2321fa47d31a68af11ebc2a612347473938f45158e1a61d18032158874687885c60698992874869e1c28aba055876a39c456315887474ed87461deca8a12347473e882a650b465705488a9158c0328639a46125418b3ea877a062448f04c81664ed9446381943d059c13250b81664ed9136511943e29d8d1e195939269e909a12389fe3df8fa2044804a24489ce4fca2321faa1d64f5940a4da877e342448f4ed94464e49a7a4268fca34792a2988a2f22c093b6511939269e92a20a792da91f818244d922216989ea4278f864268f023a9909682d864a8cd81121eb93f2298856224f93d61d189fa67c8a9e230848e84f936a2e681ca3a68211123d40a1ae848e07ba2e291c47af20f8fc24c3465705981324ed944650f8d1e29d913650b8a7e0958d7e868818201d87d24b6a0fe488936a1ac858e4cf8fa24a881ca8cd8112215a23204893d61268e121eb846e1238c5a3399a6e1954857868807635f87dd1f4c2568468afd059c13250b944239193b6511943e3de8d1e4a885a650f95da935a47e471811104cd42e059944625b9442215813222292a104cd44250b943e44d81323098a9e04487d24b6a66248f91d24e447d33478cf6359a2da4da9ad64e4862e44c894104cd42e510885688c93d650f8d1e359913623088f2502877e24b92da04c933e24c87d24e4a1a20608ab6044935e8fc47d327a862e19d9ab61f4493327a869e1a5936a4e4a1da166862e452492f91f8076488812218e84be5d082d5215d42e50f8d1e44d93f20128c024b6a47e22d923e48889964e484be2a7862e3c588c2215488b06981261f3c27229389fe8bb85ca4898235059d43e50b8e3e8628a7e261827e4e4942e05987ce38f99de62ba18a2658a7e261827e20689c26a094464a881124b689121f4481b91f88b6477887239247d33478a7650b804a07198be4fc909a23c95c23ea47cf38f8aa24f54167059942d09fcd0e8c0416746498ae230a18a270898638f8aa26779a8229f94464a8943e04493d634781c624487ce8c093f24e48a621d08d7209186760598f6e3e3856233b917d059ca7a38f81668498fb609f8de6206812e30a82651f3c9120718d1e29e88c229f88f2343940a4e4877e8668d7209186763ea8e6e4138f5a3ad909a09f8de62228fb21f3892e35187ae08089321f4492f9478d551f3c92e1f35193862899638f8aa262b99de6a094464a8943e04493d64b68a76347a47e99888b606081ca166887287d87ad43ad922565a15d41dc1a27e5506f488a47d3f1c652921409304980913e8e38a4b64f7f3ce966e06a8fbe47296c93d9c0023d9839a0e5998d3d9da4e0e899793d4e47e28247f77c487f60e7918a7f74f4f93d8efa7504e0b095824e43a4aaf01d826e3c4a2dd287cf52382a425229c95a4c447377e28d427fd46cb0ea9e5111cc4723d99f3d11cc39a0ed9ed5055c156112c4ee28741572ab8a1e00c81be06d84e213e87c22cfa0a23738dca37a8e3e055870a1f08ac25878b322cf844a0338472) (ReplayFast.packedGroup 6 0x6b39ac62fe910508dc22e08d8df22af84e20b743937fd9bfe0da9f89028c0e61c3870a38f81922a2813229f84020288bb20e4852e07083ce4c492562dc439357a82c601e82ea4558abe09c831613887b615d81db609a2dd028c41689295ea2a2813229f840227e81da83b807a0ba857e02883928b787b660941db07092de4958a1a09e9f69064e3c601987cd039c1da105870a1c3a6160398c1e28a8e3e36d957610e841e104a5463d0823a064898a8b7441f28a860a8f140e798581da105841a1c3846621c88763d29576039888a8f18572280841d222c41220293124c3931a4c08cbe4be40e755d841a10588723d2887698581da1c2870e119843a0398412202888a9518a8a38f8c2604c931a4c482fe6ce81823c39315222e192039e3c6039857121fe3c620dc0ae024468f36f8db62bf850280e8aad039c0e61c380e20b18637455a119076c1da18d95761c38a02107823a182c60a554463715c863517acb3e17a4637076870e85e460b09ba119107ca2a2dd887221d880108ec19208e9bae41e89ae252423729f89fe45f81926eb8c8e25241db105841a100870a1c3846608d8a8a38f81325008c1e55da232207917e0ab81f21078ba218281da256a6166d8460b21c8c25107c41e4c4443b948829607a8315107d31a0bf820a70d8c324c042ff5238cbe52142af3ba97964c4423739082361e1a546100870e0558dbe36d95768fe86f21438b8a07ca3c62ab8ba26694237105870a892418f0b1807a06341f37a29f860e8a61675b41db0b18bf237a85aa16592a24a0a5220bf81da38fa23220795e29a1873e330901e84981f251c945632f945d07cce9e07c82365538cf654a423732fa2e64f741f35468cf654541db3908dbe36d8ce105bc1c2048a2320b2816e9878efa94e8872100a1a28848a9e03d898e26580ca3ad416f070888a07081da05b8496100917688c82ca1c3812204980f608d81f295f899e26c82ae032915508dc1c288c80f60b281220498e7e09b8eb670e82ad05bc496100870a07082ca2bc870e88c8a8a04c8e3e37a8d62293860a09c816e0608b222228bb203d94923a6964a1408ce610790d22999315076c70a07082ca2bc870e048a2322a2813238f8dea29f81da10284022ec823627b90ee4728c2603d826e218886e3a691968538d621828ce605b841e40f9fb22fe9579107cbb62e1a0c6599a2da5aa41db037a3ca08fa4ba07642371c281c20b28af2037870e88c8a8a04c8e3e37a84962ec917610081da08d82720ab8182182816e1408bb2339911e03d9aee3a6964a3b48d5240f9052223963e2e44237095826e08d42af0b28122049a23229f827229497b20e2a2122a7817603d898e2658f6d076daa26a98c666a641c3047815a070870e38f8c1e0ab852d070c15a04781da1c6a2422a88aa6107898e23f81c214b41db935815a1c084662a281321258aa22a981da0878bb223f88c218d8c2a1038c4a106868e2ae8c1a2fc8c1e37f8b36422a15e09c8182136843a4c6a50632d8836408a0b6248926e60646372a98aa223f887e2eca242263815a12583c60878702076a4b604a807609c8a4a22f9176105868e30794c2363a15e3828b363068bba18d8abb2ec8a8a506828518dca8a04c86ce37f843a4c6a5066478b56311900e3c6883618d892393b9b7a74448372489d851a3ca8a469843a0f3415b056a2422a98b1e056a242263871e2a98aa22a288fe07091e6942843b04c8dfe2e29319070caba476843a10d8835056ce3e3078e729a6810a01f80763999a8e868838e2b08ae2531815a3828509056cc1e39ca69a01d9a11047c58204788221c48c1e39c8e662ae8256093826e1a7a4f9047c11e1c28e3e37a858200795ea0568272868915601f80663d09a8e0708237547961d070c1da3078a8a45a8909056c11e1c281da0568a8a04c8e3e3078dea29f80769a6a31204a8b2a81e8d6208d8b8a16a83ce2ec89fa2a788c2070901e849a52e1f38ce908dcc1e20e9f6a286827a4ac41db89281da91f415b047870a007906e0478e3e3078a8a04c849657a858208d9176040a312785815a01d8f4267c916a2ec91020f342370478e3e16095ea08d82af399a69a042825609b807e0e39a8e54742370478e3e3078dea2a2823667c8bb250683cd08dca8a047813238f82362ff8bfa62e8c326264237125811e1c28c2a1188e3e30783c62a2813237a85821b39f6a286827a08d8b8a16a85960f382ae2ec95ee3af89fa3c78a9e1a387fa30c8c8e517423708d8c3255f4ddf7b8a0060e89dc92aee6020958e65286cffa7f4483b2ff8bfa4fe47433078bd61d0411f160841e0474743286843f2cd8c19107cc1e890871a419898626381e61d088be107843d1d0e33a10891a917fc41e5f041e729f8a462928aae09c411f160811e2a8871a2ec84060f38d46469411f16085fe0794017047801517fe24217f8719079d1a600795ea3518d3e8908aa28888aa6935898e26588fe22d97c20f38742079a5ba0ea83ba))) (q (q (ReplayFast.packedGroup 6 0x55810e390411f0478505043c70e37c81ae1f340e305d810e0388156028817a4c4419b0b0a54601e8bc505ec51283b859a39092a252894a65d78bfa5248ff614785167804177043870e37c81a6141411f05e81b1043c0e214484e20ba8ac6868a44613440e3028870a1c380e24bb80e7028870e1c281560b084661bc84e238687b601e87c24828ac29518a8a4c4961e0bb81324c6827229091568b7930688c82fe03d9169038c56e4bb40c30439d720ca9e11026c0e6030811e102840e0b2870a1c3846637a8126892809a03880ce05d8bb203c98fe16c93124be89e24c393025e593363d883ba76b417705ba545038c09a039840a1c2a24a0308126042811e0b280a21c380e202880e60b2840a04280c204982f6047870e1c2a24a026819a45591ae05d818e0d7e32229442f7268899a2498f6d05dc12604282ca0e2817601180e303880cb2638996032419b26280e1063d6f239040e3493a545026c0c204780e6102840e02883c61c2870e02680e23fc86222118531038c70e1c283c602880e6103840a04780c2026a24a038818e0ee9fae78488460ca978d063dd6a75d9d727599c56211827a0638c664b640e31c3870a0f180a2039840e102811e030809a03883ba0d583225e3884678e40e31c3870a0f180a2039840e102811e030809a04982ca066961e210835e10780920bd98fe038833e2419cfd0d7e24a04382f67679c62770a3fa03d827a16aa1565178c324ab419b892819a04382f68fe80ea16a859681292810bdc09263f80e22418bb276b419b869841d026c10a0b283d23a6902e2ec8842587809a107816f0388091026e24a026998a75a998675c9d6671588622fe827a5bc92e1026c5d289281261b3809a38b9cfe65a9b4665b9d06712827a1fc88620828bfa49396f251b409b0ce9b5a6da9b2609e851e2d5809a0bd8f221a240c303980a21c2870e030a69a9b980763a68bb22109bf6587908a39e40c304780e61c2870e102a69a3d080c1047c0e6047816e4c4411f2a2813238f80e610380a21c3811e46493363c28f8a9b983ba2fea2324009dad047c0a21c380e60668e9a2a58a8a04c8e3e10282ca1c28466047978e18880660ee8bfa042816e0b59d9e718827a590419b2ec884288c8e66095961d063d78e18883ba75b411f0b28b7a2e38b8a3a6810a9b9806688c87ea0b58bb62e498962c49879043c33e0d59d063199d09039c0a21c2870e14b835e0d480e62a28e3e04c811e0438192785884608398820f3827a2e2833e0d596422fe9d05043c70e2a28132043852d047ca8a04c870e14b80a20df810f4c4811e88c8bb206340e70d780a21c2870e039819a04380c20dfc52e06480f61fe83ce3fc833e448410f1c3870a028835e039819a083835209e852e62083920f783aa0ee9cea147837e043833e10644130cf835674143df1c380a214b835e0e48dea039886e1c2819a083835209e98824b684661188c2a32e90323f683de04380ce3da901e849886259ba2ee02480e2241841257f8b8e106c8460f34413560962e57e8fd62758b8e28387d50f7d56e59b958255a43931c3870a02880e60669882083835209e852e0f79d8a0e49e1d0f7c0a21c2870e0f79cf6147837e0f48ff221186210f7c3a677783930c8851e0dfc99255543533fe83dd083df6a0df83ba083419b0409e1606483523d0822e066a2ee484814282e8905064c19214b435395190c22bc40e71c3852e0288902039a31278581523d0a546064c3d2043d02e08e90b60ce83aa74140e757a870e14b80a21c2a24a039a5468a383520f483aa0ee90b5039c70e3d095ea0078635028c70e100841a10580e602881920e484123d0812a043a64e48688aa0d7c35e10e83aa0ee9d2110edece0e89db1104c1560288e410e4c19202880e6105870a1c38412892841e055883a0558f5e95182b257a82ea8418abe0e4831618b87b693a441306480a20398416100870a1c3852e107a3c6892a5460d48bfe8fe85aa4a44353286835210483a22b943531278352762441f8928785064c0a206482370558e41064c0e610584020b1870a1c3852e0648ffa08d83ce107820e09e843a21f823910ec36a10e441f10084160e883ba0d59c8209e841e6ee843b082927a62092b1107c2c621f4237100870a03981923fe870e14b80a21058b6608d843a8f1a54610483a20ee8ae5104c20e09e857608edb4a0ea9b65083d17a7da41931c38402039852e02884161c281920f38b6610e82368f1a54612783520829d7e0839c5908dcb6610080e62ca870e08d9bae08e898a26587e108dc2c620d41931c380e6028841610682c61c28b7a064809203885b24cd856239041938f18412030e24a95140a303984022a28132028a2322ec80c2063c2ae0f340c3028a2322ec841a207870e1c280e638f81922a28132105840208da24a0ba818e2af8ac60c580c210782ae2d0857e2fe83aa7a29bb671f820a09e946d15fdc327299fb209e85770829275107cbb229f93362a587a2) (ReplayFast.packedGroup 6 0x6b81b60e89c5e76683ee07cc27a97341b719e9eb906bc8da23a87aa30d9415066c19a0e8867a7b1419b19e9da5064c8f22078c261f941878bb809105bd5b23d7415346aa339053e24a2bca311030dc326fe83aa6ed40a341ba4e9026d5ea46b403f00f849501ac8c222aa0a60a0403f00f88c21c2806a053809a0288e3e05d941223388d64fea2324f740a3028870a00f88c201a814e22a80c244a8af1030c8da4448af1028c70a00f80a201a409b1c2803e230806a053809a22a80c244d8af1030c09a363870a00f806a2fe80c1053c1528ee82962929019030e24a33b815222a8af20b3981243890be79d40a309d8fa244d841e2bc8655026c06a00f88c21c289bd01ac06a05d8e3e00f88c20268bfe2fe93fa88c93de2a788d626394124f38426835409b026806a05d8e3e00f88c2028870a1c38dea03092e205381ae88492a9053ce3e37a870e1c280a200f88c205d80c251294523478c2604489ce2e284663f88d5a4e6905e40a8cb230a8c32504881e0708c1e1ed9f9e1a09371030cc260448a66030814e2e28cf637b896a414a0b68438f9a4248182868939d053ca9e27e89fe2ec895a3ba80f66fa40c30308a9e27fa0f216492a5030cc260448a662e289ce33d85aa5f6a2124ab409b00f88c201a8c2605d8e3e4c493164c692b23c381860448bfa2998fce0608dee1a082064bb9a6a49e406b00f870e01aa5468bb852a05b92fa4c388ea4c2406b08d803e028870a1c3806a390809a1588785026c0c2026814e5e38bb206d819a07c827a06488e64b540c345d80c107cc8c2829819a063c27a06341b778b9da20c89f9d066dc96719832271c418f4b388da4b5414f0268c6e2ff814e06381927429dc27699d8e0ce884e2ec83aa6da9d2e9b99e1605b9c6a8fe827a16a9275064c40e10983520f3820e2d68bb2210827a3ca8c4d063c3a60ee8322788840e777414f14b814e10383ba7e3414f14b840e75d40c37858191026cc92030840e104852d01ac06a026870e02cc0b23ce82d1038c79e05388b102cd2164fa409b01a870e36f81a6143406b01aa58e01a8bb22c9803e23080a21c2870e855809a36f8db63029b8a6bd84e68fe8b6202c80e21bc850e067983206da0f234b830620189a20948865038c25621a887646d880502ce4061ffa54e118885e868a3ae07d86f290e80b297f9a92654827a22192cd02cd9b66a9832267b409b446a1522f68bd211890128a782ed01ac03e028870a1c399aa1e188c28fe8b8a945a40603d809a3908dbe3038c0a01a82563558876261899a200406b36f885e3e08502143806a1a384c20c1409b307895242285aa21781f100fc0a21c2870e02681fe038a61600f8ace2cd80b238f8c0e41ba3fa95187862e2a516901806a04a40b3026803e2ce8ace98580e207f80a21c2870e3078af20668f5e95199aa0dd862e93aa1a221a88720488eb63c280b203d8802261818d066c03e0268c1e2cda61603881fe2fc80a21c3846637a817605e876e03d819a0aba515066d31a4c48d1e6bb979633090263f28186352403f1c2819a02682fe3058bd240480a209a846230795e298581fe1c3887278582ee3098a9e4faa0f200f42ff06682fe026a61603881fe028870a1c38e3e36f8afe3b9920a8fea5461e1a4ea2e281f294186220c89d9e1769d25066c09a03881fe1c2840a33b8bda6c88c1638f8db68fe841e9518efa21c8b8a066a1a10bfc09a985870e01d81263078dbe14340e30268b260ba80e10bbd0be3078af29518f5e93a862e0f440e302680e20bb809a1c2870e36f9b8a9638b5e04881261bc8b061a3850d0bbc09a2ec80e62c98b7a07f8bf2028846637a8cee2f682ee6c8a15236f8db61d69b8a27798e23be886a21c8b62095a1a28eb91b62b2a5461e1a3fa201a41207d86f288da43a0c899e10bbc15612c41ff02681fe30788728848e410b4c1a66ab41ff1c2899200c419b6bf9b022ab417b38f9149043da8a07f9ad9039ce3e038d4026e2409b026810e02680e21bca0ee028870a1c38dea039807a1f08b322d18f8a05e81760668a42293826e8b7883e88c80f60d182ae738a0327fea05d066c07a1f08b322b18ac22af86f2055853a066417b0b0807a482846605e419b1c380a21c2856e05d8a9634c819a6c19fb278f833a70c81b302a80e9066c19a5ec8d8a183a69a88c82ad066daa20cf99e905ec1561e18f5e0668cc24088eee05e419b066878505ec2d20ef83c20db862e05ea4e9066cb8a8fe417b43ea1a1039c70a02681560b0817a2bc80e63278785039c70e1c2809a05580e205e82c22bc80e6149a10606681762fe92aa06bc5aa512419b7e19fb60ea8d9e7a28f5e102a23240f80f6582973651b417b055870e543819a20e8179066c2c22f18cee020806e45a40e705582c21c28af20398bfa05ec78605dca8a04c40e73d7a2322e440e3026870e1c280a205580e2043819a2a2813205da1a209c82ea149824e2b1850603984d105dc4e215b92ee2eb8bfa4c5410f)) (q (ReplayFast.packedGroup 6 0x42e8a7a44e81964548e3e6a098ae6778aa242c88c26bb915e43f81c63478b86260419744b914644e8152436a17e42e8daa442915e451a23243f89e244e8e1685f90ba29e90aa245872a347819642c81c63ea909a12ea2ea5ad9115065cf7e3339a69054d15e44b91460548112273913a34889161ca8a7637f819642e81ce012a1da3e9910a454904e88c9a8243f99da42c4197451913a37f815204489ce42a89161ca923e54b90e633c90b1054d14642a89161ca99de3df9152457896e42c89ea8768cf242e923e439410f16b85ea04384e216b410f0438a4228f861e1858406525410f065800208184fa08983aa02081526a2a1066b1823613e810d08dc36a0cf991a15c99d5089c1528418a3e3728196000891a69f86ea6b39b12177983618c8d9620b803e6c542070549755065c07a0b08e5a042961e88a8ac269282f5054ca426a7408383b85ae02081522668986841880e0698ad9054c5ae841898605484ee06582c213881a628f84fa372820608988fa26689a220386468348cd637442271289496083c03e167420705488fa0b08a4228f899a26889863ed861e841880e19184a200fa0d205b8931065c872054c99a261880697a880104ac2fa79340fb4798aaa328a509010c04203e87021c3a616054812a2618a3a28f8a428908a9239982720039012000807613683a28c49982665993e179827a4af41531bc80f904acc1e03e820e01d812a065a3129a68aae0108702007922206095ea054870e9858d7e13682060708aa22a9a4d688888c216f8a2a4c48316256897e2378d6a2e782266d683a26ea422709e866a56d42070838aae35f807604a819609b85b63068b3a068804203e870e01da69a985828601080fa1c0801e4888152081817a089a33d083c0fa010870e307a49e2cda33a09c8a4a36ea1a23be81529858a2a1259b8a0838a8a0708aa2099a22204c84164c4895a647910e1558c766d883a26ed420f01080fa1c3a49e28a9b8a09c94c238295ea007915601f8a4a868a47e01080fa054870e00384962cda33a3be870298582068cf880a280921a93aa54605e8416248420701080fa054870e0038a2a3be95ea985828222782067b483a276e42074118f0a16f8315054c0421728e2903ec15201080fa0888e2903ec15209b80fa39980421c18152985819a007922103ec15209b804286a84da16fa6161c789aa1be8f6616d91e6083800e01d95ea8c4904608182362c980fa57b8c223a5845647b94820cc87da3754237081a50a3fa83660d6830a7439d3a75586961778d3a4e5420f010a61616f820e1c789aa0568a2a96395ea94283166dd9311083ce3e30742073f083ae083415305481e78688ef9058d9be0eb9a71054c0421728e2a0068c1e05880429858f66172815236f8dba91f8d1607991e68fe87664a741e70568aa22a981e646e94fa542952623090e9058c04216fa616142820691f81622168d76370420714285be304a1a21344153985806b081815201a8202083cece6d34207081820e0809201083d2060e59ba5081dcbe0809b55054c3ae0e89cc101adcba0e69cb5010c20e3b98c1e28a81522cf807a458804209c8a4208d40430a581520838c1e3b98a2a2cf94c22bd804220889aa09b806a2a0991622a826a6b0406b0a581520838c1e3b98a2a2cf916209b94c22bd8bd68ce807a010882226a8a522f5a312486806a09a9abd054c0420a589aa307820e1be8f661c88db60818aae91f40430a58c1e083870a3b98a2a37091622cfa15a01086a240d40430a58c1e083870a857827201da3123b98a2a37091622cf8b261d0846626a82d2054826601a921a846a3fa06882860108d4281542d31c2a15a1a790350a5c712094c03e1c6420f0838dbe094872109ac26a16d9a5e0e69a2509ac0020e69a59094c20e09482720938a4a290a1a291f86f236f871a26a8b368ce8dba3398bf257aa2de17f807a3d08066099921a003806a93aa4fa691826a0e88372989881109aded246c8751094c6f20838dbe1c689aa2cda33a36e807609b84fa10f8bd616d91ba24c80020e8a31201a921a667420f2cd8c128ae8b363088bd22f694c6246976e083819a01e827208dca368b7420f2cd8c225318bd22f5a616485976e14d9196095a4d605b800d07cd1aa09a419b00f81f20818dbe30788722aa88768b28bd250084463d986fa2ab820e4fa9a8e6f9a09a942819a1e1420f36f8c1e21d97064fa419b32a8c7a066420700f816207c8f661be87121438aae2938db607f982617e8501066ceae0669f2107fc5b65268c1a36d8f11066c3a2754417b8fe87862e2a545058c70600f8f661be81f217285be05ea3fa1e1a5461208b8a750a50a2c99b8a2eca58e6bd8d7a343940277d887221a8dfa19b8162066417b07c803e05d817a03982ae94241f716081124c4931a37b931507cc03e39c41b72eda64244082a25a78f325b441af1e18f5e1fba4e9066cc5a06681ae19e9fd506bcc5a06b9c9a7f283ea07c419b316819a) (ReplayFast.packedGroup 6 0x3042f725d82b60ea8e227b68d3e7b742d324b80410adc2b67f19fc234e9fb10adc2b681c8d4281842b73518d3e817427f5099285090cbe62f38e7107cc29e06ed2ae06e82b649d41bb07c82424a282524aa827e18b92861a590ae1f481ba4a482960448c021608dee4a942b707c82424a282524aa827e18b92861a58296415a3e616092820448e564a9427f09492aa09f8bfa4a8427f090928a08181f209492aa42b827e41ca1260ad928683d92821a7829616092a662f88d249d81ba04442b709f82b64a581f2090928a41ca12609492aa3598206415a27e4a0a11249d42b709f907284982524aa92a68b992a109fc2524aa8d66081a13a86c8da609f929d090c2524aa92a209092820b492765bd92a509fca662d3424309492aa36c909e40a8242089929e4a886ce09f929630c8ec2230809d09fc6ce23c8ec1090c20609492aa089929e4a88d6607c929229a8bf6090a1a28f98076044a21e1aa92823498db247f90964a5885267c928d090c2524aa928618a82524aa8206089929e4a892922c383fe4a599f24a3908240a86ce3b088c22fda6323308b8e49e41f3090928a09492aa4ab92a2460927e30d86321268bfa7c881f27c742434ab820649f82524aa90ae090929e4a98d1e4a88c360ad8f264a1909e48f902a2428e8a88ca0c5090c2424a992ae49f82524aa82568e7811209f92761a197a24d5427f090825609492aa8e781124a992ae49fa17e1a692820a5867e160958d090d2ae4a98d1e09492aa359820649f928619c862e8b48f1642582428e7a10e26e8111094d2ae091c2f64a282464a182521a582960bd885a4a242534a8927a0bd928a09192864a9927e17ba3ae4a042474a8827e0bd928a094927619d92a6276a2d2425909a86f8fca0949276091867635c8206055927a6a58b8a4a0900a25e8ce6160850212985f20db83720669a4649f427f0bd928a0949276081929e29f8e3e67798ae2a8a2424a9890a4a39aee26188f209f92a24a592862e18cbe25e846616088210bdc25249d82a60be42530bf9286220928a09482f50bfc20617482fe4a782f64a2a18a38f98ae26588190bfc20642b82524a2a47e41b84be01d82fe01081220b58a5e4a842ff08182524a290ae41b85d21a9a60205587390bec2f649d82064a781664a9890a88c928e2e189e20be928625e85a249e42fb4a782f6081890a88c928e4a981660958d7e215848632f92950bdc2064a7816629f90ae91f82d248880764a092a6258858e0bd928635f86b249f905a4268fca861928e88c87dd0bdc20605982d24a092a61638a250b4c1ee84fa0fe49f83f64a1425309291324a982264aa824a09c81821b38a8a0948ce60b482ee18992850b4c2264aa824a09c81824a982523398a8a0b492a61b39a7a4a182ef393a1590b4c24a09c89da0b4928216390ae488863a081909a42890a63f28fda3cd960656086fe32a92a10b4c24a09c819e42b807607ba0d204b814a4a58a224a842533b7a0363e3858e849928269ea0fe4a142270a9822649d824a4a9a39e0448eba33d86d61b7422709482268a9a34e6ec863a0448eba45081a605f827b17081023d0822e099c0a6011422709482a64b782268988eba04442530a986ce2a282068e292ba3498db24268fca82189da1639ab21d7882508dc0aa45542272c5865e3bf8ce618c86de4b74207054984e073ca8a12381523838dfe4ee419737f8131054c96e0548dea0688a8a62b848e37f92a606588f25038c3237a81a22a893da62b8a8a123819623c940e677811221c877e62b88c289089c23739922339827206088922799311065caa24f698ae23099de04480424fd8dce2ff8ce68b1415337aa2220684033451822643d915e08181960548a6e245872e38081ce0448a5600c85c608d90e61a4825286042370918d7228b98bd00cc22643d81524578e02276820606589161ca90da876803245441cf4578d1e0548e02276822643d82060658a6e245872a87890da0738f56428906a83d90e5089c1960a98151081c19605482a242c419708190f605481968e290b9081d0ba451820642a84be41b420705489da4578e0205489161caa17e436952e42c81ca33c82064398882454420729b8d2619f8df68e0a2ad065c2aa42c4153451822642c89ea05490f6065915238787260998d2243682360448a6633d893a3e5907e37690e683f8205099c15243d822642c85a6065915238787262c6811208dc2365db90b908dc15243d81965bd9151089c1960548f7a44b419705490f644b872a1cb8196436858e457865244e822642ca212230a1a64398d724318bca44588f643f422705490f6457913a3818a7606590da348858e245872a07289ea33c8fae3ea90e63c1909a3f1916612990ce0a7894242e42070a790b9065d15e44b819687590b1065d12e05490f644e8d1e381872a1cb85a60a790ba83fa13e3a881ee09290e6433863a0a28d7230d812e2f288a243f99f2445415344b8726245872a05490da85f9146)))) (q (q (q (ReplayFast.packedGroup 6 0x868961d098c1223ad40ab00684d600684e200f871215a869269a801a022817629f811a0b3803e01ea6020268fb688ca26e0988a9606e80aa45a408b022a2321244263316893e97aa60245a81b9046e616006c03e09882a2046801a1378711006c03e042826233685f610a838231786666748019046c03e09882a20468d36534810a336812608f84ea09c8e0a97e8e7d046ccda36f8b36046a2ba09c42a3098819a13aa47d098c2ce00f826201082a21be819a3d9824a3c48af233787060b842a30988bda00f8efa13282a20af42e31a686a260c42bf1c485f60e19831046ca4e28d8a4218181190a2c28a5eb4263098803e0a88e71006c01a13442a3136a1a209c961e2b88e090a2cd4e0ee83b27c9426300f8e72346803e39c86665878ae297e9831096c20a06e40ab02a80ed08dd34a0dc939d08bc0561f180966f29ffd07ac2621ac84c60de8619077c0a602b844e2ad845d071c1c652d80c60b841c738c8dfe4f041ab0af8cfa1908c423b5413f846824a095a1d628286be128813e3de91f21128f4d04fe04604f418b1218021052c48a008413f06989fe29f827295da27a08b8f4208d402b0b082ca39c40270cf8315008c02600880c63de402700a814a009402b43c8dd200a81120a2a11607a8fbe06a966e27d8be228d876221d81de0ba84a293d402b03193ba0e593c24ef8406359a1a24de8be2836862e27240270089bb204493ba009813d008c022092802a44c40234ee92c20088a8a0a883a500ac0c606e93ba4ef818a00a8ffd062d3be4ee93c291f8cc64ed413f101a47d031d0f207180c604f818a04481eb3ce966e3ef96c9031c1c64ee802203193a267c93aa0bb81e9031d0f20e581c64e993ba0088a8a0e9906e18ea47e06093b64f08d1e1e988e21d181121538a6203141c736393ba071813e062894d071d3b60e593c243c81ba008a2324e88b860a892c2092812604882d648b812e071937a3fb896634441c788c93a24ed83964f0a0fe35fa0924d4885659390624ea413f4ed93ba4f090f204f81c64ec8e4e0fb8092069a1a2096a49e2f884ce4e841c788488c2071413f43c93a60fa8a8a0bba2120e993aa23d813d0fad3ba4f08d1e0e593b234283ee29689da0fa92c1052e0fe05243ef1ab81490fae4a20ff42ef4ed8a8a4e9839630193c207ba0fe84fa0d215293ba04b8f910a8e2324ee8b2e09d8a8a0e9a2324e893b64f08d1e0a88fca46793be0bb89fe87480250bbd3c2347839606e8e624bd42a329f83964f0909a12e98be4ea937a20a87ea23c89865bc8ec10a2d06a37441c727f87ea88c93aa28593a1008d3c261380224ec93b606e8e4e071828a0528dad0a2c02207ac7460098111071cd1e4ec81ba43ca15a3398dd283f9352166a08e644904e4e9a12641693261ac8af100ac1ba4b081c64f08d1e2748a7624493b637482a209583a609ca23206093a26ae93be35f885656693a9009c18a4d490f210392c2092827201d82ee07a802600a828a384813a0fb42ef10392c2092827206093ba06e859a27393c210493b2295a03633982ee0fa93b5104c40e4b090f241b863a4ee81ba16693c234983964ed84124de8d722f293a288c99f24e993aa2ff8a6247f4413092827201d90f22a18d7e48381221f7440f4ee81ba16681ca27393c2349839609d82a21a093b20e9a2324ed93a22e18bca29c8fe235893aa4de8256215418b4ee89ce4d4839624a891243ca1a6103937a8e292c20248c0638d8189103d3ba4d483964f0a1a64dea0f64268fca069825a4e897ce4bd43ff8699379062d3c235c839619a8d2642388c283d8a6e184818a4ea43eb4ec937a43c93c20e58d720a892c241b83ea052843218e93521ae8d2604e908e04888ad0fec63a41b43ef04b93aa4d493c20e5932619f8c3e3498de24278ef20fe92f5052c3ea4de824a43ca13e07b93c20e5854a4c9828a35c812e10c814a4ea83723a4846a4bd43eb092819e09c40230ff81a60ff93b60fb83ea4e9937a12b93be4ec89da43c8022318863d0ffc3fe101c1824ed83ee4de84ae4ef8d2a35b8bfa55643ef4ed93be8f9811210181820fb440786983ff91f8dd10fbdaba4f043eb4ef937a0fa8f7a4ec89da18b89b50fad3be29a8bf6385937a35b81ba27a83ea4ec8d0a9328fd23dca10e3688ce633d811206f9d5e25743eb4ef8bf620f8e164de8a8a301a38e35b929a55643df09ca37e45541db0ba807a076430b377830a0ea83ba74b43d320ca5f22f843c335fa3210efd28e0aa93d1034c0d24f8423b127823a0ee83a26ee40d303493190ebdc060ee9c410e9cc060e5c2064f0439324c99be0ee9b150ddc4ea09b86150dbd3ba18c94490dac86e487417376a81720eea02d0d4e46610191f90d1c2aa08943430d09de60c99bb50d0c35a0ca9b710cfc33e78a8326704433f0d68fb1034c0d206e43170c59d9d0cec8860a643234c282a64ac431773e83426d6430b12d8ddd0c1ceb6032a2410bfe2222a888a50bed1da1c740c31e48b92) (ReplayFast.packedGroup 6 0x8c3a0e1043cc0a0108bda04340e70398bd630280422f3a3762f68ac20ba88aa043c4a22aa40e730280422f495aa0a080e601e810e6afa2dd043c0e601e8c0a2f4804256a82820438a428b7410f2f685b60438269039cc0a2f48bd60108bda56a8282039811609b81c25b64117302804261380e63028bd22f58ac20108bda56a884a0a08ae20348dbe04581fe070caca0e88001045c50e142824a09584d21708dd1039cc0a2f48bd62b0804256a884a0a08ae22b481a27fc9abe36f85b65bc96da142824a14384d22ea85c206d9fe5034ddba7fc83a27b4404b0bd82b635183aa388401f096804a034801e0bf81c2841811613b80e5034c04a09680ce8648a8a2a6813203482fe2ec8196243425b033a192096804b033a1920128a9a0348a8a04ca2422a9a4d626589c20bf88f290581962448262834a162820812e09f896612f42633478a7606e92fa0a692b21df913d012c0ce8648a8a8908aa226582fe03492fe22d819601292b1096ca8a096801e01082fe07082ea84181565b380e604c8b4613b883a0ad425b041a2422a281321208a9a03480ce0bf8bb20658b8a7d1a0620ee83aa9389dc67b781220498e5a45d830603291ad045c0ce04584a2149803e00389760bf41e71c08501078cd3a3659449077c4da20541db096823906fce8250d41b348b99fd06bcbfa818419b0198102099417731a8ca6326415b056a0668188c727d1415b4499f523198c967d540ff2cd80fd04ac1c20bf821e08e410700682d103fcbda30540e701e8099009c2c6039802646140e70399c0e80687c680840e70399c0a1f2a01d039c7be1ee40b783a835d02ae2321cf80220a78ab22c08afa269808f4b18cbe4b3401b00f80e600a80aa023810a019a6e602d801a5348d360e2823e2f180fe1c4810603a80f6077a23209596f25f2a1aa06b8289041c712088818686881dd03fc03e039808e02a80b634da6e6534801a0e287064768bea03f408f00f808e02a80b600680e6042810600a86a641b4107199a0ce925408f041808e293a1aa05680aa039803e02d810a006808e0f08a4e392828a14280769a6a39e06b817688c8bb204a88a5056c03e041870666e408f041870600f99ba03980b600f810639280aa056a54603980aa02d803e3928106056819a0238785066c0aa02d81061c1810a0068199056c70600f810a0068176056808e066c8160e3408f1208242210808e0d69d4e3199d51056c17638f870600f801a4c48816056961e1d3884204ad796023410700f80e602d80aa1c491da2fa8bee00f8d36534801a03fd6da13f40b702d84ee0a880a902dc03e1c480aa98291d902ac03e0398e7202d871202a86a61a884be06681068d3830e03f410700f80e6041816a39c4107066803e02d871202a80e639c807a00a812291f82d654b826212f80ba03fc03e03f812a06e81060e683ca787412b04a81b903fc0fe06f81b903fc3b60e780fe3cb81b9066c0aa09280e600f8e7200a819a588816a0298091066c03e0398e720ac80e600f8e7297a80b61c480aa1a684be1a886a601e802a06681e20b582ba04881da0ed83aa06c9c7677583f2798803e39c8ad61349e46146936a91f8bfe13e81e65ea41db00f80b61c480aa12f82ba03981da0e69c820f59de9076c0aa00f80e600a80b61c484be39c9e5e77e83e2723819b05a80a6098a47d041de8e0829bb902ac03e02d80aa039819a04141bf00f81b208286c66f141b300f80fe0ea9e49066c03e0398e7237c80e6066a252846419b02a8e41046c19a0464107041a3f9047c2ea0698df22b1811d03fdf8a03f963106bcf5e2d4a3f9041ce720baa1062d181e502dc0aa00f80e639c87060ba8b4602da252092825604185ca06b40b700f80e66a78e7102ac0e600f8e7202a84ee039803e39c80aa13e84e202d8ac60b7412b6f4820a7c240b700f80e602a8e7202d84e213e82dd02dc0e600f8e721c4807a02a826e05d8e3e29f8fb62af8b3284680b61a5982607688565eca0ca24f40b7039803e39c80aa13e8b3207993122af826e05d8e3e29f807a3ed91aa24f8a965ec98268608d320c381b20cb40ab00f80e639c807a00aa1a209c809a09381be02d81061c480aa1348ac60ba40ab1a780a9041c2ea2b18e0902dc27229280e600f8e7201e802a02681be022887a2a5a26e88c810691fa1a205d8a7e3ed82be1c182ea84184f21b28abe2b08ac63cf8c4e34c877225280b6120844e04a82ae11c42bf5d58e7107ddf1e7fd8c7e80141e7150819a47090de1cd41bf309886e5d7411b839811a7d3419b83983b60e69ee5046c3aa79940e7046819a0928a8601080e600f8e4230381fe9858f65066c0e6066411b039804221c803e29f8e3e24d8a9e261811a066e616066411b010824a1f48f126099499039c1e63be89aa046804200f871209b96c20b2a6162f6a61e042887221a8bf266e85be3ad81be0388e422a280e68c381325008c4e07d80f61209faa5fa82ae7229f427cc833a6f342a30ba8ac2)) (q (ReplayFast.packedGroup 6 0x74483a279c40af01185ca006885a648824a293887285784de0418126125824e0488c0a6f789720c08a4a45580e202b870200387822d680c6032c1a203440c793a878602ec0ba17585de7b18c827b240bb74483a279f8c8279e40af1c085ca0068eca2ec800e01a923606d8922951406b0348f0a411406300fa15a35f825601840470118e4e01a40ab0a9938d01ac04661384a24794047011892e02e404702e8db6011805391f887221a8115011c052011849a01f8aaa04f80a9011c0ba36d887221a895602e804636d8dbe14d8a422ab850e142813e1288546173404701480ba3028c4e2da8b5a2b78db614d886a21d884a01a81c214d80ba21a8db621288723028c4e2db8ade81e813e049804688c8a9e03d80c901ad92606681aa01aa509014c0ba36d8c0a14d882a23c881e014849a4108c5206aa50a2b7879a02b8876212819a01ac06a096405320a80ba36d8dbe14d884a3d6a0d664981aa0148126050408f06e89a62ac829e02340bb1288e7102bc82a85b40030438001029c122049813901fc87239c406739c803e371406340491fa1a5869213aa1c1017e48a0b18de647340530b38509013c422316402b0588931004c2aa4c2400b017800a801802a00484227c7804e0148a8a12397e68038e3e062401300a804e6b39ad2004805e0318e3e005a00e6419eaa0818235017c05625ba00d015c01a39140131b3801250f92421269f1d004c04e1b3813e06e8a8a169848e004829e4b992b63478479004c00a8018c5a46a804e2a2848e1b3813e06e85a60149ace6b4824a2f78c5267c8b5a2db81928c980127fd9e1e7f79bfe2e1822e4f8932a349847900adfd200a8052018402b00a8021014c04e2a2848e01384827c784a200f8aa22ec8eea7fd404f284801a3938a1100ac6e21289f1d002c04e7c7800a7fa8c8a00a930d013c052128400b019805e6ff82a27c788c200a800a068807e4bd930a1b882a60aa9fd24ac81ba8d39bb2110811278789c629595820358fd20138056837407f1bd92f5002c05e6ff80660029f8a082806f04f81b9002c05e6ff8066002813e06e820209a406700a806300697e6803405f0a89f1e0028c2a01786ce97a9ff607d806272780660ac85ba7874067006a222284406330a800a017806e0b0819a040816a95c9df6953a06e1a98aed017c00a01b87c22d1a0ee0a89fde00a800a4bd86f60989779014c02a00fa00e054931900ac02a09f829a00adf1e00a82666ff402b0029f1e00a82b27878336014402b002805e7e284f280281fa0889cda00a96ce83b883e7fe9fdd00ac05e7e2822a002807a78c9f1e00a8c2a6b39ad20189ff60cd9e1e02b916e116995d018e106002405f0029f1e0d8805100ac00a00a9bfe033807a0d983327fd9e1e02e95ee05f8de500ac00a09f9f1e04082c2066802a014e1067fd402b01b94e607480a603c8a026b39ad20d883367e29e1e110995e922855a1e3a54d002dd8a01781fe002802a6ff80a66b39ad20bc9ff60ca83560189e1d00ac35a0d283260ab400b017805239c9f1e00a81fe01f842e10d9e1e7f486e20199bfe03b8009019c0a6066a6e6019a48a024a56623ba2fd01fce726b39ad21984053014827e6ff828a1264053762827e6ff805207f805e0f18416787a5a63b68ec60a0886e01fa31107fc1fe6ff827e01781fe6ff82ba7fa9f1e322930d0aedd8a09f9f1e39c834e0c79ff69069e1d0abdf1e7fd904a78741ff07f80cf0339f1d07fc05e1198e7207f8cfe78741ff01784660408e72762834a7fa8c8a6b39ad2002823e10d81fd0a0c2da7f7405f0a89f1e0179bfe762834a4c380ef32191f2006a00d018c0627e2405f01982a27c79c9e30a805e7fa8886322940a82988ba3d282821e7a21203b405f0179d8a0a89f1e787831e7278e720da91d67f7405f0a89f1e7628c2a0179ff607d834e4c342a30339bfe09fc27e12840cf033829b1289bfe0a2c03e0078a1109fc03e0878a11035c33202583da035426b13b9cd9099c3660d29ff68419d89098c4f213b918a80241ff1b89fd103fc01a1c840832cd80fe07f808230641ff03f8dba36f84fa30288722a981aa587a61e0be83761ac924506ac6fa3d98aad03fc4fa03f8c1e8b286fa3d9886a2f496d9039e61e698408330280421288bda0208a4228d8bd2302a2de019807a09b806a07f807e095824a0398bce06a889e240878e09841ab0108a8a04f92a206281c675091e606a8f5236fa1ee11441ff2ba8c0a57a808209b81fe26383de2908a362f4a2de0199f0201e80422f38bda12882560928dd289086c21af8dbe1da854614241ff0208a4228d8bd2302a2de01f807a019826e09280e62f681fe01a82630108bda210a50a096889e3748a028de425b04f92a244089fa20341ff3028042128408309c8bd20398c0a0108bda6458aae02081c31288f65043d9be0e89ae1020c99a2f3855e0209479039cc0a2f480e6043807a29f8a9e261a2dd045c26e255410f0438bce2f580e63158c0a) (ReplayFast.packedGroup 6 0x11e80ca35f87de215802e50340b3450807e037906e83fa13e8c280b24e583820349341037c02601f80c626940d7450807e18e865e41b92dd009c07e50c802628140d3189837211b9e4d000c00203940cf0008149032c0020db40c7000813d030c0020f440bb00081c502dc0020f940b3000852102bc0022ef40a30008ec1026c002964407f00093b901ec0024d4407300092c101bc0024ef406b0008e4d018c0021ae404f00085cd00fc00206f402b00a93e100dc0020a38ec100ad3da00d937e000804e00f802a4f4813e018806a289858e52fa13e07b83f652a406b018803e019c5a6289404f013800200a806e4f44063123802b00f8a8a00a403786980620918035018c04e000803686880761cc95aa35f803e41b81ea1f7812238493ca00b803e0aa848d00bc0020958d7e1218c321268c5a69b9f223c4936235586e647e84de00b40472fe86320a3800900dc00239193da00da4d6011825609c81824f7803e1b48111017c002040824a21c80b61488659013d60200f40474f7800200d8ec22a2803e123937e18a8046012c872017404700f862a2a2848e4f18bf63078009010c2aa06e403700f80364f7403f00093a100dc3464f4402b0ef93d20a9a38a4b140270aaa38a06e402305fa34e0698279007c002128401b0008021005cdd2000c01a000801e477801e86b8015007c026007825d009c016172801e011802a0e4804600a80020078036005870204299c200982560b2803e8688e6608f9222013923900fc01e011802a00580361c0817200080de04299c200982560b2a1a2399823e488840a1e18f5e3d28bfa814818e72c402b007802600082ca00580422f687d2476a1a2987804e077401f087896e04180460078061000c02a041802a0108046000825e011802a01080020098256005a1a2334804a3e7402b011801639c87020c68026087801e08e401700f8016009990600f804600a801609791a500ac2960058026180802a00f80166418025005c03e0059906477801600f80460008129005c03e011801625b91a5005c0660a58a7e12a8015019c20e03f40630eb9b6d016c1ce4c6403f0418026010804600f80020a582568e7805a17e8029016c61e1408d829a1403f26a829500dc05a00d803e765403700d9005016c58600d9f51013c02628c8a4628f9172160825e361a1a21c7818240e840201688768b285ca5d9804d016c25e01685ca1e1817a06b8f5d016c0268688182160825e3608bb215e875601382220868796061404f009a3fa3d781121c5a4128fc404b0098d86011860217e873a479a2ca079402b0098256011801a0a58696097849600a9a763aa91e5011c2ea2b0804658791da0a584ee8684047006804688880468698025011c05a0ba8b46841801a9858156019829601880261a6a3fa90289760ad804a011804d018c01a0ba8b46841a616055801e0188e2a2a880c1019c2ea2d1a10601ea61605582c21c084ee135860e009801e02680632a680f6030405b0ba8b46006a61683b81561c8865a04684ee01681a200287f62a2889636498d606598cd016e6160ba8b46046865a84181560788471011cd420bd403f0ec8009009c046985802600f801a031403f3be8045009c0463be803e01880460108026016812650090be1258bc66e2817a0a140630118042009825d016c5ca02c404701a805a00f806601c82c201e80461728702135814e05b891e93a4047018805a01ca10600f806614984960119a4604740630a58062016407301a805a00f91a6019825d01ac05a00f806664ba602587a24e2b08ad233b8ba605b817a2e5405b0068722006806601a85ca006a602983805a1c786a61e1406b0978659019c01a478803e6488066009827200f8dce13d84fa069852e57aa28e08e820a094406700f91dd018c6a6125405f2fe8009016d61e090884205d8159013c3aa7bb404b0129fc500bc02e0ea9681011e3fa05b897500dc3b647d402f79283b67a34027055800300980460068722125802e011801a0098722018829600d812614d869e39f903609b8dba3c481a2000402f011801a0098f4600d8066469992214b8a4684681da14b812604880ea539a3c600b82d68fea546351837e01c83cd00dc0260118a8a20898ae04c968604188f21ce804e0c28c7600d83cd009c0460068026087801e0418239009c04600680ca00991e601f8aaa03e8059009c0ca02b8046172801a21681261c0849609ca1aa1368dce21c8876028906e89da3ba0178292075800e1e0806a009923617585da02e9d120d0930d032c04600680ae16f8126048884e1d2a1aa3738872032906e12f82d63bd91e63a58a1e0b99045032c01a8f48d02172885a09c84da006800e1e1a4ea031870202e80c9031c1a247940af01185ca0069922092887204180ae4798aaa2a395f102bc0460069922041a15e137824a29085ca216812614d8702028884e6e286da02b40a305ea54693a80a293b8b9600b82c6744a28e6de40a3028817a93b8b96))) (q (ReplayFast.packedGroup 6 0x9c800213a80060028002095827202084fa34d8d7e00389425348a5201da2de20a990601a8a8a031a232123848602340030028006856806a0048026001800a09582728288d7e856809a2ab891a04489ce28e8bf237a8a8a031811612381ba00688c221c84861699c1a000908a2d2829e904863a4b2a2368d0a12a2ed99f24b34013001800a09582728288d7e856809a01d87de0148069003d4d239c8d363aa400700480260038206001801a8e281ba0aa85a64e3930a19290868364013001801a00480c200380260818006006a0da4298f360c885a208c401302a92bd003c006006943a010800e8e292e5003c00650e82a6006400700680c606e829e03181ba006800600393764568ab24e7a47e8c280760408e1284f934a03181ba00680261698a8a12380ba505801288c802a18991a1004e30a84f800a040815e02f8a8a123934a5058c3a8e9801a1dd812e91f802602e93fe35788c62de802a27e880e021801d003c00603181ba00680261698a8a123800e03181ba00680261698a8a1238d1e005847a004a13e2899321004c0c606e801a00985a627a8a8a12380c2004401703181ba006802616989ea2a2848e1b58016004802603181ba8c2a13e04b80224c88c36537802a67ca2324e18f924e0402300980c601981b9007cea229f804e394808a28f85521598501005c00603181ba00680261698a8a123800f289934d001c0c606e801a00280261698a8a12380ba14481ca348a102003801629d80064af9a7a35c8fee425909a2ed8f0201399f288c853e04492ce4b285e26d04007144800e005801a1bba10200280263488a8a12380ba03181ba29f8d8e00ca47e060807600783c600190e2013819e04480a61f793823588bfe5488a6200a91fe67c9385007c24a0098a8a123801a018906e26f8292432803a23094ea67c8029001cd2207285a627a9a7a3668d723fb8946426909e2f28b822df8ea63c08f8640a802a08482162e6853e27e80963f78cca2a78eda3b888c23f98fba3a18e8e3418c2e03689128c78cba001878a2f08136226401700686264e7400f0058026144801a03181ba27aa1022a2848e39d801e0038061005c01a144a10203181ba00985a627a8a8a004848d002c03607e800a005801a0a7802200b403706e803e00d802500fc01a002802e08980c900dc00a03192d600696f600b400b006824a00282aa84681b9002c312002802e00d803e36c90a63cd865218c847e4c2403f12380a2011802d00dc27600b943a008c07e27b8071002c02e002801a00d82aa0d181ba456802100dc01a0158025002c03e00b807a4d3862a01681ba0aa93664da80a2012935a2fd8036002405b01e802e031805a4d9403f00ba0fe01e803e016c3464dd403f83f90d601e802e4d9805a028848e4dd931e2308c3611d909e40a809d00bc05e00ba0fe00f937100bc06e4b8802e952403f00fa1a6017403f453805e01693465148d26081806e06e803e162a47e028944253f8076230916630d847a427902a32e809204883aa06c812e3ac40935108bfe4fe405f514914e01b939a35c805e06e80c650da54a6eca2a68d3811229589c602b93720188e5e0f1814639a809223293f902bc05e06e80c601ba54a4538021017d4524e6806e0a792e2510805e4dca13e07b83f64d1405f01b9442514939a19282061628cad016c6b241b405701594365bd92d6092a0fe498938e50e92ea18a979a44c405729f80c606e829e0158312028848e2a8a24293588c200a8986265811201c94524b88d1e53a824a83f8ea2498a0d201795225d3404f345918e5d9887660340130068e324ac92e61ec92bd003c00e339a38a004a13e41b804e3b9401f430906d004e38a06e863a1ad86b202d801a00792ee004931a4bc805a2a28cae123401f1ada412006a38a02d863a06e801e2a2848e38c848a8978e61007c6b601380b601a9075003c01e031800d007c0b202b801e00680ce4da90d60fe8e25033c01a0078f7601381ba02c80ae0338b8a3899f8618e884e41b40cf44d906e1ac94464e482068fa40b302b801a00780b206e8b0a03387ae4b640cf38986522ac40b3007801a03180b24d982a64ae40b303180ae00680b2033942e4b5864e38940cf00680cb0a992e502cc0c6068865202c40af00680ae4ac82a60a7930a03181b902bd31a4c3801e4bb801a3dd80ae031a2924c292f2276894502bc01e4bb801a4c686524c38e323dd81ba013a3ea7df86b24bc401f00680ae031a13e06e8e6e02b8a8a006801e18e8e26123401f00680ae84f8a8a1238e320338e26030a3aa00780567ca400f01a800d02cce2638e816502bc0ae01a801a170a13e41d85a20c840af84f801501ccd8e009811233d807291f81823e6a0b641480c606e8a8a009801a12380ae01585a625a8aa25e5407304480c606e802601c89f24b9407f015a24100bc0c607c4027513802603181ba1de8a7e450807e08180d602c936e1628d260a792de41ba47e092807632b93961ac9342) (ReplayFast.packedGroup 1 0x6095800a09c8002003849613a8351003c01a0018256))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z800:=zl 15 0 [14,13,11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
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
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3469:=zb 15 0 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3606:=zb 30 0 (by decide)
  have Z3609:=zb 30 2 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3795:=zb 51 2 (by decide)
  have Z3797:=zb 51 3 (by decide)
  have Z3799:=zb 51 4 (by decide)
  intro h8 h16 h22 h70 h72 h78 h84 h90 h94 h110 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28665 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 51 5 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z1175,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1175,Z1175⟩,⟨Z1884,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1884,Z1884⟩,⟨(R u22 Z2754 22),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [11,37,47] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R Z2099 u72 72) u120 120),(zp false [20] [40,46] 1 0 (by decide)),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R Z2970 u26 26),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1507,(R (zp true [14,35,55] [] 0 0 (by decide)) u120 120),Z1507,Z1507⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3270,(zp false [18,24,53] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨Z981,(R (R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z981,Z981⟩,⟨Z1656,(zp true [22,26,47] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.1.2.2.1.1,(zp false [39,51] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3575,(zp false [23,27,39] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 57 3 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1191,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72) u120 120),Z1191,Z1191⟩,⟨Z1944,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1944,Z1944⟩,⟨Z2810,(zp false [3,53,63] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z342,(R (R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72) u124 124),Z342,Z342⟩,⟨Z1385,(R (zp true [11,55,61] [] 0 0 (by decide)) u120 120),Z1385,Z1385⟩,⟨Z2178,(zp false [6,17] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z3067,(zp false [17,23,30] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z618,(zp true [41,61] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1574,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1574,Z1574⟩,⟨bk109.1.2.1.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(zp false [18,51,54] [] 0 0 (by decide)),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z999,(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z999,Z999⟩,⟨Z1742,(R (zp true [22,35,62] [] 0 0 (by decide)) u127 127),Z1742,Z1742⟩,⟨bk113.2.1.1.1.1,(zp false [3,9,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3633,(zp false [23,51,54] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 61 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u22 Z1214 22),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2003,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z2003,Z2003⟩,⟨Z2848,(zp false [6,20,53] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨Z459,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),Z459,Z459⟩,⟨Z1413,(zp true [14,22,26] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u43 Z2225 43),(zp false [17,24] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z764,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z764,Z764⟩,⟨Z1591,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u127 127),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [24,54] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3351,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z1089 u86 86),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2639,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2639,Z2639⟩,⟨Z3683,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72) u84 84),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u90 Z1284 90),(zp true [11,26,41] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2049,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z2049,Z2049⟩,⟨Z2866,(zp false [9,20,23] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨Z512,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),Z512,Z512⟩,⟨(R u90 Z1442 90),(zp true [14,28,35] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2242,(zp false [17,63] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨(R (R Z3207 u94 94) u110 110),(zp false [17,51,54] [] 0 0 (by decide)),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1622 u127 127),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u84 84) u120 120),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3488,(zp false [20,30,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),(R (R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨Z1851,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1851,Z1851⟩,⟨bk49.2.2.1.1.1,(zp false [3,23,27] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,⟨Z3735,(zp false [27,53,57] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 54 2 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1179,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72),Z1179,Z1179⟩,⟨Z1888,(R (zp true [28,41,55] [] 0 0 (by decide)) u120 120),Z1888,Z1888⟩,⟨(R Z2781 u120 120),(zp false [3,30,51] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,38] [16] 1 0 (by decide)) u8 8) u72 72),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1360,(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,23] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u90 Z2990 90),(zp false [17,20,24] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z589,(zp true [35,61] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R Z1514 u94 94),(R (zp true [14,37,55] [] 0 0 (by decide)) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3274,(zp false [18,27,53] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72) u84 84) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [22,28,47] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk49.1.2.2.1.2.2,(zp false [53,57] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3586,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 59 1 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1196,(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1196,Z1196⟩,⟨(R Z1966 u6 6),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2835 u120 120) u127 127),(zp false [6,17,23] [] 0 0 (by decide)),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z346,(R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u72 72),Z346,Z346⟩,⟨Z1392,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1392,Z1392⟩,⟨(R Z2203 u110 110),(zp false [6,27] [40] 1 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3075,(zp false [17,23,54] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1579,(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),Z1579,Z1579⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3317,(zp false [20,23,30] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z1003,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Z1003,Z1003⟩,⟨Z1756,(R (zp true [22,37,62] [] 0 0 (by decide)) u127 127),Z1756,Z1756⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3641,(zp false [23,53,63] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 6 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨Z2017,(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),Z2017,Z2017⟩,⟨Z2852,(zp false [6,27,51] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (zp true [19,55] [32] 0 1 (by decide)) u84 84) u120 120),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1421,(zp true [14,22,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.1.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3169,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3169,Z3169⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1599,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u124 124),Z1599,Z1599⟩,⟨Z2456,(zp false [27,30] [40] 1 0 (by decide)),Z2456,Z2456⟩,⟨Z3412,(zp false [20,27,57] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z1094,(R (R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),Z1094,Z1094⟩,⟨bk107.1.1.2.2.1.2,(zp true [26,28,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2648,(zp false [3,18,53] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3708,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z161,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),Z161,Z161⟩,⟨Z1306,(zp true [11,28,31] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2054,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z2054,Z2054⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [28,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1466,(zp true [14,28,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.1.1,(zp false [18,27] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3220,(zp false [17,53,63] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z883,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),Z883,Z883⟩,⟨Z1626,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u124 124),Z1626,Z1626⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3496,(zp false [20,39,63] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z1152,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1152,Z1152⟩,⟨Z1859,(zp true [28,31,41] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3759,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 55 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1183,(R (R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1183,Z1183⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R Z2785 u86 86),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1368,(R (zp true [11,41,55] [] 0 0 (by decide)) u120 120),Z1368,Z1368⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z605,(R (zp true [37,55] [32] 0 1 (by decide)) u120 120),Z605,Z605⟩,⟨Z1518,(R (zp true [14,38,55] [] 0 0 (by decide)) u120 120),Z1518,Z1518⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3278,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3278,Z3278⟩⟩,⟨⟨Z991,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),Z991,Z991⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [22,31,55] [] 0 0 (by decide)) u120 120),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.1.2.1.1.2.2,(zp false [54,63] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3609,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3609,Z3609⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 59 4 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1200,(zp true [11,14,41] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨(R u70 Z1973 70),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u120 120) u127 127),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2839 u127 127),(zp false [6,17,51] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R Z350 u72 72),(R (R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72) u127 127),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1397,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,54] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3105,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [55,61] [32] 0 1 (by decide)) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1583,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1583,Z1583⟩,⟨bk45.2.1.2.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3324,(zp false [20,23,54] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z1007,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z1007,Z1007⟩,⟨Z1774,(R (zp true [22,41,55] [] 0 0 (by decide)) u120 120),Z1774,Z1774⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3654,(zp false [24,27,53] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 62 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120),(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120)⟩,⟨Z2022,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z2022,Z2022⟩,⟨Z2857,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2857,Z2857⟩⟩,⟨⟨(R u78 Z496 78),(zp true [22,47] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1431,(zp true [14,26,28] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.1.2.2.1.1,(zp false [17,39] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3179,(zp false [17,30,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1604,(R (R (zp true [19,35,59] [] 0 0 (by decide)) u84 84) u124 124),Z1604,Z1604⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [27,53] [40] 1 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3433,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u22 Z1100 22),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1833,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1833,Z1833⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [3,20,27] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3715,(zp false [27,33,51] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z176,(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),Z176,Z176⟩,⟨(R u90 Z1341 90),(zp true [11,28,47] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2061,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z2061,Z2061⟩,⟨Z2942,(zp false [9,51,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1472,(zp true [14,31,35] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk43.2.1.1.2.2.2,(zp false [18,39] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3236,(zp false [18,20,30] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z936,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72),Z936,Z936⟩,⟨(R u16 Z1633 16),(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u120 120),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.1.1.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3505,(zp false [20,53,54] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z1160,(R (R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1160,Z1160⟩,⟨Z1873,(zp true [28,31,61] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3765,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 55 4 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1187,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1187,Z1187⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u120 120) u127 127),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2795,(zp false [3,51,53] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z320,(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),Z320,Z320⟩,⟨Z1378,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1378,Z1378⟩,⟨Z2173,(zp false [3,51] [46] 0 1 (by decide)),Z2173,Z2173⟩,⟨(R (R Z3047 u124 124) u127 127),(zp false [17,20,57] [] 0 0 (by decide)),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [38,47] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u22 Z1534 22),(R (zp true [14,47,55] [] 0 0 (by decide)) u120 120),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk109.2.1.1.2.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3282,(zp false [18,30,63] [] 0 0 (by decide)),Z3282,Z3282⟩⟩,⟨⟨Z995,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,35,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,6,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3617,(zp false [23,39,51] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 61 0 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1205 22),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u70 Z1985 70),(R (zp true [35,37,55] [] 0 0 (by decide)) u120 120),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2844,(zp false [6,18,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1408,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u84 84) u120 120),Z1408,Z1408⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,27,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1587,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u84 84) u124 124),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [23,63] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3333,(zp false [20,24,51] [] 0 0 (by decide)),Z3333,Z3333⟩⟩,⟨⟨(R u22 Z1044 22),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1781,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3672,(zp false [24,30,51] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1278 u26 26),(R (zp true [11,22,55] [] 0 0 (by decide)) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2044,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),Z2044,Z2044⟩,⟨Z2862,(zp false [6,53,63] [] 0 0 (by decide)),Z2862,Z2862⟩⟩,⟨⟨(R u90 Z501 90),(zp true [26,31] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1435 u26 26),(R (zp true [14,26,55] [] 0 0 (by decide)) u120 120),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3184,(zp false [17,39,53] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1612,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1612,Z1612⟩,⟨bk49.1.1.2.1.2.2,(zp false [27,63] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3460,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u22 Z1108 22),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1841,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1841,Z1841⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(zp false [3,20,39] [] 0 0 (by decide)),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨Z3721,(zp false [27,51,53] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1348 90),(zp true [11,35,41] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2077,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u120 120) u124 124),Z2077,Z2077⟩,⟨Z2952,(zp false [17,18,27] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,61] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1492,(R (zp true [14,31,55] [] 0 0 (by decide)) u120 120),Z1492,Z1492⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3266,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3266,Z3266⟩⟩,⟨⟨Z960,(R (R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z960,Z960⟩,⟨(R u16 Z1641 16),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u127 127),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.1.1.1,(zp false [30,53] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3540,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3540,Z3540⟩⟩,⟨⟨Z1167,(R (R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),Z1167,Z1167⟩,⟨Z1880,(R (zp true [28,35,55] [] 0 0 (by decide)) u120 120),Z1880,Z1880⟩,⟨Z2734,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩,⟨Z3794,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 53 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z1176,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1176,Z1176⟩,⟨Z1885,(R (zp true [28,37,62] [] 0 0 (by decide)) u127 127),Z1885,Z1885⟩,⟨Z2755,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (R (zp true [7,37] [16] 1 0 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [11,37,55] [] 0 0 (by decide)) u120 120),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R (R Z2100 u72 72) u120 120),(zp false [3,17] [46] 0 1 (by decide)),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R Z2971 u26 26),(zp false [17,18,53] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [35,47] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1509,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1509,Z1509⟩,⟨bk45.1.2.2.2.2.2,(zp false [20,27] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3271,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3271,Z3271⟩⟩,⟨⟨Z982,(R (R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z982,Z982⟩,⟨Z1658,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1658,Z1658⟩,⟨bk49.1.2.1.2.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3579,(zp false [23,27,51] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 57 4 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1192,(R (R (R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72) u120 120) u127 127),Z1192,Z1192⟩,⟨Z1949,(R (zp true [31,38,55] [] 0 0 (by decide)) u120 120),Z1949,Z1949⟩,⟨Z2813,(zp false [3,57,63] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨Z343,(R (R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72) u124 124),Z343,Z343⟩,⟨Z1387,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1387,Z1387⟩,⟨Z2179,(zp false [6,18] [46] 0 1 (by decide)),Z2179,Z2179⟩,⟨Z3070,(zp false [17,23,39] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1575,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1575,Z1575⟩,⟨bk109.1.2.1.2.1,(zp false [20,63] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(zp false [20,23,24] [] 0 0 (by decide)),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z1000,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72),Z1000,Z1000⟩,⟨Z1749,(zp true [22,37,41] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3635,(zp false [23,51,63] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 61 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1216 22),(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2006,(R (zp true [35,47,55] [] 0 0 (by decide)) u120 120),Z2006,Z2006⟩,⟨Z2849,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2849,Z2849⟩⟩,⟨⟨Z463,(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),Z463,Z463⟩,⟨Z1418,(zp true [14,22,28] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,27] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z767,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z767,Z767⟩,⟨Z1592,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [27,29] [40] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3357,(zp false [20,27,30] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z1090 u86 86),(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u124 124) u127 127),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2645,(zp false [3,18,30] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3684,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72) u84 84),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u90 Z1286 90),(R (zp true [11,26,55] [] 0 0 (by decide)) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2050,(R (zp true [41,55,61] [] 0 0 (by decide)) u120 120),Z2050,Z2050⟩,⟨bk49.2.2.2.1.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [28,31] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1445,(zp true [14,28,37] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R Z3208 u94 94) u110 110),(zp false [17,51,63] [] 0 0 (by decide)),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1623 u127 127),(R (R (zp true [19,41,59] [] 0 0 (by decide)) u84 84) u124 124),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3489,(zp false [20,30,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z1148,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1148,Z1148⟩,⟨Z1853,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1853,Z1853⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3739,(zp false [27,53,63] [] 0 0 (by decide)),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 3 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z1180,(R (R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1180,Z1180⟩,⟨Z1889,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1889,Z1889⟩,⟨(R (R Z2782 u86 86) u120 120),(zp false [3,33,39] [] 0 0 (by decide)),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1361,(zp true [11,38,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [3,27] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨(R u90 Z2991 90),(zp false [17,20,27] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z593,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),Z593,Z593⟩,⟨(R Z1515 u94 94),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.2.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3275,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3275,Z3275⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1673 u94 94),(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk49.1.2.2.1.2.1,(zp false [53,63] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3591,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 59 2 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1197,(zp true [11,14,35] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R Z1967 u6 6),(zp true [31,47,61] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2836 u120 120),(zp false [6,17,27] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1393,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1393,Z1393⟩,⟨(R Z2204 u110 110),(zp false [6,27] [46] 0 1 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3076,(zp false [17,23,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [47,61] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1580,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1580,Z1580⟩,⟨bk45.2.2.1.1.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3318,(zp false [20,23,39] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z1004,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z1004,Z1004⟩,⟨Z1768,(zp true [22,38,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3649,(zp false [23,54,63] [] 0 0 (by decide)),Z3649,Z3649⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 62 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R (R (R Z1250 u72 72) u84 84) u86 86) u120 120),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R (R (R (R Z1250 u72 72) u84 84) u86 86) u120 120),(R (R (R (R Z1250 u72 72) u84 84) u86 86) u120 120)⟩,⟨Z2018,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z2018,Z2018⟩,⟨Z2853,(zp false [6,27,53] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [22,31] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1422,(R (zp true [14,22,55] [] 0 0 (by decide)) u120 120),Z1422,Z1422⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,30] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3171,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z3171,Z3171⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1600,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1600,Z1600⟩,⟨Z2478,(zp false [27,30] [46] 0 1 (by decide)),Z2478,Z2478⟩,⟨Z3417,(zp false [20,27,63] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R u22 Z1096 22),(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2650,(zp false [3,18,54] [] 0 0 (by decide)),Z2650,Z2650⟩,⟨Z3710,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1335 90),(zp true [11,28,35] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2055,(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),Z2055,Z2055⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,27,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,47] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1467,(R (zp true [14,28,55] [] 0 0 (by decide)) u120 120),Z1467,Z1467⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3232,(zp false [18,20,23] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u22 Z895 22),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u16 Z1628 16),(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3498,(zp false [20,51,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1154,(R (R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),Z1154,Z1154⟩,⟨Z1862,(zp true [28,31,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3761,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 55 2 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1184,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),Z1184,Z1184⟩,⟨bk45.1.1.2.2.2.1,(zp true [28,47,61] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R (R Z2786 u86 86) u120 120),(zp false [3,39,54] [] 0 0 (by decide)),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1369,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1369,Z1369⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,39] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z607,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z607,Z607⟩,⟨(R u22 Z1521 22),(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk45.1.2.1.2.1,(zp false [20,39] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3279,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3279,Z3279⟩⟩,⟨⟨Z992,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),Z992,Z992⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.1,(zp false [3,6,17] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3613,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 59 5 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1201,(zp true [11,14,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1975,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z1975,Z1975⟩,⟨Z2841,(zp false [6,17,53] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z351 u72 72),(zp true [11,22] [32] 0 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1398,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1398,Z1398⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,27,30] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [55,62] [32] 0 1 (by decide)) u120 120) u127 127),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1584,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨bk45.2.1.2.2.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3325,(zp false [20,23,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z1008,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨Z1778,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1778,Z1778⟩,⟨bk113.2.1.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3656,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1254,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u84 84) u127 127),Z1254,Z1254⟩,⟨Z2026,(zp true [37,47,61] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2858,(zp false [6,51,53] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [22,55] [16] 1 0 (by decide)) u120 120),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1432,(zp true [14,26,31] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3180,(zp false [17,30,54] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z787 16),(R (R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u110 110),(zp false [27,54] [40] 1 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3434,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u22 Z1102 22),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1837,(zp true [26,37,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨Z3716,(zp false [27,33,53] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z182,(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),Z182,Z182⟩,⟨(R u90 Z1342 90),(R (zp true [11,28,55] [] 0 0 (by decide)) u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2063,(R (zp true [47,59,61] [] 0 0 (by decide)) u124 124),Z2063,Z2063⟩,⟨Z2946,(zp false [9,53,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1477,(zp true [14,31,37] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.1.2.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3237,(zp false [18,20,51] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z941,(R (R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z941,Z941⟩,⟨(R u16 Z1637 16),(R (R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u120 120) u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3506,(zp false [20,53,57] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z1161,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1161,Z1161⟩,⟨Z1875,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1875,Z1875⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3767,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 56 1 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1188,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72),Z1188,Z1188⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2796,(zp false [3,51,54] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1381,(zp true [11,47,61] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2175,(zp false [3,54] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z3061,(zp false [17,20,63] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨(R Z614 u80 80),(zp true [41,47] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk109.2.1.1.1.2,(zp false [20,54] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3283,(zp false [18,39,51] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨Z996,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),Z996,Z996⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,35,55] [] 0 0 (by decide)) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3619,(zp false [23,39,53] [] 0 0 (by decide)),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 61 1 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1206,(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),Z1206,Z1206⟩,⟨(R u70 Z1988 70),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2845,(zp false [6,20,23] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,55] [32] 0 1 (by decide)) u120 120),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1409,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1409,Z1409⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z724,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Z724,Z724⟩,⟨Z1588,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u127 127),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [23,63] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3335,(zp false [20,24,53] [] 0 0 (by decide)),Z3335,Z3335⟩⟩,⟨⟨Z1068,(R (R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1068,Z1068⟩,⟨Z1782,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1782,Z1782⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3675,(zp false [24,30,53] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1279 u26 26),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2046,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z2046,Z2046⟩,⟨Z2863,(zp false [9,17,20] [] 0 0 (by decide)),Z2863,Z2863⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [26,41] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1436 u26 26),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3186,(zp false [17,39,57] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1615,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u84 84) u120 120),Z1615,Z1615⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3463,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u22 Z1110 22),(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1847,(R (zp true [26,47,55] [] 0 0 (by decide)) u120 120),Z1847,Z1847⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(zp false [3,20,51] [] 0 0 (by decide)),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨Z3722,(zp false [27,51,57] [] 0 0 (by decide)),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1349 90),(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2080,(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u120 120) u124 124) u127 127),Z2080,Z2080⟩,⟨Z2958,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z559,(zp true [31,61] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1503,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1503,Z1503⟩,⟨bk107.2.1.2.1.1,(zp false [18,63] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3267,(zp false [18,23,51] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨Z962,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z962,Z962⟩,⟨(R u16 Z1642 16),(zp true [22,26,28] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2521 113),(zp false [30,54] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,(zp false [23,24,53] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨Z1172,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1172,Z1172⟩,⟨Z1881,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1881,Z1881⟩,⟨Z2748,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2748,Z2748⟩,⟨Z3795,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 54 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1177,(R (R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),Z1177,Z1177⟩,⟨Z1886,(zp true [28,38,47] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2768,(zp false [3,30,33] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R (R Z2101 u72 72) u120 120),(zp false [3,18] [46] 0 1 (by decide)),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R Z2972 u26 26),(zp false [17,18,54] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1510,(zp true [14,35,61] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.1.2.2.2.1,(zp false [20,27] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3272,(zp false [18,27,30] [] 0 0 (by decide)),Z3272,Z3272⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1660,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1660,Z1660⟩,⟨bk49.1.2.1.2.1,(zp false [51,54] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3582,(zp false [23,27,53] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z35,(m.conC 2 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),Z35⟩,⟨Z1194,(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1194,Z1194⟩,⟨Z1955,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1955,Z1955⟩,⟨Z2829,(zp false [6,17,18] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z344,(R (R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72) u124 124),Z344,Z344⟩,⟨Z1388,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1388,Z1388⟩,⟨Z2201,(zp false [6,20] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z3073,(zp false [17,23,51] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [47,55] [16] 1 0 (by decide)) u120 120),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1576,(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),Z1576,Z1576⟩,⟨bk109.1.2.1.1.2,(zp false [23,27] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R (R Z3313 u124 124) u127 127),(zp false [20,23,27] [] 0 0 (by decide)),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z1001,(R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1001,Z1001⟩,⟨Z1754,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),Z1754,Z1754⟩,⟨bk113.1.2.1.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3637,(zp false [23,53,54] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 61 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1219,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1219,Z1219⟩,⟨Z2012,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z2012,Z2012⟩,⟨Z2850,(zp false [6,23,51] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z474,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),Z474,Z474⟩,⟨Z1419,(zp true [14,22,31] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,27] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3153 u127 127),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1593,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1593,Z1593⟩,⟨Z2435,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2435,Z2435⟩,⟨Z3359,(zp false [20,27,51] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R Z1091 u86 86),(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1807,(zp true [26,28,31] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨Z2646,(zp false [3,18,39] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3686,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z139,(R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u72 72),Z139,Z139⟩,⟨(R u90 Z1287 90),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2051,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z2051,Z2051⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [28,31] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1451 90),(zp true [14,28,38] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R Z3209 u94 94) u110 110),(zp false [17,53,54] [] 0 0 (by decide)),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1624 u127 127),(R (R (zp true [19,41,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3493,(zp false [20,30,63] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z1149,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1149,Z1149⟩,⟨Z1856,(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),Z1856,Z1856⟩,⟨bk49.2.2.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3756,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 54 5 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1181,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1181,Z1181⟩,⟨Z1890,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Z1890,Z1890⟩,⟨(R (R Z2783 u86 86) u120 120),(zp false [3,33,54] [] 0 0 (by decide)),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1362,(zp true [11,38,61] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2993 u124 124),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z594,(zp true [37,41] [16] 1 0 (by decide)),Z594,Z594⟩,⟨(R Z1516 u94 94),(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.1.2.2.1.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3276,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3276,Z3276⟩⟩,⟨⟨Z988,(R (R (R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72) u84 84) u127 127),Z988,Z988⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [22,31,38] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk49.1.2.2.2.2.2,(zp false [53,63] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3599,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 8 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1198,(zp true [11,14,37] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨(R Z1968 u6 6),(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R (R Z2837 u120 120) u127 127),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72) u127 127),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1394,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1394,Z1394⟩,⟨Z2205,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2205,Z2205⟩,⟨Z3077,(zp false [17,23,63] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1581,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u127 127),Z1581,Z1581⟩,⟨bk45.2.2.1.1.1,(zp false [23,39] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3320,(zp false [20,23,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z1005,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1005,Z1005⟩,⟨Z1771,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1771,Z1771⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,17,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3652,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 62 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u84 84) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2020,(zp true [37,38,61] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2855,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u78 Z486 78),(zp true [22,41] [16] 1 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1423,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1423,Z1423⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3173,(zp false [17,30,39] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z776,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z776,Z776⟩,⟨Z1601,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1601,Z1601⟩,⟨(R Z2482 u110 110),(zp false [27,51] [40] 1 0 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3418,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u22 Z1097 22),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,31,55] [] 0 0 (by decide)) u120 120),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2651,(zp false [3,20,23] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3712,(zp false [27,30,51] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1336 90),(zp true [11,28,37] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2057,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z2057,Z2057⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [28,55] [32] 0 1 (by decide)) u120 120),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1468,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1468,Z1468⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3234,(zp false [18,20,24] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R Z907 u26 26),(R (R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1630,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u127 127),Z1630,Z1630⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3500,(zp false [20,51,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z1155,(R (R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1155,Z1155⟩,⟨Z1863,(R (zp true [28,31,55] [] 0 0 (by decide)) u120 120),Z1863,Z1863⟩,⟨bk113.2.2.1.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3762,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 55 3 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1185,(R (R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1185,Z1185⟩,⟨bk109.1.1.2.1.1,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2787,(zp false [3,39,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1371,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1371,Z1371⟩,⟨Z2155,(zp false [3,39] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z611,(zp true [37,61] [32] 0 1 (by decide)),Z611,Z611⟩,⟨Z1523,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1523,Z1523⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3280,(zp false [18,30,51] [] 0 0 (by decide)),Z3280,Z3280⟩⟩,⟨⟨Z993,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),Z993,Z993⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,6,18] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3614,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 0 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u22 Z1202 22),(R (zp true [11,14,55] [] 0 0 (by decide)) u120 120),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u70 Z1979 70),(R (R (zp true [31,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2842,(zp false [6,17,54] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,28] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1399,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1399,Z1399⟩,⟨bk43.2.1.1.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.1.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1585,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Z1585,Z1585⟩,⟨bk45.2.1.2.1.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3326,(zp false [20,23,63] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z1009,(R (R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),Z1009,Z1009⟩,⟨Z1779,(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),Z1779,Z1779⟩,⟨bk113.2.1.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3658,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3658,Z3658⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1275 u26 26),(zp true [11,22,35] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2032,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),Z2032,Z2032⟩,⟨Z2859,(zp false [6,51,57] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [22,55] [32] 0 1 (by decide)) u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1433,(zp true [14,26,38] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3181,(zp false [17,30,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1609,(R (R (zp true [19,35,62] [] 0 0 (by decide)) u84 84) u127 127),Z1609,Z1609⟩,⟨(R Z2486 u80 80),(zp false [27,54] [46] 0 1 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3437,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u22 Z1104 22),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1838,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1838,Z1838⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [3,20,30] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3718,(zp false [27,39,51] [] 0 0 (by decide)),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1343 90),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2066,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z2066,Z2066⟩,⟨Z2947,(zp false [17,18,20] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [31,55] [16] 1 0 (by decide)) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1489,(zp true [14,31,38] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.2.1.1.1,(zp false [18,53] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3264,(zp false [18,20,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z958,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z958,Z958⟩,⟨Z1638,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u124 124),Z1638,Z1638⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3519,(zp false [20,53,63] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨Z1163,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z1163,Z1163⟩,⟨Z1876,(zp true [28,35,38] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3773,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 57 0 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1189,(R (R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1189,Z1189⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [28,61,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2797,(zp false [3,51,63] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z340,(R (R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u72 72) u120 120),Z340,Z340⟩,⟨Z1382,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1382,Z1382⟩,⟨Z2176,(zp false [3,63] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z3063,(zp false [17,23,24] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1572,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1572,Z1572⟩,⟨bk109.1.2.1.2.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3284,(zp false [18,39,53] [] 0 0 (by decide)),Z3284,Z3284⟩⟩,⟨⟨Z997,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z997,Z997⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3620,(zp false [23,39,54] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(m.conC 7 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1210,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z1210,Z1210⟩,⟨(R Z1990 u110 110),(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2846,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2846,Z2846⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,61] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1410,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1410,Z1410⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [17,27,63] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1589,(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3337,(zp false [20,24,54] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨Z1082,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1082,Z1082⟩,⟨Z1784,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1784,Z1784⟩,⟨Z2628,(zp false [3,18,24] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3677,(zp false [24,39,63] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u90 Z1281 90),(zp true [11,26,31] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2047,(R (zp true [37,61,62] [] 0 0 (by decide)) u127 127),Z2047,Z2047⟩,⟨Z2864,(zp false [9,17,23] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨(R u78 Z503 78),(zp true [26,47] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1439 u26 26),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,54] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3189,(zp false [17,39,63] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1620 u127 127),(R (R (zp true [19,38,59] [] 0 0 (by decide)) u84 84) u124 124),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2505 49),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(zp false [20,30,39] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R u22 Z1113 22),(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1849,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1849,Z1849⟩,⟨Z2681,(zp false [3,20,53] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3724,(zp false [27,51,63] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1353 90),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2086,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u120 120) u127 127),Z2086,Z2086⟩,⟨Z2960,(zp false [17,18,30] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨Z565,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z565,Z565⟩,⟨Z1505,(zp true [14,35,41] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3268,(zp false [18,23,53] [] 0 0 (by decide)),Z3268,Z3268⟩⟩,⟨⟨Z979,(R (R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z979,Z979⟩,⟨(R u16 Z1645 16),(zp true [22,26,35] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2522,(zp false [30,63] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3553,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩,⟨⟨Z1173,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72),Z1173,Z1173⟩,⟨Z1882,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Z1882,Z1882⟩,⟨(R u22 Z2749 22),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3797,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 54 1 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z1178,(R (R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1178,Z1178⟩,⟨Z1887,(R (zp true [28,38,55] [] 0 0 (by decide)) u120 120),Z1887,Z1887⟩,⟨Z2777,(zp false [3,30,39] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [11,37,61] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2102,(zp false [3,20] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨(R u90 Z2979 90),(zp false [17,20,23] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u16 Z584 16),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1513 u94 94),(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.2.1.1.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3273,(zp false [18,27,51] [] 0 0 (by decide)),Z3273,Z3273⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72) u84 84) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1669,(zp true [22,28,31] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk49.1.2.2.2.1,(zp false [51,63] [46] 0 1 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3585,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 59 0 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1195,(R (R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72) u124 124) u127 127),Z1195,Z1195⟩,⟨(R Z1965 u6 6),(R (zp true [31,47,55] [] 0 0 (by decide)) u120 120),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2834 u120 120) u127 127),(zp false [6,17,20] [] 0 0 (by decide)),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z345,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72),Z345,Z345⟩,⟨Z1391,(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),Z1391,Z1391⟩,⟨(R Z2202 u110 110),(zp false [6,20] [46] 0 1 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3074,(zp false [17,23,53] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [47,55] [32] 0 1 (by decide)) u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1578,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1578,Z1578⟩,⟨bk109.2.1.2.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z1002,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z1002,Z1002⟩,⟨Z1755,(zp true [22,37,61] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3639,(zp false [23,53,57] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(zb 62 0 (by decide)),Z88,Z88⟩,⟨(R Z1226 u8 8),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2015,(R (zp true [35,55,61] [] 0 0 (by decide)) u120 120),Z2015,Z2015⟩,⟨Z2851,(zp false [6,23,53] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1420,(zp true [14,22,38] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3158,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1597,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u84 84) u120 120),Z1597,Z1597⟩,⟨(R u16 Z2455 16),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3388,(zp false [20,27,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R Z1093 u86 86),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,28,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2647,(zp false [3,18,51] [] 0 0 (by decide)),Z2647,Z2647⟩,⟨Z3707,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72),Z141,Z141⟩,⟨Z1293,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z1293,Z1293⟩,⟨Z2052,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),Z2052,Z2052⟩,⟨Z2916,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1464 u84 84) u124 124),(zp true [14,28,41] [] 0 0 (by decide)),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,23] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R (R Z3210 u94 94) u110 110),(zp false [17,53,57] [] 0 0 (by decide)),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1625,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u120 120),Z1625,Z1625⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3495,(zp false [20,39,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1151,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1151,Z1151⟩,⟨Z1858,(zp true [28,31,35] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3758,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 55 0 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1182,(R (R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),Z1182,Z1182⟩,⟨bk45.1.1.2.2.1,(R (zp true [28,47,55] [] 0 0 (by decide)) u120 120),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2784 u86 86) u120 120),(zp false [3,39,51] [] 0 0 (by decide)),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1365,(zp true [11,41,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,20,30] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z599,(zp true [37,41] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R Z1517 u94 94),(zp true [14,38,47] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.1.2.1.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3277,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3277,Z3277⟩⟩,⟨⟨Z990,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),Z990,Z990⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [22,31,47] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.1.2.2.2.2.1,(zp false [54,63] [40] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3606,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3606,Z3606⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 59 3 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1199,(zp true [11,14,38] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨(R Z1969 u6 6),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u120 120) u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2838 u120 120) u127 127),(zp false [6,17,39] [] 0 0 (by decide)),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R Z349 u72 72),(R (R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72) u127 127),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1395,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1395,Z1395⟩,⟨(R Z2206 u110 110),(zp false [6,53] [46] 0 1 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3078,(zp false [17,24,30] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [55,59] [32] 0 1 (by decide)) u120 120) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1582,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1582,Z1582⟩,⟨bk45.2.2.1.1.2.2,(zp false [23,39] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3322,(zp false [20,23,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z1006,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1006,Z1006⟩,⟨Z1772,(zp true [22,41,47] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3653,(zp false [24,27,51] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 62 3 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u84 84) u124 124),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2021,(R (zp true [37,47,55] [] 0 0 (by decide)) u120 120),Z2021,Z2021⟩,⟨Z2856,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [22,41] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1430,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1430,Z1430⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,39] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3176,(zp false [17,30,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1603,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1603,Z1603⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [27,51] [46] 0 1 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3432,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u22 Z1099 22),(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2652,(zp false [3,20,24] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3713,(zp false [27,30,53] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z165,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),Z165,Z165⟩,⟨(R u90 Z1337 90),(zp true [11,28,41] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2060,(R (zp true [47,55,61] [] 0 0 (by decide)) u120 120),Z2060,Z2060⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1471,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1471,Z1471⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,30] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3235,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3235,Z3235⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u16 Z1631 16),(R (R (R (zp true [19,55,59] [] 0 0 (by decide)) u84 84) u120 120) u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.1.1,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3501,(zp false [20,51,63] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨Z1159,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72),Z1159,Z1159⟩,⟨Z1870,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1870,Z1870⟩,⟨bk113.2.2.2.1.1,(zp false [3,24,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3763,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 9 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1186,(R (R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),Z1186,Z1186⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2789,(zp false [3,39,63] [] 0 0 (by decide)),Z2789,Z2789⟩⟩,⟨⟨Z300,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),Z300,Z300⟩,⟨Z1377,(R (zp true [11,47,55] [] 0 0 (by decide)) u120 120),Z1377,Z1377⟩,⟨Z2172,(zp false [3,39] [46] 0 0 (by decide)),Z2172,Z2172⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u22 Z1528 22),(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2312 45),(zp false [20,53] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3281,(zp false [18,30,53] [] 0 0 (by decide)),Z3281,Z3281⟩⟩,⟨⟨Z994,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z994,Z994⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [22,35,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3616,(zp false [23,30,53] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 1 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u22 Z1203 22),(zp true [11,14,61] [] 0 0 (by decide)),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u70 Z1982 70),(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2843,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2843,Z2843⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1407,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1407,Z1407⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [17,27,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [59,62] [32] 0 1 (by decide)) u124 124) u127 127),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1586,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u84 84) u120 120),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [23,54] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3327,(zp false [20,24,27] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z1042,(R (R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1042,Z1042⟩,⟨Z1780,(R (zp true [22,47,55] [] 0 0 (by decide)) u120 120),Z1780,Z1780⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3671,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1276 u26 26),(zp true [11,22,41] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2043,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z2043,Z2043⟩,⟨Z2861,(zp false [6,53,57] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨(R u90 Z499 90),(zp true [26,28] [32] 0 1 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1434 u26 26),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3182,(zp false [17,39,51] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(R (R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1610,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),Z1610,Z1610⟩,⟨bk49.1.1.1.1.2.2,(zp false [27,63] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3439,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u22 Z1106 22),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1840,(R (zp true [26,41,55] [] 0 0 (by decide)) u120 120),Z1840,Z1840⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [3,20,33] [] 0 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3719,(zp false [27,39,53] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1347 90),(zp true [11,31,47] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2076,(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),Z2076,Z2076⟩,⟨Z2949,(zp false [17,18,23] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1490,(zp true [14,31,41] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.1.2.2,(zp false [18,54] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3265,(zp false [18,23,27] [] 0 0 (by decide)),Z3265,Z3265⟩⟩,⟨⟨Z959,(R (R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z959,Z959⟩,⟨(R u16 Z1639 16),(R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u84 84) u124 124) u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.1.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3528,(zp false [20,57,63] [] 0 0 (by decide)),Z3528,Z3528⟩⟩,⟨⟨Z1164,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1164,Z1164⟩,⟨Z1879,(zp true [28,35,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3793,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 57 1 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1190,(R (R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u72 72) u120 120) u124 124),Z1190,Z1190⟩,⟨Z1943,(R (zp true [31,35,55] [] 0 0 (by decide)) u120 120),Z1943,Z1943⟩,⟨Z2807,(zp false [3,53,57] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z341,(R (R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u72 72) u120 120),Z341,Z341⟩,⟨Z1383,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1383,Z1383⟩,⟨Z2177,(zp false [6,17] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z3065,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3065,Z3065⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1573,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1573,Z1573⟩,⟨bk109.1.2.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3306,(zp false [18,51,53] [] 0 0 (by decide)),Z3306,Z3306⟩⟩,⟨⟨Z998,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72) u120 120),Z998,Z998⟩,⟨Z1731,(zp true [22,35,61] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3632,(zp false [23,51,53] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 61 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u22 Z1212 22),(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1996,(zp true [35,41,47] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2847,(zp false [6,20,51] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z455,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),Z455,Z455⟩,⟨Z1411,(R (R (zp true [14,19,62] [] 0 0 (by decide)) u84 84) u127 127),Z1411,Z1411⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,23] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z750,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z750,Z750⟩,⟨Z1590,(R (R (zp true [19,28,59] [] 0 0 (by decide)) u84 84) u124 124),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [24,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3339,(zp false [20,24,63] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z1083,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z1083,Z1083⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u120 120) u127 127),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2633,(zp false [3,18,27] [] 0 0 (by decide)),Z2633,Z2633⟩,⟨Z3680,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u90 Z1283 90),(zp true [11,26,35] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2048,(R (zp true [41,47,55] [] 0 0 (by decide)) u120 120),Z2048,Z2048⟩,⟨Z2865,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [26,61] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1440 90),(zp true [14,28,31] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2241 107),(zp false [17,63] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3195,(zp false [17,51,53] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1621 u127 127),(R (R (zp true [19,38,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.1.1.1.2.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3469,(zp false [20,30,51] [] 0 0 (by decide)),Z3469,Z3469⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨Z1850,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1850,Z1850⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,20,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3733,(zp false [27,53,54] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [7,35] [32] 0 0 (by decide)) u8 8) u72 72),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R (R Z2098 u72 72) u120 120),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u127 127),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R Z2968 u26 26),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u16 Z571 16),(zp true [35,37] [32] 0 1 (by decide)),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1506,(zp true [14,35,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,23] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3269,(zp false [18,24,51] [] 0 0 (by decide)),Z3269,Z3269⟩⟩,⟨⟨Z980,(R (R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z980,Z980⟩,⟨Z1647,(zp true [22,26,41] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.1.2.1.2.2.2,(zp false [39,51] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3572,(zp false [23,27,33] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z1174,(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1174,Z1174⟩,⟨Z1883,(zp true [28,37,47] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R u22 Z2750 22),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3799,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
