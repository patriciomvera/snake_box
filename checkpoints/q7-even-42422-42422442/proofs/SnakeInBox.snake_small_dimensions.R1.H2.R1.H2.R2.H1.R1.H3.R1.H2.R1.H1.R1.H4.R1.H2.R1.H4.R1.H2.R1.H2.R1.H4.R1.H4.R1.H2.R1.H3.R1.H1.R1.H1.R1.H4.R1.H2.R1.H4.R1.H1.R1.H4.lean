import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s22970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568200896536) (lf 57349) (lf 57349)) (node (lf 10773348927599370608674) (lf 6789140484234552836104) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 44535120437257) (lf 16846250155)) (node (node (lf 10268778631) (lf 112162668904506) (lf 10268778631) (lf 10268778631)) (node (lf 130303739076749) (lf 8560054939110678544396) (lf 130303739076749) (lf 130303739076749)) (lf 100949364644899552838074382) (lf 2023607)) (node (node (lf 26939175854089) (lf 950350790235832332) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 936838893184614436) (lf 134702591025317) (lf 134702591025317)) (lf 103367511432038938879508502) (lf 3211569)) (node (node (lf 10330428896601853558792) (lf 1071972721200316458) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389091381) (lf 9003074047650059616292) (lf 8389091381) (lf 8389091381)) (lf 1892581) (lf 3375481))) (node (node (node (lf 1335443) (lf 6863008534118911098904) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 7674647250169005228040) (lf 15503646887) (lf 15503646887)) (lf 8560262138234951729288) (lf 1067481769849749676)) (node (node (lf 10403029131) (lf 13690994764) (lf 10403029131) (lf 10403029131)) (node (lf 7449485327) (lf 8781587004781436207116) (lf 7449485327) (lf 7449485327)) (lf 53331750395977) (lf 14020088513050675347548)) (node (node (lf 114909770817677) (lf 950367283044712462) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015777091763) (lf 101165807632432) (lf 105015777091763) (lf 105015777091763)) (lf 794713) (lf 3375425)) (node (node (lf 7969714099905612644488) (lf 1071972722139840568) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228341791) (lf 855785088431358000) (lf 4228341791) (lf 4228341791)) (lf 7047258181) (lf 13087522846))) (node (node (node (lf 11074084997) (lf 112160789856286) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279761125512) (lf 720654015100207116) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 59928551661581) (lf 1908945)) (node (node (lf 112709673787531) (lf 7527091336166825705524) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945179827) (lf 7674584203072756809742) (lf 133602945179827) (lf 133602945179827)) (lf 1728595) (lf 3326217)) (node (node (lf 10182836929063844724740) (lf 14161281072) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543159) (lf 882809991307231294) (lf 4362543159) (lf 4362543159)) (lf 1810643) (lf 3391829)) (node (node (lf 10551960965571011592206) (lf 1099008065611399276) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 1099008059235991600) (lf 1613893) (lf 1613893)) (lf 15369543845) (lf 14228414548))) (node (node (node (lf 13355786375) (lf 12080119860) (lf 13355786375) (lf 13355786375)) (node (lf 3020251173) (lf 1044923083876270092) (lf 3020251173) (lf 3020251173)) (lf 130306155323533) (lf 7852564533)) (node (node (lf 5301854223) (lf 113256140750912) (lf 5301854223) (lf 5301854223)) (node (lf 3557187605) (lf 855771900063236116) (lf 3557187605) (lf 3557187605)) (lf 134705007206597) (lf 3359007)) (node (node (lf 1237015) (lf 950352991003951142) (lf 1237015) (lf 1237015)) (node (lf 8254873651) (lf 7674611236765148987428) (lf 8254873651) (lf 8254873651)) (lf 8389369941) (lf 3309923)) (node (node (lf 855771350710796430) (lf 7674512142180183867400) (lf 855771350710796430) (lf 855771350710796430)) (lf 8412670170696942895236) (lf 7047258185) (lf 100065222246416)))) (node (node (node (node (lf 1106053) (lf 10201071640) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 765686706665242632) (lf 12148121765) (lf 12148121765)) (lf 99135164195684672269221896) (lf 68726792478797)) (node (node (lf 9731907717) (lf 12483264570) (lf 9731907717) (lf 9731907717)) (node (lf 129753983303820) (lf 855760899175481356) (lf 129753983303820) (lf 129753983303820)) (lf 1071971074416656582) (lf 1693418338862825560)) (node (node (lf 44531361882121) (lf 950360685840629772) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296319140) (lf 91270202916902) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1777815) (lf 3227955)) (node (node (lf 10330573028832560988168) (lf 116011630624816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389140525) (lf 828755793683021866) (lf 8389140525) (lf 8389140525)) (lf 1876131) (lf 3506553))) (node (node (node (lf 872488965) (lf 837753101896597528) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 8560117987306438590472) (lf 11208532105) (lf 11208532105)) (lf 5302231115) (lf 1958119)) (node (node (lf 11476787339) (lf 14227865684) (lf 11476787339) (lf 11476787339)) (node (lf 7449600015) (lf 87970460073998) (lf 7449600015) (lf 7449600015)) (lf 12396644407632502259728) (lf 2023663)) (node (node (lf 936828446616682632) (lf 950349691261059092) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015777091735) (lf 127554087092272) (lf 105015777091735) (lf 105015777091735)) (lf 729113) (lf 3547567)) (node (node (lf 7969822190145161560200) (lf 950373883335802942) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325087) (lf 936853181466918960) (lf 12819325087) (lf 12819325087)) (lf 7852564549) (lf 13087703092))) (node (node (node (lf 13221601413) (lf 98967589650476) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 7674485122781442850828) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 100344827939109294114947084) (lf 16577896691)) (node (node (lf 112711552868493) (lf 954862083492184116) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816619585683) (lf 936826793187737614) (lf 102816619585683) (lf 102816619585683)) (lf 1745107) (lf 3260685)) (node (node (lf 117108257235091) (lf 114359947485264) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 1098982773421408318) (lf 4362543129) (lf 4362543129)) (lf 1728715) (lf 3424599)) (node (node (lf 86441664369572064459407374) (lf 6272523563778688778248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 8707718987882426777656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047274535) (lf 1335420))) (node (node (node (lf 11208417415) (lf 12080382004) (lf 11208417415) (lf 11208417415)) (node (lf 26941055082509) (lf 738667307924226060) (lf 26941055082509) (lf 26941055082509)) (lf 130306960629901) (lf 134706483601589)) (node (node (lf 113810124972175) (lf 113258019946574) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639445) (lf 6789140490831622602772) (lf 3825639445) (lf 3825639445)) (lf 9003002018649834406084) (lf 3490079)) (node (node (lf 3691241495) (lf 950363986120392742) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610987) (lf 882795691481890852) (lf 138001528610987) (lf 138001528610987)) (lf 794719) (lf 3309929)) (node (node (lf 10805821584) (lf 87970057420808) (lf 10805821584) (lf 10805821584)) (lf 13893181639) (lf 15638257865) (lf 112159850332176)))) (node (node (node (node (lf 1597573) (lf 116558433779736) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 8560054936911655288840) (lf 15369412773) (lf 15369412773)) (lf 128107132035269) (lf 13429788191944845393964)) (node (node (lf 110511187435657) (lf 14227767360) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228259883) (lf 1062926485121531916) (lf 4228259883) (lf 4228259883)) (lf 1071970524325265550) (lf 1693417238545760312)) (node (node (lf 10035389090457605750792) (lf 950340894765252622) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1499191) (lf 1071947981517602854) (lf 1499191) (lf 1499191)) (lf 2023623) (lf 3424567)) (node (node (lf 88520954912905) (lf 134154579509296) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 1044928579018031146) (lf 1564735) (lf 1564735)) (lf 1925315) (lf 3391869))) (node (node (node (lf 1409392645) (lf 954846690329395224) (lf 1409392645) (lf 1409392645)) (node (lf 15637733513) (lf 7231979435594699227144) (lf 15637733513) (lf 15637733513)) (lf 15772278987) (lf 1958125)) (node (node (lf 7453250302387237781643) (lf 819741997895434270) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369129474381414416) (lf 1044923084010487822) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 14027448521) (lf 3162371)) (node (node (lf 1204243) (lf 950360686377500692) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 828760198708920370) (lf 135802505322663) (lf 135802505322663)) (lf 119311240331416) (lf 3293509)) (node (node (lf 3959676955) (lf 950373883738456132) (lf 3959676955) (lf 3959676955)) (node (lf 4362592305) (lf 1044942872669356080) (lf 4362592305) (lf 4362592305)) (lf 16443580645) (lf 13087752250))) (node (node (node (lf 7231862348606289805445) (lf 109962706092076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 837764100167843978) (lf 666609713886167052) (lf 837764100167843978) (lf 837764100167843978)) (lf 130305886871749) (lf 16577880243)) (node (node (lf 7527046280383705464964) (lf 900819989354315830) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929061901273753084066) (lf 8781532962685419290638) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1744981) (lf 3178773)) (node (node (lf 117110136316053) (lf 950352990869733412) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639129) (lf 1071964474192019524) (lf 12416639129) (lf 12416639129)) (lf 1663131) (lf 3375457)) (node (node (lf 88521357582479) (lf 8707493781512778776584) (lf 88521357582479) (lf 88521357582479)) (node (lf 112713432342661) (lf 8560172060188781084734) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831) (lf 107214463828020))) (node (node (node (lf 40133852209157) (lf 109963377180726) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926672416781) (lf 8707601870102859120652) (lf 59926672416781) (lf 59926672416781)) (lf 8707854109071898132620) (lf 1103514964915290292)) (node (node (lf 927820697673220230) (lf 950352988990685192) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7852171285) (lf 9002812830075578630164) (lf 7852171285) (lf 7852171285)) (lf 9003002017000365523092) (lf 3260709)) (node (node (lf 12282175639) (lf 116009885630506) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078634) (lf 1098968476816900132) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 12986944728738600517712) (lf 3244397)) (node (node (lf 352291) (lf 882793497022201864) (lf 352291) (lf 352291)) (lf 13893165191) (lf 1925227) (lf 9664692240)))) (node (node (node (node (lf 1597575) (lf 6715389545532692463640) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 936823494652854280) (lf 1368103) (lf 1368103)) (lf 128107668971721) (lf 15906676941)) (node (node (lf 1138699) (lf 13422559304) (lf 1138699) (lf 1138699)) (node (lf 3288653839) (lf 9002839847275296391180) (lf 3288653839) (lf 3288653839)) (lf 44535523155985) (lf 2056379)) (node (node (lf 88520417992841) (lf 116008006582286) (lf 88520417992841) (lf 88520417992841)) (node (lf 93696104730989123407855654) (lf 882798996190953514) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510288981) (lf 3244349)) (node (node (lf 101715631349897) (lf 950363987328352312) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362592311) (lf 7674728333653995716650) (lf 4362592311) (lf 4362592311)) (lf 1597603) (lf 9664225296))) (node (node (node (lf 4630683653) (lf 100066161770526) (lf 4630683653) (lf 4630683653)) (node (lf 15637880969) (lf 8560226073697495678984) (lf 15637880969) (lf 15637880969)) (lf 59928551710789) (lf 1958097)) (node (node (lf 81000834017446539126980612) (lf 6863008545114027376684) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 6125057700878335901710) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 114912724066449) (lf 3318163)) (node (node (lf 12013756563) (lf 1071972719723921428) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 855785095008075832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 680011) (lf 3359055)) (node (node (lf 12550627475) (lf 1062965524495695952) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 1071971067906097200) (lf 581699) (lf 581699)) (lf 15906676933) (lf 1597504))) (node (node (node (lf 4764852231) (lf 11543511084) (lf 4764852231) (lf 4764852231)) (node (lf 1053944578863022218) (lf 87970325856268) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 130306155323589) (lf 8389566579)) (node (node (lf 1171471) (lf 927843786141843514) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 8781713106670514438158) (lf 1482805) (lf 1482805)) (lf 102762974726248130400632852) (lf 3408153)) (node (node (lf 954862087250813074) (lf 936838888017231908) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228341811) (lf 1098992669026058320) (lf 4228341811) (lf 4228341811)) (lf 6510321749) (lf 3490145)) (node (node (lf 720663361889681550) (lf 7231763262812585050120) (lf 720663361889681550) (lf 720663361889681550)) (lf 117111747289221) (lf 15503777959) (lf 927853686511222860))) (node (node (node (lf 9740205143287027277828) (lf 12214599734) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7315234829) (lf 6789167508031340363788) (lf 7315234829) (lf 7315234829)) (lf 100949364644900102929465414) (lf 974903)) (node (node (lf 1187857) (lf 1071972718918615048) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 90170691289124) (lf 99517816152213) (lf 99517816152213)) (lf 679959) (lf 3211559)) (node (node (lf 12282224791) (lf 950367284923760682) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 8707718976887310499876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 876645) (lf 3482023)) (node (node (lf 1400995) (lf 1071944681372106760) (lf 1400995) (lf 1400995)) (lf 40136939708425) (lf 15906726059) (lf 837748703850086416))))) (node (node (node (node (node (lf 90117) (lf 98966247473176) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 8707601867903835865096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 57729259970569) (lf 15772246187)) (node (node (lf 110511187370119) (lf 113262180548666) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119165653132) (lf 8707628891700623392780) (lf 95119165653132) (lf 95119165653132)) (lf 131405666967695) (lf 16577781943)) (node (node (lf 44531361898505) (lf 950352989259120652) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 1044925284241702948) (lf 134702591025301) (lf 134702591025301)) (lf 1777875) (lf 3309873)) (node (node (lf 10330573011789929414664) (lf 1098994318964588586) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8389091373) (lf 936839987327270950) (lf 8389091373) (lf 8389091373)) (lf 1925349) (lf 3408249))) (node (node (node (lf 1597587) (lf 819738699360550936) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 7010591485112017682440) (lf 127005875298439) (lf 127005875298439)) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 11476770955) (lf 13691224140) (lf 11476770955) (lf 11476770955)) (node (lf 7449436199) (lf 8707908114877520871436) (lf 7449436199) (lf 7449436199)) (lf 53331750395921) (lf 2056439)) (node (node (lf 114909770817673) (lf 1062965520066510862) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107957927) (lf 104464342564912) (lf 101717107957927) (lf 101717107957927)) (lf 6510288921) (lf 3440961)) (node (node (lf 7969822190145161576596) (lf 1098994319904112696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228309023) (lf 936849882931986480) (lf 4228309023) (lf 4228309023)) (lf 7047258149) (lf 11544059948))) (node (node (node (lf 13221568645) (lf 113260301500446) (lf 13221568645) (lf 13221568645)) (node (lf 127555698213000) (lf 6051171644292049518604) (lf 127555698213000) (lf 127555698213000)) (lf 100344827939109294114947140) (lf 130857723298000)) (node (node (lf 112711552835723) (lf 900818886352961588) (lf 112711552835723) (lf 112711552835723)) (node (lf 102816485367955) (lf 8560027918612425900046) (lf 102816485367955) (lf 102816485367955)) (lf 696403) (lf 3178765)) (node (node (lf 10182981059645083369476) (lf 116011228725310) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825655833) (lf 936853186835775550) (lf 3825655833) (lf 3825655833)) (lf 1810635) (lf 3473749)) (node (node (lf 10551960982613777399830) (lf 1099009165123027054) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 9002839868166017318962) (lf 46734412161093) (lf 46734412161093)) (lf 7449944167) (lf 14228676692))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (node (lf 3020251149) (lf 1062937482385784844) (lf 3020251149) (lf 3020251149)) (lf 130306960629957) (lf 7852433461)) (node (node (lf 87420906365067) (lf 954873080487510088) (lf 87420906365067) (lf 87420906365067)) (node (lf 7852171315) (lf 936836693356052500) (lf 7852171315) (lf 7852171315)) (lf 121510330671253) (lf 3408159)) (node (node (lf 2080579607) (lf 116009617195046) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276715) (lf 8560054952304818077732) (lf 105015911276715) (lf 105015911276715)) (lf 8389369933) (lf 3178857)) (node (node (lf 88521357598865) (lf 738678308946083848) (lf 88521357598865) (lf 88521357598865)) (lf 8412670172895966150788) (lf 1621353597059760200) (lf 102264245534736)))) (node (node (node (node (lf 1138821) (lf 109961363914776) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 6789167505832317108232) (lf 11611185285) (lf 11611185285)) (lf 99135754527527676485877768) (lf 68726792233005)) (node (node (lf 110510650499205) (lf 13422362688) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062944631225090188) (lf 882782497342357516) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 936862535504150670) (lf 1693418338862825528)) (node (node (lf 44533509398541) (lf 950367282910494732) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098979476296319124) (lf 855775199403425830) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1728711) (lf 3309875)) (node (node (lf 10330573028832560971784) (lf 116012436029488) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8389042221) (lf 855777391849898026) (lf 8389042221) (lf 8389042221)) (lf 1925351) (lf 3539321))) (node (node (node (lf 1409359877) (lf 900803493190172696) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 8707691939896383438856) (lf 15637733541) (lf 15637733541)) (lf 13893214411) (lf 16040911055)) (node (node (lf 13624270987) (lf 14228095060) (lf 13624270987) (lf 13624270987)) (node (lf 4362477613) (lf 855771899660582926) (lf 4362477613) (lf 4362477613)) (lf 12396644407632368042000) (lf 2023615)) (node (node (lf 936836693155233932) (lf 950350790772703252) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135802505339063) (lf 129753110380592) (lf 135802505339063) (lf 135802505339063)) (lf 14564368585) (lf 3178821)) (node (node (lf 1269787) (lf 1044951124778221630) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 1044939574134423600) (lf 12819292319) (lf 12819292319)) (lf 7852564517) (lf 12215148598))) (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431499) (lf 8559928838321111941132) (lf 102815948431499) (lf 102815948431499)) (lf 100344827939109294114897932) (lf 16846332147)) (node (node (lf 112711552835717) (lf 98964368785460) (lf 112711552835717) (lf 112711552835717)) (node (lf 133603213631667) (lf 1062927584633159694) (lf 133603213631667) (lf 133603213631667)) (lf 1728707) (lf 3293453)) (node (node (lf 117110136283283) (lf 129756533358700) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511056563710617616408) (lf 936856485370658884) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 2056403) (lf 3359067)) (node (node (lf 88521357615255) (lf 630578717843881992) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681115943859833552900) (lf 9002947957855609290808) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040927463) (lf 1597564))) (node (node (node (lf 13356032135) (lf 12080611380) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 7231862344203410636812) (lf 59926672416805) (lf 59926672416805)) (lf 8707854109071898132676) (lf 134706416615636)) (node (node (lf 113810124955787) (lf 116556554829908) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852204085) (lf 9002749779680795328532) (lf 7852204085) (lf 7852204085)) (lf 8117540287063797563540) (lf 3178789)) (node (node (lf 10268893331) (lf 1062965521677123622) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 936838887815643172) (lf 102816351084699) (lf 102816351084699)) (lf 778319) (lf 3342697)) (node (node (lf 10805772432) (lf 801728703729385480) (lf 10805772432) (lf 10805772432)) (lf 15503794375) (lf 1908965) (lf 113259361976336)))) (node (node (node (node (lf 1138823) (lf 10201333784) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 828737101985349640) (lf 99517413499013) (lf 99517413499013)) (lf 114912455598217) (lf 13429788191944442740780)) (node (node (lf 13490069641) (lf 786496) (lf 13490069641) (lf 13490069641)) (node (lf 3288686607) (lf 1071933684510490636) (lf 3288686607) (lf 3288686607)) (lf 1712209) (lf 8389615675)) (node (node (lf 79724190736521) (lf 950349690858405902) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 93469226172458) (lf 31339772796967) (lf 31339772796967)) (lf 1630359) (lf 3506487)) (node (node (lf 101715631349909) (lf 950373882530496562) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356244535) (lf 1062942977795948586) (lf 35738356244535) (lf 35738356244535)) (lf 1925283) (lf 3416479))) (node (node (node (lf 2483134469) (lf 83571205996568) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 7674701293364533772296) (lf 12416491657) (lf 12416491657)) (lf 13893197963) (lf 16040960209)) (node (node (lf 1155085) (lf 837756396404949022) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1062937482520002574) (lf 1466419) (lf 1466419)) (lf 114912858284177) (lf 3187075)) (node (node (lf 3422724115) (lf 950363984912433172) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 855781796473192498) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761939) (lf 3342661)) (node (node (lf 10671579283) (lf 1062965523690389572) (lf 10671579283) (lf 10671579283)) (node (lf 4362543153) (lf 1062957271447273520) (lf 4362543153) (lf 4362543153)) (lf 15638241477) (lf 524323))) (node (node (node (lf 1105927) (lf 112161729380396) (lf 1105927) (lf 1105927)) (node (lf 1053944578930204834) (lf 738678309214519308) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 112713566560397) (lf 16846315699)) (node (node (lf 918828891648401546) (lf 918834387863830582) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 8560226076996030562318) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 64327135043605) (lf 3277077)) (node (node (lf 117110136283269) (lf 116009482977316) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622745) (lf 1044949473497514064) (lf 12416622745) (lf 12416622745)) (lf 2056347) (lf 3408225)) (node (node (lf 105014166282383) (lf 720654014831771656) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377215173) (lf 8560226103384309628990) (lf 125908377215173) (lf 125908377215173)) (lf 16040911047) (lf 918841538447507508))) (node (node (node (lf 40133852274697) (lf 112162400469046) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020201997) (lf 747674507178983436) (lf 3020201997) (lf 3020201997)) (lf 8707854107422429315212) (lf 1103514964915290292)) (node (node (lf 927828394321764490) (lf 116007603929096) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101716973740197) (lf 7010591491709087449108) (lf 101716973740197) (lf 101716973740197)) (lf 729159) (lf 3309861)) (node (node (lf 10671546515) (lf 950357389318963242) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 6789203550022498926628) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1585320401457348696) (lf 3309933)) (node (node (lf 417827) (lf 936836692550746120) (lf 417827) (lf 417827)) (lf 8486430125394151096454) (lf 7449976939) (lf 774698305040252944)))) (node (node (node (node (lf 1204363) (lf 7822194189957278826520) (lf 1204363) (lf 1204363)) (node (lf 6912663591) (lf 1044909887320358920) (lf 6912663591) (lf 6912663591)) (lf 8560262142083443769540) (lf 15906676909)) (node (node (lf 1006739467) (lf 13422788680) (lf 1006739467) (lf 1006739467)) (node (lf 7449485351) (lf 8707745985290935238668) (lf 7449485351) (lf 7449485351)) (lf 53331750412361) (lf 16846315707)) (node (node (lf 114909770817679) (lf 950360685974847502) (lf 114909770817679) (lf 114909770817679)) (node (lf 93696104730989123407855638) (lf 936842191719497770) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 729173) (lf 3277117)) (node (node (lf 119307817394313) (lf 950367285863284792) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356211743) (lf 8560172049193664806954) (lf 35738356211743) (lf 35738356211743)) (lf 8929278100447367282850) (lf 13087408144))) (node (node (node (lf 4630814725) (lf 102265185058846) (lf 4630814725) (lf 4630814725)) (node (lf 101166211170440) (lf 8707800026287440527368) (lf 101166211170440) (lf 101166211170440)) (lf 59928820162629) (lf 1941737)) (node (node (lf 9887797121270329483274) (lf 837764092986343468) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 92487031319405306755432466) (lf 738668407435853838) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 14027432081) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 1098994317488193556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 882806692772347960) (lf 1515577) (lf 1515577)) (lf 679963) (lf 3440975)) (node (node (lf 12550627467) (lf 1098994321514725456) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 1098992666072973360) (lf 1614019) (lf 1614019)) (lf 15906676901) (lf 13423370312))) (node (node (node (lf 9597689991) (lf 11543740460) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 801728703997820940) (lf 1417261) (lf 1417261)) (lf 114912724033677) (lf 8389566565)) (node (node (lf 2080514063) (lf 102262903668794) (lf 2080514063) (lf 2080514063)) (node (lf 3825639475) (lf 738678309751390228) (lf 3825639475) (lf 3825639475)) (lf 134704738771141) (lf 3424537)) (node (node (lf 7822230218758660702340) (lf 950373881590972452) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341803) (lf 1062977066146562152) (lf 4228341803) (lf 4228341803)) (lf 6510321741) (lf 3514795)) (node (node (lf 855771900802187414) (lf 7674485120582419595272) (lf 855771900802187414) (lf 855771900802187414)) (lf 8412670172896167502018) (lf 9076870068535266164902) (lf 86871082516496))) (node (node (node (lf 84122371432583) (lf 12214829110) (lf 84122371432583) (lf 84122371432583)) (node (lf 95119232770189) (lf 7010528436916257636364) (lf 95119232770189) (lf 95119232770189)) (lf 100948774286038799349235726) (lf 2023667)) (node (node (lf 9346855575561) (lf 950337596096102412) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 801730904363253796) (lf 134702322573477) (lf 134702322573477)) (lf 974919) (lf 3309863)) (node (node (lf 12282159239) (lf 950373881993625642) (lf 12282159239) (lf 12282159239)) (node (lf 4362559541) (lf 8707745998485074772004) (lf 4362559541) (lf 4362559541)) (lf 942181) (lf 3195253)) (node (node (lf 1466531) (lf 1098966279136378888) (lf 1466531) (lf 1466531)) (lf 57729796874311) (lf 16846282987) (lf 79173159223312))))) (node (node (node (node (node (lf 155655) (lf 100065759117336) (lf 155655) (lf 155655)) (node (lf 10773348927598900822020) (lf 6789149491433807593480) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 57729796874249) (lf 9224444023324234301610)) (node (node (lf 13490004103) (lf 116560715481146) (lf 13490004103) (lf 13490004103)) (node (lf 129753983303844) (lf 9002776796880513089548) (lf 129753983303844) (lf 129753983303844)) (lf 131405532717199) (lf 7986815033)) (node (node (lf 44533509398543) (lf 116007872364556) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322458773) (lf 1062939682751217700) (lf 134702322458773) (lf 134702322458773)) (lf 1777863) (lf 3162419)) (node (node (lf 10330573028832560988180) (lf 116010422517808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362510381) (lf 1062940778772693030) (lf 4362510381) (lf 4362510381)) (lf 1990885) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 819738703387082776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 7231952413996934955016) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8560262142083443753096) (lf 1958123)) (node (node (lf 13624254603) (lf 13825212494) (lf 13624254603) (lf 13624254603)) (node (lf 7449600039) (lf 747685508603494414) (lf 7449600039) (lf 7449600039)) (lf 53331750363153) (lf 2056431)) (node (node (lf 720655664502898824) (lf 1071972719321268238) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 107762877497392) (lf 135802102669491) (lf 135802102669491)) (lf 729161) (lf 3506497)) (node (node (lf 7969822186296669536392) (lf 950367286265937982) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911309471) (lf 1098979471933243440) (lf 105015911309471) (lf 105015911309471)) (lf 7315693637) (lf 13087637548))) (node (node (node (lf 10000375941) (lf 10603986974) (lf 10000375941) (lf 10000375941)) (node (lf 127555698196616) (lf 6124958620587021942796) (lf 127555698196616) (lf 127555698196616)) (lf 100344237589254090412032012) (lf 1990771)) (node (node (lf 95117487743109) (lf 7600977391653600460852) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213615283) (lf 8707610878401625505806) (lf 133603213615283) (lf 133603213615283)) (lf 942163) (lf 3195149)) (node (node (lf 10182981059645284720644) (lf 116011631378500) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4362543157) (lf 1044939577892864062) (lf 4362543157) (lf 4362543157)) (lf 2056413) (lf 3359063)) (node (node (lf 10551960982613777399822) (lf 5239505895649074839560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943860034904130) (lf 7231979461982978293816) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7986815079) (lf 1335392))) (node (node (node (lf 11208351879) (lf 112162266251316) (lf 11208351879) (lf 11208351879)) (node (lf 7315234859) (lf 1071944681640542220) (lf 7315234859) (lf 7315234859)) (lf 121509793800333) (lf 68727329169461)) (node (node (lf 87420906365063) (lf 109959485063240) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412501) (lf 1098966279941685268) (lf 64324987412501) (lf 64324987412501)) (lf 134705007206549) (lf 3440927)) (node (node (lf 1677910023) (lf 950357389050527782) (lf 1677910023) (lf 1677910023)) (node (lf 105015911276699) (lf 8707628904894762926116) (lf 105015911276699) (lf 105015911276699)) (lf 14832804045) (lf 3211625)) (node (node (lf 88521290481808) (lf 747685508200841224) (lf 88521290481808) (lf 88521290481808)) (lf 1630279) (lf 15638257865) (lf 9664200720)))) (node (node (node (node (lf 1204357) (lf 112160387203096) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 7231889363602151653384) (lf 15369347237) (lf 15369347237)) (lf 110514274869385) (lf 13429788191944845590572)) (node (node (lf 10268778629) (lf 13690830912) (lf 10268778629) (lf 10268778629)) (node (lf 129753983254668) (lf 936825693676109836) (lf 129753983254668) (lf 129753983254668)) (lf 1071971074416656526) (lf 1693418338862694456)) (node (node (lf 44533509398537) (lf 1062965519932293132) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098977826827436180) (lf 882796797167697958) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 2023635) (lf 3326259)) (node (node (lf 88520954929289) (lf 129756532932656) (lf 88520954929289) (lf 88520954929289)) (node (lf 1423172670513905708) (lf 882798990016774186) (lf 1423172670513905708) (lf 1423172670513905708)) (lf 1990887) (lf 3187075))) (node (node (node (lf 2483101701) (lf 954846689523925016) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 8781478916191355863048) (lf 12416508041) (lf 12416508041)) (lf 15772262603) (lf 1958095)) (node (node (lf 11476885643) (lf 1015904) (lf 11476885643) (lf 11476885643)) (node (lf 3288702993) (lf 882793497424855054) (lf 3288702993) (lf 3288702993)) (lf 14027448525) (lf 1958079)) (node (node (lf 936836693155233928) (lf 950352989795991572) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105015642841255) (lf 130852622024752) (lf 105015642841255) (lf 105015642841255)) (lf 14564368537) (lf 3227973)) (node (node (lf 2080595987) (lf 1062965523287736382) (lf 2080595987) (lf 2080595987)) (node (lf 105015844192414) (lf 1062953972912341040) (lf 105015844192414) (lf 105015844192414)) (lf 6778560549) (lf 13087719478))) (node (node (node (lf 13221666949) (lf 102266124582956) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 8781289767206029213708) (lf 129205167038635) (lf 129205167038635)) (lf 114912724082885) (lf 16443662515)) (node (node (lf 774698310208405636) (lf 837769590544482358) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213598867) (lf 7674728318260832927758) (lf 133603213598867) (lf 133603213598867)) (lf 1990867) (lf 3375377)) (node (node (lf 99516071190661) (lf 130856044986478) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639157) (lf 1044942876427747396) (lf 12416639157) (lf 12416639157)) (lf 1728667) (lf 3391835)) (node (node (lf 88521357615247) (lf 6789032397843495747592) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747322053) (lf 9003074058645175894072) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 107213926957100))) (node (node (node (lf 7305658333200028598407) (lf 102266795671606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288702989) (lf 7674584201973245181964) (lf 3288702989) (lf 3288702989)) (lf 8117504253868195217548) (lf 134706416615604)) (node (node (lf 113810124955783) (lf 116009886015530) (lf 113810124955783) (lf 113810124955783)) (node (lf 3557072917) (lf 765693303735009300) (lf 3557072917) (lf 3557072917)) (lf 9003002018649834406036) (lf 3195173)) (node (node (lf 10671562903) (lf 1071972720931880998) (lf 10671562903) (lf 10671562903)) (node (lf 138001260109995) (lf 1044925280483147812) (lf 138001260109995) (lf 138001260109995)) (lf 778271) (lf 3178861)) (node (node (lf 303139) (lf 828750301493657608) (lf 303139) (lf 303139)) (lf 13490512007) (lf 15638241481) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 10201563160) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 855758700152225800) (lf 125906229502117) (lf 125906229502117)) (lf 119310502109321) (lf 15906726093)) (node (node (lf 13490135177) (lf 1015872) (lf 13490135177) (lf 13490135177)) (node (lf 7449485355) (lf 1098955282677366796) (lf 7449485355) (lf 7449485355)) (lf 44535523156041) (lf 2056435)) (node (node (lf 88520417992845) (lf 950350790370050062) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638307680295) (lf 801734202898137130) (lf 34638307680295) (lf 34638307680295)) (lf 2023575) (lf 3277113)) (node (node (lf 119307817394325) (lf 1062965522482430002) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362592315) (lf 1098971775351783466) (lf 4362592315) (lf 4362592315)) (lf 1990851) (lf 3383707))) (node (node (node (lf 4630618117) (lf 94568603549726) (lf 4630618117) (lf 4630618117)) (node (lf 15637880997) (lf 8560145008904202862600) (lf 15637880997) (lf 15637880997)) (lf 8634004080183119200394) (lf 1958121)) (node (node (lf 42334217707533) (lf 810742495222071340) (lf 42334217707533) (lf 42334217707533)) (node (lf 92484965266054652776169490) (lf 1071944681774759950) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027448465) (lf 3219847)) (node (node (lf 10403094675) (lf 950373880517230612) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 936846589766008882) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761931) (lf 3424585)) (node (node (lf 10671579275) (lf 1098994320709419076) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 1044949469739221040) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638241445) (lf 1335360))) (node (node (node (lf 1006706695) (lf 113261241024556) (lf 1006706695) (lf 1006706695)) (node (lf 1053936882281627786) (lf 747685508469276684) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 130305886871693) (lf 9224480056519836713138)) (node (node (lf 918828891447050372) (lf 954863184882860086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929061900174174208146) (lf 8707908115977032499214) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 102762974726248130400632900) (lf 3293461)) (node (node (lf 810731505810817156) (lf 950360687451242532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717040857240) (lf 1062963872007028816) (lf 101717040857240) (lf 101717040857240)) (lf 1126020867216195738) (lf 3440993)) (node (node (lf 105014032031895) (lf 639585917098639368) (lf 105014032031895) (lf 105014032031895)) (node (lf 117111478853765) (lf 8781695128555888640080) (lf 117111478853765) (lf 117111478853765)) (lf 16040911015) (lf 918844288233209928))) (node (node (node (lf 9740205138888510980100) (lf 113261912113206) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234853) (lf 8781397853597086302220) (lf 7315234853) (lf 7315234853)) (lf 8707854109071898083468) (lf 134705476960436)) (node (node (lf 927828394321764486) (lf 950360685572194312) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101716973740181) (lf 9002839851673342902292) (lf 101716973740181) (lf 101716973740181)) (lf 974937) (lf 3326245)) (node (node (lf 12282159251) (lf 950360687853895722) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 9002812838871671652388) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1585320401457348688) (lf 3342701)) (node (node (lf 1351843) (lf 1044923083607834632) (lf 1351843) (lf 1351843)) (lf 1646665) (lf 16040960235) (lf 810727102059282448)))) (node (node (node (node (lf 1335435) (lf 6715425574329711493144) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 1062924286098276360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 7969930299079227113608) (lf 15906480301)) (node (node (lf 2885787659) (lf 113263388508236) (lf 2885787659) (lf 2885787659)) (node (lf 4228259855) (lf 8781532961585907662860) (lf 4228259855) (lf 4228259855)) (lf 44535523123217) (lf 16846250171)) (node (node (lf 88520417976457) (lf 950363984509779982) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104703966975552176150) (lf 1044928582776586282) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5973385241) (lf 3309885)) (node (node (lf 119309428072601) (lf 950373882933149752) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362592287) (lf 8560226092389193351210) (lf 4362592287) (lf 4362592287)) (lf 7315726437) (lf 10939990040))) (node (node (node (lf 9463472261) (lf 10603724830) (lf 9463472261) (lf 9463472261)) (node (lf 127555698213028) (lf 8781587002582412951560) (lf 127555698213028) (lf 127555698213028)) (lf 44535388872717) (lf 15906709713)) (node (node (lf 9887797121270329483268) (lf 7822257251347178405932) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 102816619602099) (lf 7010501416418004992014) (lf 102816619602099) (lf 102816619602099)) (lf 14027399313) (lf 3547567)) (node (node (lf 1220629) (lf 116009483894820) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 936849888300892216) (lf 3825655861) (lf 3825655861)) (lf 614427) (lf 3457359)) (node (node (lf 837756402512576650) (lf 1062977069569114216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630403) (lf 1062977062656868400) (lf 1630403) (lf 1630403)) (lf 16443547845) (lf 13691805772))) (node (node (node (lf 10134560903) (lf 100067638165556) (lf 10134560903) (lf 10134560903)) (node (lf 3288703019) (lf 828750301762093068) (lf 3288703019) (lf 3288703019)) (lf 130306960662733) (lf 8389566549)) (node (node (lf 43432789811215) (lf 927851479636181056) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579237) (lf 801728704534691860) (lf 31339638579237) (lf 31339638579237)) (lf 119311307415701) (lf 3490073)) (node (node (lf 954862087049461892) (lf 1062965521542905892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959840811) (lf 1071984265401319528) (lf 3959840811) (lf 3959840811)) (lf 8389402717) (lf 3539297)) (node (node (lf 855771900802187406) (lf 8781289765007005958152) (lf 855771900802187406) (lf 855771900802187406)) (lf 7822338331541218279556) (lf 1908841) (lf 94567664025616))) (node (node (node (lf 9731907719) (lf 12482773050) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125925) (lf 7231889365801174908940) (lf 130303739125925) (lf 130303739125925)) (lf 100949364644900102929465358) (lf 16577880247)) (node (node (lf 26939175854093) (lf 950340894631034892) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573461) (lf 828752502127525924) (lf 134702322573461) (lf 134702322573461)) (lf 581655) (lf 3326247)) (node (node (lf 1253401) (lf 1044951123436044330) (lf 1253401) (lf 1253401)) (node (lf 4362559533) (lf 8707800041680603316260) (lf 4362559533) (lf 4362559533)) (lf 942187) (lf 3309941)) (node (node (lf 1351717) (lf 6272631650169745866760) (lf 1351717) (lf 1351717)) (lf 57729259986953) (lf 16040943819) (lf 954842294161932304))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 102264782405656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 7674593206973476683784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 99135754527527676485877828) (lf 1941613)) (node (node (lf 84122371432581) (lf 12483035194) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062944631225090188) (lf 828739301008605196) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 131405532684431) (lf 7852597305)) (node (node (lf 26939175837705) (lf 950357387305697292) (lf 26939175837705) (lf 26939175837705)) (node (lf 828761849185206420) (lf 1098968479770247204) (lf 828761849185206420) (lf 828761849185206420)) (lf 2023641) (lf 3195187)) (node (node (lf 84628054252196339615170568) (lf 116010825220144) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389140533) (lf 8781713119864653971494) (lf 8389140533) (lf 8389140533)) (lf 1876163) (lf 3449251))) (node (node (node (lf 1089541) (lf 837753097870065688) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 7674674271766769500168) (lf 12416508069) (lf 12416508069)) (lf 1663051) (lf 16040943823)) (node (node (lf 10403045515) (lf 13825441870) (lf 10403045515) (lf 10403045515)) (node (lf 7449403407) (lf 765699907113009166) (lf 7449403407) (lf 7449403407)) (lf 12396576851988690042896) (lf 2056383)) (node (node (lf 7674566190327676371080) (lf 1098994317085540366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105015777091751) (lf 114359947362352) (lf 105015777091751) (lf 105015777091751)) (lf 5973286937) (lf 3522881)) (node (node (lf 7969822190145161576584) (lf 936853181668393022) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325111) (lf 882809985133166640) (lf 12819325111) (lf 12819325111)) (lf 7315693605) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 10604216350) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 639588116121894924) (lf 1400875) (lf 1400875)) (lf 100344827885064449117683724) (lf 7852679219)) (node (node (lf 112709673787525) (lf 918833286473154612) (lf 112709673787525) (lf 112709673787525)) (node (lf 133602810945683) (lf 765690005200125966) (lf 133602810945683) (lf 133602810945683)) (lf 679955) (lf 3244301)) (node (node (lf 99516071190675) (lf 116012436684880) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 1062953976402378814) (lf 3825639449) (lf 3825639449)) (lf 1810587) (lf 3408215)) (node (node (lf 10551960982613777367054) (lf 720652915320127496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 7674701319752812838968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274567) (lf 1597536))) (node (node (node (lf 13355835527) (lf 113261777895476) (lf 13355835527) (lf 13355835527)) (node (lf 3288703013) (lf 6272631652368769122316) (lf 3288703013) (lf 3288703013)) (lf 130305886822541) (lf 112434676543674628493180980)) (node (node (lf 113809185431687) (lf 112158508318796) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825639461) (lf 6567779561946705330196) (lf 3825639461) (lf 3825639461)) (lf 134704470204565) (lf 3473695)) (node (node (lf 3691192343) (lf 950360687585460262) (lf 3691192343) (lf 3691192343)) (node (lf 105015911211163) (lf 855774093315014692) (lf 105015911211163) (lf 105015911211163)) (lf 14832795852) (lf 3228009)) (node (node (lf 10805821592) (lf 765699906710355976) (lf 10805821592) (lf 10805821592)) (lf 5302198343) (lf 1908967) (lf 109960827043856)))) (node (node (node (node (lf 1335429) (lf 113259898847256) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 7674611221371986198536) (lf 12148056197) (lf 12148056197)) (lf 128107132035271) (lf 13429720636300764741676)) (node (node (lf 10268844169) (lf 13825065024) (lf 10268844169) (lf 10268844169)) (node (lf 3288686631) (lf 1044912086343614476) (lf 3288686631) (lf 3288686631)) (lf 1071971074416623758) (lf 1693418338057388088)) (node (node (lf 10035389090457605750796) (lf 1098994316951322636) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098979476296204436) (lf 936839992696242214) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1728663) (lf 3359031)) (node (node (lf 101715631349911) (lf 130856044576816) (lf 101715631349911) (lf 101715631349911)) (node (lf 1423205655862738988) (lf 936842186350526506) (lf 1423205655862738988) (lf 1423205655862738988)) (lf 1990891) (lf 3219847))) (node (node (node (lf 4630585349) (lf 83571205734424) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 9002839845076273135624) (lf 15637880999) (lf 15637880999)) (lf 13758980235) (lf 16040960233)) (node (node (lf 13624500363) (lf 6863008537417445982238) (lf 13624500363) (lf 13624500363)) (node (lf 4362477585) (lf 936836692953399310) (lf 4362477585) (lf 4362477585)) (lf 114912858316945) (lf 137455464202430)) (node (node (lf 936836693155217544) (lf 116008409235476) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 105015642742935) (lf 134151156957232) (lf 105015642742935) (lf 105015642742935)) (lf 14564270233) (lf 3260741)) (node (node (lf 2080595979) (lf 1071972722542493758) (lf 2080595979) (lf 2080595979)) (node (lf 4362592313) (lf 936856480001851440) (lf 4362592313) (lf 4362592313)) (lf 15906709733) (lf 12483584058))) (node (node (node (lf 13221798021) (lf 11543248940) (lf 13221798021) (lf 13221798021)) (node (lf 129205167022219) (lf 6272559594774731063308) (lf 129205167022219) (lf 129205167022219)) (lf 114912724082829) (lf 16846348531)) (node (node (lf 918813498284261508) (lf 100063880151094) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6863008549520194945170) (lf 8560172033800502018062) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1728659) (lf 3522833)) (node (node (lf 117108257235077) (lf 950350791846445092) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974297) (lf 1062957274937262148) (lf 101717107974297) (lf 101717107974297)) (lf 2056395) (lf 3318163)) (node (node (lf 105014166282395) (lf 7674476113383164837896) (lf 105014166282395) (lf 105014166282395)) (node (lf 125907840344261) (lf 7674728344649111994430) (lf 125907840344261) (lf 125907840344261)) (lf 15638257863) (lf 819754099167117364))) (node (node (node (lf 1122313) (lf 12214337590) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 8560027917512914272268) (lf 7315267629) (lf 7315267629)) (lf 8707800064226900869260) (lf 134706416484532)) (node (node (lf 711647915559436422) (lf 950350789967396872) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852171301) (lf 6789203541226405904404) (lf 7852171301) (lf 7852171301)) (lf 9002984002601856041108) (lf 3227941)) (node (node (lf 10268893319) (lf 1098994318696153126) (lf 10268893319) (lf 10268893319)) (node (lf 855786745484361882) (lf 1062939679261065252) (lf 855786745484361882) (lf 855786745484361882)) (lf 12986944728738600517712) (lf 3195245)) (node (node (lf 319523) (lf 855771899257929736) (lf 319523) (lf 319523)) (lf 15503843527) (lf 1908937) (lf 9664462864)))) (node (node (node (node (lf 1335431) (lf 711652308303462424) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 882780298319101960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 128106595131529) (lf 15906726061)) (node (node (lf 7379382255801213173892) (lf 116561655005256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228259879) (lf 7674674273965792755724) (lf 4228259879) (lf 4228259879)) (lf 53331750412365) (lf 2056427)) (node (node (lf 114908697059469) (lf 950352989393338382) (lf 114908697059469) (lf 114908697059469)) (node (lf 93694038668630720082395158) (lf 855777398426681386) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1108004269683425430) (lf 3178813)) (node (node (lf 101715094446217) (lf 1071972721737187378) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244511) (lf 8707718980185845383210) (lf 35738356244511) (lf 35738356244511)) (lf 1990819) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 98966650126366) (lf 2483200005) (lf 2483200005)) (node (lf 15637717129) (lf 7674728314962298044424) (lf 15637717129) (lf 15637717129)) (lf 1679437) (lf 16040927441)) (node (node (lf 9887652990688889487364) (lf 7822230229749414133804) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 92487031319406406334308386) (lf 1098966279539032078) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 14027432137) (lf 3260675)) (node (node (lf 12013707411) (lf 1062965520469164052) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1098976176351641650) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 761883) (lf 3391821)) (node (node (lf 12550660251) (lf 1044951125986181200) (lf 12550660251) (lf 12550660251)) (node (lf 565315) (lf 1062963868517138480) (lf 565315) (lf 565315)) (lf 16443613413) (lf 548928))) (node (node (node (lf 2617319431) (lf 116559775957036) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 765699906978791436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 121510062301381) (lf 2007157)) (node (node (lf 918828891648401540) (lf 954865381221597242) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929061901273685835922) (lf 8781695092272004923406) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 102762089264516544363790356) (lf 3375385)) (node (node (lf 954846693886673028) (lf 950363985986175012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 1071971071261786192) (lf 1531963) (lf 1531963)) (lf 1810525) (lf 3473761)) (node (node (lf 105014032031887) (lf 6789041405042750504968) (lf 105014032031887) (lf 105014032031887)) (lf 125908377247941) (lf 16577781927) (lf 927851487487967304))) (node (node (node (lf 9740205143287027277830) (lf 116560447045686) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926403915789) (lf 765688905688498188) (lf 59926403915789) (lf 59926403915789)) (lf 61028331806735) (lf 2023543)) (node (node (lf 927828394254614662) (lf 950373879711924232) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702591025331) (lf 765702107344224292) (lf 134702591025331) (lf 134702591025331)) (lf 729111) (lf 3162407)) (node (node (lf 10671546503) (lf 950363986388828202) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 9002839860469435924516) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1585320401457315920) (lf 3285391)) (node (node (lf 1368227) (lf 1062937482117349384) (lf 1368227) (lf 1368227)) (lf 44535120453701) (lf 15906726091) (lf 837748699823554576)))) (node (node (node (node (lf 1597579) (lf 810731500105793560) (lf 1597579) (lf 1597579)) (node (lf 12282290311) (lf 6789203534629336137736) (lf 12282290311) (lf 12282290311)) (lf 8560226109437932765320) (lf 130307497500845)) (node (node (lf 9597722763) (lf 116561923440716) (lf 9597722763) (lf 9597722763)) (node (lf 7449600049) (lf 8707800028486463782924) (lf 7449600049) (lf 7449600049)) (lf 53331750412305) (lf 8389566573)) (node (node (lf 114908697043081) (lf 882783597860782094) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 1062942981286101034) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510288969) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 1062965522885083192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341815) (lf 8707800044979138199594) (lf 4228341815) (lf 4228341815)) (lf 7852597349) (lf 13087473688))) (node (node (node (lf 10000343173) (lf 109961766567966) (lf 10000343173) (lf 10000343173)) (node (lf 127554490237064) (lf 9002947931467330224136) (lf 127554490237064) (lf 127554490237064)) (lf 59928820162573) (lf 1941713)) (node (node (lf 95117487743115) (lf 819754092523339828) (lf 95117487743115) (lf 95117487743115)) (node (lf 100617462112403) (lf 7231862345302922264590) (lf 100617462112403) (lf 100617462112403)) (lf 941365585509941392) (lf 3293449)) (node (node (lf 46732801155093) (lf 116009886548010) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 1098979474886524984) (lf 35737953558553) (lf 35737953558553)) (lf 104576584825608356753915930) (lf 3293521)) (node (node (lf 1302559) (lf 1071986467847127148) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1071986461069115440) (lf 1663171) (lf 1663171)) (lf 16443547813) (lf 13826023502))) (node (node (node (lf 11208302727) (lf 102266661453876) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131661) (lf 936836692819181580) (lf 26941055131661) (lf 26941055131661)) (lf 121510062301325) (lf 8389566517)) (node (node (lf 5301739535) (lf 109957605818432) (lf 5301739535) (lf 5301739535)) (node (lf 3557187621) (lf 828750302298963988) (lf 3557187621) (lf 3557187621)) (lf 134704738771093) (lf 3522841)) (node (node (lf 954862087250813060) (lf 1071972720797663268) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3959840795) (lf 765702099828031524) (lf 3959840795) (lf 3959840795)) (lf 6241820749) (lf 3162467)) (node (node (lf 855771900802154638) (lf 6789068426640514777096) (lf 855771900802154638) (lf 855771900802154638)) (lf 8412634141899923931268) (lf 7047274569) (lf 98965710602256))) (node (node (node (lf 110510650499207) (lf 109963645616186) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125901) (lf 7674611223571009454092) (lf 130303739125901) (lf 130303739125901)) (lf 100949364644900102929432590) (lf 2023655)) (node (node (lf 44531361898509) (lf 950349690724188172) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973625493) (lf 882795697656070180) (lf 101716973625493) (lf 101716973625493)) (lf 974871) (lf 3162411)) (node (node (lf 31337759285257) (lf 1062965521945559082) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140539) (lf 8781587017975575740452) (lf 8389140539) (lf 8389140539)) (lf 106994141370981130044981282) (lf 3252619)) (node (node (lf 10773132750418740527108) (lf 738665108900970504) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 57729796874309) (lf 16040943787) (lf 86871619387416))))))
set_option maxRecDepth 524288 in
private def p22970 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16f427386748f9b2f6c37643318ba20cc206bc0ad0aa9034e069800b01ad11d62ea85ff08ea08923bac5f904a51c6e0318516875b1ddc38d436586ca075c1d6476783a60eb2398c6d30eee1bc2383c0a904a91c160fd82f70c9a0b4a37cc74f0e611bde1f584228d8b04dc02281548d6b11942aa46b387da00921e4c3b709a60f22358c1fb0b16163c112801505ad174e0fd8013003608942c682d6890f17cc3064425813603f405b432f8c2e166a194c04d18090016197800504120ca4430432f94320cbc11383b3144d00161978487000a1094519457d8efe1d9a002c005141e0a4450c4487890e28641978227144e0ecc0028a0f14420d74108820f065e00145078c51143207d414a8293147a276c2ea806511761f34607857b837606e4012448794320cbc1138a270766314419488b4884b00145078a1903ea0cb414a8293147a276c2ea833180ca0892197c00518290ade3c786c480a71ac400340059432001451383b3056e314450c8053014602a44e7812913b603f43f9405380a6281c11582b703ea09542fc85ff0c850cae03282550b16089215bc005144e0ca450c827b0412273c1d982b701520caa15bca19000a289c1d9827b139e082419482b70657276c09480fd0fe90ade50c827d00a6281c115832904f608241978005144e0ecc105820d03ea23dc32180650baa17fc5f58225056e166c165832a865f273c51d83bb146e11bc22087d28657165434d8025062b06e41b942b780ca17541128beb0bfe0d8c1b48367065e0cc41d287d101de03dc2cd8025025e121c32a813b0a2e174c0ca815e80a7001410c82430c6a0adc50c400583ea00141ab83150bfe09641138a070152014a002c315000a28841138a0700a6089c5038a1903ea02a46238bea800b001418aca19044e281c15bc29b1479014e50c829913b500161138a07000a0c543568a32800b014c11a8a39044e281c2e481ef18a20ca40fa82b718720ad42bd857d0c8e27840028a3f00960c1410e85bf042e1bdc13e827b0d6628ec19589ce80a7089c5038a19188a089c503823514721c1c35a86f903de28640fa870506220d44212877505320a6c02983a513b628f405485ff01de095413d81e7025d1c161138a070e0a1acc1948a1903ea0a6414d89db147a02a42ff825504f608244e78c53189e2782629c6d1026600c40a0817d06a9314612d8a1903ea09b412e826f139e283c51d80a31875312e300855498931dfc3b8477b8ef61e3c3b243e38776119c1f14c4388c611442aa46df8f1a1c1235ec1890d7a1b7a61fc54f08e11df633381430d721df261ec7050d661c5c1c74c2b87760f8a612c06b0a2d304e3628bdb8f1e1c023baca1903ea0a6c14c8a3d13b602a45f5432997b60ca235dc6bb0ee92f6e5ed835705b228640fa8c25026e278417882e9147e289c326822718260b42612cbdb06ae0b6450c81f518560b3c51f82eb144e089c609c321188628ca5edcbdb06530ca4510432b8eda183c21b8441180a28da194c2d905b6289c17082e313c228fc6278c1314660b6450c88f705b60b8451389e1044e08d41a883290656012c503829b053228f44ed815f0ba7137c2738517083e0ef403384870ba60fca609ca19052e281c11382db144d2f6e16c8a1903ea30fc4f0804b026e30945ed82170b0a2f646258255182602a4519829d13b530966248c25187a289a627c9f303260d52612cc3f13c20b640fa8c4f17b219346124c4f9892312e5078a19182a0a441968a32989330fc4f0813700960b640fa8c491856313c1674c49841a28641b1836d06d6092c1268a331896193451f82eb1892289a625c13700960b640fa8bd91896313e51f82eb144e0d440aa4c4b83ea2f645198137009623dc6258223077e1554272815c8447166c01282230b3600943418c4d82f60cda625ca191893089c621c297140d30fe16c8a19187e283c17482f1144e28fc1138a071886311e1b18c45852e28ca621c64d143207d4168832114660ec443e4c418c9a19b261fcc3f05d2289a61fc247187b089c60a4c3b8bf2095261cc133056930de1dd804f0b820f7a36ac3bb009e17041f046b98d721b5237fc78d0dfd11d6009825488df11d42a1846e986b10bc2384c338a5e108a618c7730d971d3c3654c2f8d8e30b63bf872c9857193416a4c298ee21bbe3bf86ee984f180c0578256984b0bac51f4c23815230862ff82548d9b1b3407ac7950dc103ce079801301e9307e0578554983b19342d8866a983702ac2aa4c19815217e412c4c17876a1e143c38722982b281c50c828f141d304e0fd836305aa163c1294c118c020952607c377181b1a7434d859a98172fa40f08c09836a0092603c3eb07da0892212c5c90439107e2128505083d30161dd84e70b7a0f8a601c5fd0bf61552600c52f03492ffe29781a697fb1d4c5fdc7930e812fe60da80b0888b10a42224bf7886612425fac5170d4615525f9c5ef08452fc61a9815103492fbe1f4848e97db10ac2354beb8bfe09621b8c56d0a52058c1a481c7031206a637087950dad067e0d48509033d0dbe1b8855306dd2fa60b981b303c12f9e443837d10b12f960db81da97c714a41a1868c97bf0e6c5ef4be18ad214642ac857297bf05a40e14bdd8ab615a4251856f8a4615ba052c0a1014a15525edc5930b06012c10b4bd9826e0b4a5ebc1ed0405) (q (ReplayFast.packedGroup 6 0x19962b0813f0cca1362685c4fd031134262a784729a0f1a041d586ae9a0b016c04b4d03802a0552680c73d0dcd33fe27f868c99fb010c01e846e8db3011406641818db206023b2c67d058219523a6c74d0ec90db61b685548d6f130c211841f07ca0f0435b8bfb09a90afe00d815482eb05d415f4cab815230823bac6e50e761dd23f9ccf70fe62f8a601c657195512166018485086932861a18ca099f70f0c5fe4cf9885e11b267bc1670686062267ac3e708f533ce21685548eef024c2f7812f025a107c024809f01a905ee0bd877697fb156432e8be117fa1352678cbfb0ea615ca677c219047d33b606c847c99d7135c5fd8ce98ea615c2672cce50d5d339e0b9802499cb188c23f4ce3826e2cd215fc2bf027533862de83de99bf10ac244467587ce11fa337c6750b0a19ba1fcc6790a3a130c32e856117c61e043c1874517f60fe426a4cdd97ae1f363e682b099b710a423d4cd98a7a11ea66bc57117fa136266ac1730275334e2ea822499a31c0c158436186c214fa667c3fd0e8933362d983de999704640448c0a989b087c6264407880e1a22661c0530da1324e32e8be2987330e40c44c65809e170410b4c398db630e2203c4fb080d30e63aa82ba97e31d4415d4a37885211e23cac2f904560cd23c9c5dd0d211e3e01f804309d51e360bd878780c2145a3c2c657027a13ba3bbc17500491dd62b58cc28dc315a4370476f8ab228da3b5c4b119251d862b48c64840716b4101432b83f20caa243c59d090d1d7e0fc877488eb07e423a474f83e630e22bbc52d17e107162b681c4857715a42bb42b983e60ae215ac1f3057509260f982b483e307c412443c7876e0f1a1e2c3b707890f2e1db83ca840307b4100420783da081a23dc56b08f5136626184d889ab130c26a45758ad215d20e4c56d039107062b681c0838f15b40e344818ad6120223fc56b08fd11e62b5847888fb15ac23e420583da08120ffc1ed03fd1bb63c786ec8e9b1e3c3b745018f0e14023a5c7870f091d1e3c987468e6f1e4c39b453f8f2a14fa38fc71f0ed51cce38f87328e7f1d3c39f46bf8e9e1afa38ac7770e291b4e3bb86d28aff1e342bf40538f1a014a2bfc75f0afd1d263b0857e8a7f1d2c29f47478e9a14fa280c7490a011ade3a38500800f1adc003421d8b9207bc10e41c382d215b40e14cc98a4615c62b4857089d314ac2b284e8998f05b40ed4be38cf22f8a5efc56d17bd0cc60fb83308e0f07e438347f583f21fd260cc1f91831301e0fb8c06982307e46084beb83f22faa10bc1f5042d0f6e1dd83da87c30eec1f04655899a195209dc4cf027508960fb822484a307e412844f1899213c2275c4c909d513be26484ee886b0efc21a43dd87760f721efc3bb07bd0fce1de83f284b307e412c425383f2094a12bc1f904ad09560fc825485ab07ec16a42d783f60b5a169c1fb05a50b3e0fd82ce85a307ec1684bd983f62f62645c3a51915317633d8c5c984f07e46134cc582d60682661c1c10a7a11ea660c3e90966108a65fc429088515be291856903121d642b74cbd8a461af45f04cbb885611c235ec6bd0eb92f6e1d58bda9973059c18f4741827e1d0265bc3e90a2d312626989908e5b183c624872c996b038c0728024996705b463545738ad215ca658c5bd0cd532be1a78151190132b62b68163038532ae09e8c568e6b1e1c39a4ca98eb206023bfc39907691c263bf8708994f281c3474ca5899e145a651c1b31811328633c868e993f031c01244d78986135a3a0c6630e8131e62b68c78993b0f9c2054c9b83ea0c224e7c3a7139d30860fc8c20993316bc2cd4c9782c6061264ac42f0aa9324e1f48c608e53107428981a08d9f1ca436747398f2a1ce261dc03d0199062e0fc8c3a8303062c27b818099231c3c39044e9899213a245dc4c91175273e15e89ce98471a046118c5a991f1c3c3a84bef89622fba4e7c34f139d13b626484ec98471a641d381b71846322a641c52919053236639868c82a7054c0a58024991705e4644c1b703c1321e2158554990b15442394c83830a1fcc3464c8182e231fe29681a298fb15142a3837298f7130c32e84d898f3070c4f0c9e1076931de2968c5897b7151c5ed4a3d874e28f263ac09117fd31ce5fd87828e1f1e543874c7187ce1d163ca87450a0131be33d867f0b351c9e39487268ef30abc1da473d8ef21cf2636c0730311308e611837498d70ea45f244ed82a213b2634c4cd0aa9319e25a848e98cb147c25285708e231e1c388475b830a1d663aa86db8f0e1b6a370c7210e4a1e543ad86e10eb2070c29b857298c70b8c3ca870f063531863168488980b30143704c5f8d2e1a542cd4c5d899a1a5432a4c5b8d320ea43574c59899215942764c57899213b2274c3cd09d1315659c83b31645314e26484e898a31d6c3ac4c4f82ee0fb428b4c47867e0ed2622c56d01b6071a60ac6250c52166a602c7950ea12f6e0bc81da8e8314742618740947f1d643ad8724947b0af41994a3b874a05e45f247918f261e4251cc56d072e06c40e14a378986146426c8bfd17c11d0626c81850db31d043c986d8944305c40d146e98eb61ba2503c7590eb61e224f0c6e10f2a1c824e7c1710d020cca101c03b040522ee2b283cd09d522d61a4852903111fd60518c208baf17642eb85168fe71e2436ec75b0db91f4e05180cc8fa3) (ReplayFast.packedGroup 6 0x31541d783b116412e7e5cf825d176d38f61dd85950b0e14b42758c5302a219b271dc4bd1c6d38e60fe827516f10d9e1b385549c67376c14247d98d0238ca3ebc7d9092e12843eb47d98fb2126c3ea4e3787760ef4048852f083938d625a83bf077a3182719c1710a2d38c60bc83369c5f08241224e2d869236da715c2090611139e27383e09c5318ec1224e27861e16dc183864d0cd50f8e02485b907c538960fd81f906ed360e0518d829c4718142cd4e218146094270fc647056938760198e109c3706c46564b6d8a4a2db270cc6410489385e04781e69c2b10fc429473182821cc46fa4e1380621092708cd8f040d092609886df049105d60a381749c1f0bcc1b94e0d8be6183a705c0fd05610d8602a807486bf1d441af83609b1f363c05b4e098b060962703c4050bc5381607c80f29c07016c07b4da58b46170c6d282009c03170c2f140cf81f2033a6ffc34f034d37f60548bea9bf715d415d853509e611ea6fcc521057537de60281c68dfb178c38f86fc9beb00cc0ff431980ca03da18bc31909fe0c5a6f9c5a71bde30a6614860e9be3170c2d18da51bdf00cc5eb4ded986e0f7c02182449bd7104c61b4aef9bd62bbc1768b729bd70b8416f8ae89bd30f9c24d847a9bcf19341694dc3807a044c6e14de58c560fbc2444417882e16cc02183e09bc7147c24d8570826b04d405380249bc3147c6dd4ddf8a3e0aea6eec0651af9021e2968087029e06826edc25304b2028c1464dd9808616cc20b83de9baf09ec02380d49bab0474091846c99d3003c00e80cc96db12846744b6396da09741338b6296db2db41308b9094df3754547826714dd3756139826d16d9374e187813705ad2de65bc826304e62d925bcca8304c229c25b3cb6704ce09bc5bc4b6796ce09d45d64cd78a32335a6e8c5ff04a5373e04080249b9b029467780cc804300840118c6e9a5317546944dcb8a4215ca6e4c5350ae135e62f78d789b8f156c2b840ed81da03ac0124dc58092370e04f80ce9b83148c252807305761d6467b4dbf83ee07d411f4dbd8096013c2754ca7994e15c26bec2250cfe17543574cc38e3e178a601c3a3077300ac65681c70a7606bc0d680550a02050c1dc8cc291771d2c36d8c028bbf14ac27488bb0cae04f46be41ef83de07cc18e43fd8bbe0ff26ddc55d0ae136e6373873d0dca15b406e83e70a0214e423d4db78a520612601c52917c6300c0c24d7d8cf235f25f9c4bd17e536d62eb82249b672fa46d981e1181615441f8848a9b67144c0bb848b1b6310cc0124daf891e1234289855103c136b629588ba9b5717dc21a4da98a56108a6d3c9e908062c92588c299162133be022804909d530266ce8c08996b17746774c09996a07766ce81df03ba05dc6044bdd811201f40124749808e2f72304c09f01e1110e291857287fb12842ae85230ad215bc0c2802b07fa100c3a28539098e110c30487490d72050a6d2c5e30e3e1bd26d1c225047d33a61e18559088a1cdc6744da18a9e11aa6cfc1b703b9364e25c841e99df01bc6774b958bba33ba57dc09317292b7656e82e11b252b7656e82ed15f536760d9817303b513662ac84d899ab06cc66a47698bc601d435f87689b3712f43bb4d99836615526cbc49708fb10a423e4c6398c61b5a6cac65305a5339e0bb8ce698e315ac6384c8d8cba323426a4d9385be2b6a55bc101156d364633c8d7e9b1f1bbc3634d87850630641464b958bde12f420f48c98cbe19744644a95952a099c130827314ed2a5654a8a6904c62d7a54ac25d04da299a418ca9504c62e522e7c5bf042d1066290851b0a5220c2207c419081e145a2e6c5cf0b9a145a6c2cd8705c636125eec5bb0502085a3adc75b17b936360b381849b0f361c59b4d118cc6157c68844d78786135a6c5c68d140e15c2622c529188936261b98c1106dd361e16f8b069b0b0bbc57d4d8384fe062a6c0c24d0b3535fe28d865d0ac234426bec167190535ee52089d3020e2aa26bcc3e90962108a6aac09506a205c45ff4c458aba197c6aa857282bf05a4622415982be00340ac4d778eae11fa6bac65d0d1935ce2e882249ae3011c0664d6f81520092195c0a9065535b632b874b17c535ae256848c9ad30efc2aa4d678b7e19aa6b2cc93140e2f826b1c0db022135862e585b10b3531161d18c449abf180c05782549abb0e840e24d5b808e085a2f6c5e90bda166a6acc5b71aaf17d42cd4d55940e2f8a6a9c2bd1aa31a641b94c2f985e0f1a68ac0dd1a2a11f26a7c0dd038135363aa86db0ea21c3c0b38185031204f4037830b04860acc10c831c9a9706c41d08cac9a931ccc37a4d478b720f7a6a2c3f30a2d31ce26a8c730d11350e2c6866c9a83192c3364d3f813e033269ec33d0d1934ee34c86ae9a7314442114d3787d2122269ac08102de0682203c56518b213ac32b83c1080d34ce2838515034134c602483dc9a5f15442384d2d8b7a0f82678c3e7146d33ae2ac851909420f0c67544d999e21362695c3e10b7211c2694c0650449349e06f847a97db12b45f64d25811e067a691c2cb0ca9348635781cf0aa9347e2828513034934762e08c2a983b0c1c60e830e8eaf1cf43ab4d1b82da069a68cc497146d345e25c841d02520f4406080249a2b14f40e04d138756076a688cc8d09b1343e36d877488170f9c06e87750e6a102a686c7350811))) (q (ReplayFast.packedGroup 6 0x2446c94663819211ba253c4bb0aca18740648471025604bc217842b1c050dc6253837110d51986064812e8b2f0dfc42f44a786fe0dc442f8371094e21a42908ebf1d81165625284db855e358a253c39d074e1a0469d8631168e129c337869f1691129e1d3839d0d0234ec31a8631168e2c8c314862d1d5623ac1b884a70d321a7c5a28b431692136c1d98b3910c60f346d6841f0a5600fc0cb841b02aa144c11681370671136e2ca856512860ffc2028b4113de136c2de83d90f1a018433685170b2e05ec2bd8c94894f231c2908ec10ea21d7407a870f0e721c9c25388c10cf20d0474b44a7874e1a0469d86230c5a231407081c5038e14f4735437186e23aca1e2cd0d0ea90dc61c3834511d60f141b884a70a4a22b41ce82e310f615f633c81690af9129e3318657068a232429084a70cf20e6c0b482e30afb0c6c3898c510dd22b82253c8d311aa13a446843718cc20d141d386811d5634ec31686310c6a129c7638681074e34ec31a862d1d5623a41ce80e116722d0c5a2840506e20d4441944a7837e0e7459c8b4316462d1c5a282ab055e184c3b887730afa1cfc2f184a701c217245558b0b01e6019407b822d013e04ba464c65711ce239427488c8878b0e1c1e285251d923b0c4564ec9878a0e1c1d386811d5634ec31688ad1d8f0e745a1849b114d0f161c38345078a19dc34088ad0a421a343c0878901ea31442b9853717be21ea1e2c387078a22b42908ec390f630b674e87810f1203d46288ae197be14dc2b943c5870e0d1447583a71a7618c431a839d16922d1459c8b23168e19bc2ce82ab0c2613443b8857d185a178c1e285c916822c2c3e8832315c20b8459943d78cde153c2a28d4107ae3b0a762c54f0a8a13a41e68d411d8716dc2354ec18aba15ca75ec55d1b1714846c54cff89ee33fa475cebd10d60dfc75e88eb10bd3af64758eb3870e3ada475ceb310d223ac75e85630a4215cc75fc75d0e4e1d4438780f510ba3abe33c83411d5d3af61d386811a7618b431c839d168621a424b88669d770e740e24eb3870e23ae43588ad0ab614842b987510e1e1d543a588eb1d6621ea475c3450a4219e44754eb3874e1a0469d8eab0c5a0e7475988a68ef30e743bc4eb9870e217a75bc37b111120a61bd8828903b0d041a2834910393ad61a0834910493ace24b8b429d6319e4757c39b1d2f05a474b4cdb892e336a756c6311a7523ae1cd816911d60c6a6bcc62d1d5123ae171868c8abf0f0c28d855f09a9232e04a8d78919323ac46488ca9cdf09ec7374eab8c723aa634083a71a753a9e2dc83da9d4b05c41a881a49d47019411f48eb85b2232433188ea98e7146c6394c178bba195c3444747982e1a3221ac603086913e627c87469d43188c69d46b3877a1aca74fc39d05560ed245fc347068622fa0d7c0f51a9506b639183b480b317bc321400780b206b40d780070da6050274ec67906821a3274dc1870dc93a5674a80249d330e6c36b86db01ea1c3c3918e97838e0c7c14c83b493c30abc4f04e9582f6087c03e80e707e201b23a1c73d0e853a4e3168e669d23165c3364d438b02350a747c2ed16ed16562c385950cd93a362ea82429d1708ec19882448923124431c848a887315b40d88693087134760278d1c9ba7374c1844e89813e03ba5e0cbc104ce2e02743c0af04b1112e0fa81f90505088e0fd82c90445111e2238535089533362088ccc9d0b04dc17a82d29d07146c63d4e818bf209626ffc5090a0e0cd47258dfe9cff0fb404284209cfb037423d4e7b8b06163c3354e79865a0b5a72fc23d1cbe091273bc5bd009230aa73ac64d1cc139ce24b8dc69ce316ec10b4e6f81460342736c24b06e939ae27e84809cd318fc0954e67896a12320afc0f502bd39962db866a9bff087c012460b84260a3205ac60b016a11223adc1670eb534f633c8d3c88731e445fd85630a36197426a84391bfd398e3058b9e9cc316fc3364741868e1d0221cc4390d41397e02f82249cbb07d41834d118a520624347806f0bba090a3c9cc970eb2110a3a0cd1109fe1d02120c3490a5222d40c2806f027a0c1c187832d0cae1e4c12049e181b60e744f081c699230ed4648831a830f08240b386790e961c440c38be3063604f432b82b3061931e60d8839718f1396e16a83388e83157c3a041a9872e058c70d81a91169396629483490d1d395e2f385eb18bd39565b782611725394e1de84cb0a2d394605f80c50049331629681491989393e161816b82d604ea726cb6904ea2eca725c1fb03ee0cd2724c423083a16cc6154dff8986157c3a347c18f821f0c01240798f5a1eac012407782a23492000c077000201e2348c1711bfd1a2e34584f50d21391e0b8808f06a2069a692c3531a49391604a8353033d390e340867b05a537ce2b183c319193446294813f1a21061e0b386790a521d2c36d87111942061c18f85dd00de086411f824304120d526ebc2771be51fce29487f299f7147c67d4cd78ab2335a5fec51917f9354e1d38d52994314a46504cf78a5233da273c5bd09cd344e0518dd68ccb02a4128451d82f2344a101c51d0cc907b60f682029b630b1462e4a39891e12341f88db08a7f126c1f38478890b03d42b68693147206c427c853e815715540558484947b1a0451e4e418a2614242f7863908450186030840d07e538fe0db81d898ab) (q (ReplayFast.packedGroup 6 0x1ada21cc1af0cb2001c44680070eee05c42ae852110c222444758381012231d4297887d03420cec09e8d7f18f61d0c21c4777800e05c41a78c7511d506be0d7800710111d0632f8d3c8cb306bc00381c11012148476087550e9614b4290807710c2197c69e8e4710dd10e627d8677074e34ec311862d1a32223a1fec04502ad0f4e23780c9109d06be0d781c1800e224a0d7c007112a0f4c2948ec10ea203d400387b90f6a05f40d7816309760ff419d8343068e21bc43083a70d0234ec62681c10c6233f42bd8d5287fb14a476087550db61d2c3a880f5000e1ecc0b1856d030a06241fe886f188a324c47443fd8a523b043aa86db02c60624037817d035e0f4c3a880f5038312ec1d386990d0234ec312812f025a032406c8707038206ac1ba43d38a523b043a880f5000e352c43e41af87a6001c4468809035e0d1c622838110de21f47558438835f001c1e98861035e21f41fe888b097a024c2f78e2f0eed10e659e84970d320e9c340888f0c5a1aba1fec0070aba202422187510e72223467d843907fa0d0c43744398942001c7558699074e1a0459386af16860a7c3168833111d0f4e47383d305b2024c1aa865f067615742908007111a202422187410ea21d5444887390e9614ac0d7868b0d1a21f42ee867709f6330444783a71d4234621e9c8e7067615742908007111a20240b184430ea61d543a586db031201bc1e988910cba2ff46b284390d160f04437887d0bba3aac20f43d38a420cec003880902c6157422187550db606243a880f50cb21ecc2b684d1035e0f4c43788e98cf2300a1e9c52106761b6c0c4806f10c221f415e87b90f6a12f43408699074e34ec1dc8635182a0f4c20f48e58d020e9c47241af8aba001c4048443035e1d42473c00711d2239c44688eb912233ec44548e986760b641aa865f0aba001c4468809111612840b184430ade1d54037874b07020e2c345887d109e100c755812f16b22d2c0628ce091cf239c003886091cf134419d800711160d341fec55d111a1edc3d9880910de12840b184430cf21d443a987551b161cdc3a586db07f9239660a8d3a91ab23543c447298a5e15742908d7f191a362c09e83c109261ca2471c08f025d2356628878c904b12e41e6846c8e37019c38d47938cd21d9232cc55d0f250ff665086590cb60ff23fec05b00491dee28d8d748d9b14946f945958a361652333c4bb025d165632e8e9c89af06e472744af9a5611b2253c08d029a067a1b8c45b1a61049e2ee868a800f001c09388ac830f0dc44e784a6824f049c0c38007073a12bc1a0887a895f1484003837110f605a42be8c2d0dc20acc32b8e9f10b60d4c71542418cce1dec2f14187800e3ad41b8839d04821b9407a87211d3e205443d818710b5090629080070482001c3a8875d0e1e1c9c757887a848315cc29b8cad17be2092093c24106e20d3c0b886811c9632bc29080070b2a06c41cb86cd027a05340a387cb115615645f08d550ea21d4c44d80f517f6135c0e288a301b2038406d88a70fe23a5404784af0182049a366c371000e16541cb81b1069e32bc469819f0a5e01bc69286cd17c21d4407a81c501b61fc2366c3970362238c3fe80db055e12940e286cd022116564e788888483001c1b88241094f0e9c40a8349094d09060038595000e22241be881506e20d341cb8b39000e058c70d86e50e961b6c12086638412216a2cac349102901ee03d8e51025503ce25d846e800f198c2ca80f302fa0dc416c8879000e22a41a0837101e61654331887902d201dc4f087ee8cc703cc1b889cf10221656079866306e223442908ec10ea62fec2ae8595027a0544741887691a31484760875d0e4e1e3e3a8870f01ea3aba2cac5211d821d7436783710f1e0cec0cf806f1c8a349443885950fc11e3e46885211d821d543a5837110ee197467f8d250f1d23462908ec10ea203d41b8852d11a20cec1a081a302c201dc1ce81c701b61f82468c5211d821d7439387510e1e03d47588371073a0ed415780770fc1198e0798371139e03cc1b8837f069e32bc2908ec10eba1b3c3a98bfb0aba22147418d55027a21fc0cf8d2500de16543f141ef855e0442079c0f306e207bc409834902c621e433c839b1d32278445a87ef00de0e2442c86631d36071a331c0d901c204b425a88a483df07bc2908ec10eba1c9c3a8870f01ea03cc757880483df03cc1b882d90a423b043aa875101ea1c3c0f781630db60d240c4806f073a1e3c0e380d901c204b425a887483df14840b186db0692062464b856d0cf20e6c6b281ee81e703cc33188d10a52058c1a48ec10eaa1b6c0c4806f0ea203d41bf839d13c2071c3f180d901c204b425a888291a3198c408c37f110d198e1a48371074e129e1ce834d16710ee6334865481e723440df8eab0d320e9c34086af0c5a18c41dc8813101e0e745fe80e116862c8c1e08aab092e0aac079880d0cc620021dcc1bf10262044407839d01c22d0c5918aab092e0aac079880d094e20020f7c1ef07710ede2d18206800f19742b0851b098615b433c8341073605a474e8c8d1afe1e041db803901ea1c3c3a28bdf038e07bc00348d3869e2882468c37f100d23261048800918f16b410348c5869a28f2460c6231d511e3e4f087e087ab0f543c78cef1b7a0142419c49519e11e362908ec08ee715847414771879a) (ReplayFast.packedGroup 6 0x7a40b68c889acf339c28b40b5885202d26b1c4a5055e146e1a0851b076935760f3806689b3197426c4b99836e15521b6c36b06d92b5e06f81ee95a702340d241ad8db606b2568c45b1b892b360db869907520dd24edc9db15a5277656b8ad1080627724edc9db08062b32507cb990806283a6aac565079a11aa5ffc353012a2ffa654cca90ae50de60fd81f906f135360b681d89a97296407d89e89a8b158c05a48af873a0e641ca88ae84ef09dc2d38e10836b06d40ec478f8f1e0bc47474b7385de2dca698c2e316ed34ae012857b1cd906760f18cb2831f06740c78516969302340a6820f1691348e0ae81a499e733cc2cd418582ce0d0c0c24d158c32166a1e2c51f07ce0f12686c0c301960092680c0a50d321a041ba8c4d0af533f626584cd0a92152c7114cf999f22b7c1758ae499f30ba41788b3e99e316cc1f043c7887610041e34b1786b20d7458b4cef8c3a11ba588ccef165a2c4455a4cef99de0a841538b0899df2aa4552c29b15492dd646f849d11c12bc65ba82ed05de0b7c5784b7599de0b841788b7499df2b9c1718aea96f303fc52c4a6796f209e41328a668573191c15c4ce182f22fc42a981e099b30cfc6c64cc181c232be0b481c698db149c63640838a5e1acc01280830839080e02d8608830306cc0ec413f827e060410143d5812214bc2b283cd1b5a12e41ea841d02921acc0608cf897b304cc0a042fd85fa2f62656c5b10cd9329e1418e810519325e2908ca6992b197c33c8ebc8eff0abc3bf4c9381520962538c49f0a6929a65388a68991b06dc34c8c5b19560dd263dcd7d1bba05dc0f044ed8a5a13b25e1c60104ad2dde5bb8b7505ce2f0a5bbc2db05be2dda346c52906921a3205bc031016d29c6133827504e62a42534ca7104de09e45344a7196de09b45384c7996ba0a845584c758bae3512639c60104a531a62ad84a30ae92fc634086ae95eb0b241918025041608fa574c51303b1233616782d1002a1634112478f95ea0bbc57447078bf21c1a0d4c397036214840d48cad0f1e03d40868bf08afb15f4185482383620e5c0e244f7838e071427b88cc8a6b15742ba4519893e208c3a8853487f706e41fd44d58a321352358c67d1a45180e3018e868ba70cb41b185d30d620962203c525080d22ee1a188ba987313246e643f982ce0fe22efc3430bbd1e5624e8db88ec308d43ca46738aba1d8229bc2fb0c9a19ca29ac0dd093e30e415d85370a6a13cc0e28d011cf9278606e849f187215d41c887510d5e03d439c862313c131162528dde9873127c2ba88230ea130b6320863b08dd300e30e84b708e1060e3ac818284470b2c1114bfd9492041c56448bf899e1334169447b8eae11ea411c73901ea03740e381c509fa336240fc5231d810cf645f881f067a208a5f6c0f50eed2f7e289833696730d4c59c4241808e39ba0d7c1af04812d2660e8244968f0d3412240b1885e02c25a2c61d08e210b474382889683132c6b4478f82c60d2463c46e58c5a2b82370c191048515f66b383068a67127c46e43fb859205aa1cdc1fb1cb909062908c2d06820e6c2be864702d21b8446886790ada1e3c2b98be1057614dc2998bdf0dca1d2c280868f07f6167c2e3824090430d2441044d58ab21352215c42b095a11c259cc09518012c2e25b864295c310ac6b543d987b213aa51ec42b095a37945f686190c2a239a510c4a500e630e24f0c9e1093e34524f0c4fd08fd250e2ee8d4c8eef06c43bb48eb8dce03d439e87511b9211ea0afc15f0ea123a639c8de891cf166c6068c68919b14dc2b84825885612b4630477781b635723b8c42b0ed50f1624d83c51bc51ca61d088cc80ef024c03b46e38b7230aa35bc52d1a6a13ac1ec80248d23195c74e4661826e1966025815c8ac3169c10044e7809a139a28dc72518a2377a27fc3410692201226bc3e71bbe1d4439c8d18894f051c26b443982d20e6c0e343f786820d1442e43d58a5e053c1ea43d383f607dc19c41c984ce36920e0c34d1a5106be1a28521073630b4171857c814b07ec0fc836e80ef12e43304067800e225421c81af0382019c00384bb00ee222c0528861011e04bc064838b109d029625d87b90f6a19742b0856d014a21bc0b486790392177404783531a4a04bc0968243094e051c06080650049072628d84c30d1231cc3c087890e8a31441fb8570814b0f4c05289cf10f9029625d851b0cba158405286e30f061d4c3448de3111e10ac0e443d3869e12ec3dc85dd011e129c6928e47025e09140a380c105f237fa0e4c4ff1d2606c406c83a103910296349856117f61e4426a86a10782181c1c183d280ef10e425d81af0382001c3dc87b500ce146c32e856109a20244297807710de05c43488c75034219bc430833b027a1ca463d867717f61e0c34583810bba21f420f86991a460f3c47240778a5e146c32e85610ada1ada033c007035e224421c84bb014a19642b28e3d0992001c0e087b510de157433c888b00ee218432f8381067a21f46c5849b111e10ac31686990aaa3a4c66f81bb0372019c2898087004902966d6814f02a202923a1c61d051902962748771014a16c474846598a5a391a052c52d0aca13246d683cd01223b140a4841d0d66029421788248873070432c8007035e10e4446855d0a4215b444888eb10de197425e80910a5e1ade0b486790bde)))) (q (q (ReplayFast.packedGroup 6 0x13244c1885b0cba215a2d7c4c9116e16bc4c1865d10b516be264866e897f02e44ba84cf05b20b7c177897313060c846f34205840a258431a849185362602198c2991959081605c822f12e902e60fe820512c207dc17389710766099c05c85d109221bc438a8331122e0a844c084bf0697133426585af1aad0cc64b883b306620c44118834b11e205f40bf892d07fa34c2248c97104ce0b9c0ff82010922169c4bf40b992e2099c1d981fd017212fe142884e8173124405c893e8923132401d803312f20f8c48140b9840a258469688f100be25c4173826712fa168c10086f30d9607dc26584c9099e124402184bf08261b8c1f1802512f610dc4818099021602e2248cd2d11e225c4133897d076607f44bc8d31040a25840fb87fd007a04745df892d1a8e0fd41ff897b08c212426a3c97105ce099c2d182010de61be4102896103ee133426581c9079226044c185d51ab134b619d81fd00de09121b8c3f5080610144bc837112f5301602a810100e912fe02184c9180912462a4850b092212fa646c4c9009233c46ff83f512f6043400047cf8d0e25f2102c2e71a8e240c102831312e607ec6a887fd191908166a38903040a1bc438a8d2d069605f41fe892d0f9e05fc47887fd1aa3245c14c89709a8f07f405982731a5a34c6141884e9a5b0ecc4b84cad8ece245a5c9c4c9099e00fc5c94c8d84320cec0fe823a983b1a7c42d4c058d0e34b44c14205840a13242d685a712f225fc1f189031bea09a44b84205840a009c016803711e224b45f9cbbf127d1ff601e84cb099e027c3fe4bbf8992133c5c9c19102ad1f3e19d850d0a1e07ec0fb839b1c9625cc4b083130f9d0ff626484cf07f923be477817f12552e1e497817f11e52a462b2847094ef2a4413c826514ed2a465488263172509c6134827112b92dce21f89b28eef30143bb4aeb9a622dca3c7c5b10ce10da63c782e905ce0bac575436786d20d9a466c32d11992e160db8d508e9b19742af4483813e045c2418d74890f16742e184870e9a178a13bc03304ed2d061d48c8c95b300c40a14a218a4e28820c2c529030902d62b180b495a306fc0f345a98b5235fa562c6971c3d0f1e2d283c6952709a46f743cb8b5a0f2a172c2e51b9129d608b8ad0879316a41e444358c9232b2057c0af086929ce71a8010949b0abc156884e8d6f159435b475b8a461d6a3a1c0c90e8529160498bf2879700ec1e54a37847a066411f408782da021c60448c1807a34fa358c69b0d611f0e01e80a3023e03323e0c04907c6119c6d48d468f7f169c5eb43d98aca0f6224cc1f90016007c05481dc816b126405a47bd8f7a2e1c1508ac48f7b0a6c14c8ad88f5309c43d4829b053229323d4ca75054229122caca7315260a9c5234587970a2efc1538aca89af0fd41f943bb98d6145462d418f84120d4c11d407981c23aea011c209183900661dd86570cbe19743d48d4f0f8500463e387c10b2a06fc00884cb00460ef400f85870032135c3dc87cb11a2001c03c81e71d521a043ec89cf0c6a063c0cd82170489135e3e08595037e1efc1dd80110046007c00c87cb0f722344003807903d2079c6778e3b1c6e1ef446084d68b2b16543e347d78cf2059c3a244eb98a60c1427547d585f20bec27847c19cde1ec22cac7a11cde16543d845999ad2367a2cac6991682155c29083bb0ae61d443aa87390e961b6c2cc85950faa1ee43e587ad0f0a1d0474e879f1cba1ea22cac6991682155c29085730ea21ce42cc87550e960044011801f00321ee43e587ad0b2a1f022ccc699168205e43408e530faa16642b3478597c61e140c247d58d322d042b283a9036e141c284852b18b6078431180d90fa916661dd8599003e00646458c2319de03c23eac7bf0fae11f423f83e70fa915c66f28b2a89eb125c2ad84f509f615c43ab8a36993b024460047bb80de177464e44d789ae1eea5bbc51f10661ce45bb4c478732311a5b0cb8f04ce2d82747c34107693a1e104823e9d0714bc3ec4e7d8e6e1112737c7b906fe1f2a677c4bb019233ba693c49508520f9c6934e39896e18746aa4ce187563382599cb17166523ae1f3849b11d52dde3a88e7294cf38e45334b7396ee2dcc1758b769cdb14b42754b41836e2d0226cc521027a1362735c52109b1397632b8d4f8a5a353a71bc4931c6e1f5a727c54b0a2d17362a085cc9c8f022c097440b82c6102a197c61b065d39162db859a8a6f16fc29b4e3d82a236b26e5c0fd138d1d660b383431b6e1d646e54c7f82a231fa6b9c23b1ae609126bbcde307ce35da0d6c16700e6149c19f81ad03110f46211841f07a21aca667c1670cf232846678cf69c5f19e418d4d4f82a213ba687c37f10991e563ca85010a76353a636c0dd093a0f9c0b18d0f18d936f61a1884a8b9f36f42e7440b8a4e01cc2054c75984a31d2715c4cf1b310bf632682fc9c470f0c4294e1f8c4a181270dc08f03d133061d18cc09c2312e4238415b807e056a69bc4b11a6d380e3ac8cd89bff116c6664df386ae0b5a6f4c52d18a537961328de4879300e41e44de584de2c4a6e6c013019937260998e1e9b8b2d6c2018b4e9b2736346c9826d1b73097452b4d939b1a2c4c1318a589b1b096c069409787ea025a6bfc4d3007235f6099864705ca1df245dc167117535266a481ec9aeb01940784d6b8a3a154c6834d6983d6) (q (ReplayFast.packedGroup 6 0xa5437786ff0d9607c405b8579020e081c47c822912bd0a1e26684cf052a265c73c89ae84730d742a6854b048e0acc1bb825f048e02cc4268209050508160e98204843b0a3c4b64205823207920f9c1f7135e26b42ea81c9899a132c6ac419983a6079a05cc5d50b35014e02980010456082412f828f183a25aa029c00104be08dc0fa84c90a1e140c371822b041202e4029813d09a6069440d828f11dd014e000825f052a082411580010a9a152c286850f127225b43b082f906ee265c1ae805281732684151896680ab0a5449c4029852a265a007c4b70845000600089510052082400089510052003c17f8975060a260c3e7800112a201544b881f504561b8c248405580022544014800f060a260c4b8897f04de3072029c3131171003e029802912e200044a8854d0a961324496800f00aa0ecc1c4837f12ea0bcc180837713061a7c4bf828107c622f4269897880ab003c4968053005225c400089510a9a152c2648209109e09bc1c1897f07c625e402a82f306020ddc4c184d311ad0156007800112a200a4104884f070624b42a6854b0a1e140c4ba80b912fa08dc47881a502fe01540e488268173014c4b8800112a207d405c819883930ddc17d8982833317744ba892d00022544287850311e206940fe817f06e220aa007c971001e25fc137800112a2198c014400f925a014c014800112a213241f18979001e0bcc18089730b52260a007c00112a200a44b8850d0a1e25d41d9800f05f625cc0cc822912c20cd418988ce833324b44b889750766143c28188f1034a05fc417400f92e225d41d9805309920f8c4bc892d0a1e140c4c1800f09a620b40d281c900a5003e4ba8983000225440bf800f11e1015634f897f0d0e18ec4be4053805200044a8820f0992133c102815712e2240c1368029000225440cc800112a208cc264800112a224b42a6890300520bcc4b9854b06ee0c044c1821d12f2347421b86d50c8e04cc0f9803112e209b416c88f1020e02f436386c30e120ad415c8359062225dc0298767127d014e4b8890311e2041c48b80550136014c3cc84b90251087626985a9110a0dfc448420592e2240c136802905b200044a8854d0a96143c281817d043a24b4018823905e60c041a7897306ee260c0998bd90c8e1b4436986df0d920ad42128359122e25dc1028767034108e6481897104da00a4000819912a10876481800112a200a44b8826d05fe06664ba80758766082442740298002254426484cf0cb2133c266854b0a9a00a41bb82d306ea0c844b88975076624b41748860806f1324267850f0a06348a014c4cf000225442648659099a133c16a8973005225dc1ac892d05c2217a014c4cd099e0b5403a8311043a06644ba832712c2240c4b8800112a208d4119897d11e2041c0148036833325cc00089510a1a143c19d82db066a066411488f0843b25cc00089510a1a143c0e488f1043a25d419a82db045625c41d98238843b00044a8874912fe0c4411a832712fa25842ce837100ae172437e821c847323c4000895112fa0dc446181fd8992142c28184210846116c68e41c992e200044a881f501731ff448b82290532258203ac4cd099e0b544b9800112a201d44788229046625844ba831305b6217203ac4cd099e0b544b9807512c202e40008951044e0666037800112a2143c281897502ca24b40d2817f1005059626484cf0cb102e6000895105b6089c4ba407592e20cc449f403780ae00044a884c9043a1bec35f807507ea100c36a8978801f08dc3e74001800205944964001817225d4000800f122e25c414c822d12c1003e01b800f12fa00040e480b912ea07f4143893f033216bc37a871f050600f43fe8d0503ee0fd411c8960850f044c14142398b4612fa0b2c001007e2fca007c001017208e44ba400192e223c401680b912ea16bc37a871f090625ec000898105362584117897d0b461c52000c8f1090625ec086802d0b5e1bb438086f50e3e1bcc39f86bf0392096c05c897511da1304007897d0b46101424085e30562301403a80010a4617242e385c5122e05944b087451a521e0436b875106461a346db8ec117c235f44b9400f91e2120c4bd810d005a16bc37986bf0992172c143834b03ee003c4b0805700ea0fd42008cf112f10a1e478848312f600b42d786f30d7e1be40e481fd0992142c281897f050e0f1c4bc85b3009232341f08e4902fa03240f5893e890723c424184ab12fa18dc4788483095612a2241c1c903fa120c143873b0c7a25f2241c8f1090625f431b84a992fa02e44ba84a91301120e01685af0de61afc60289170dea1c7c2d18e011302120c25f89608e77072412d81fd12060a1c3198df1130112ae0e481fd06e21e3c14344a9853612a2248c49112c112a611789608903043401685a3080a30142f184a900ea000425585c30b8e1714294842902ca140439d84808f1f13241fa840312f2116475347158b86381a2d7c1c904b62f5c0ff85ab0b460b644c185af12f91b8e2e5834a86e313241b8415b832e056a2d7c4cd09921e3a25fc5c90bc508160cc893e839307244b84201869a08920e4c267109e0ec44bb81c90d5a26020e4c20512fa168c13380b912ea213c1d88977097e080437886d30dd61b7c47681c90b5e1b8c32b830305ee24b44b980370266216c1bf8bd902861d3c1fc87f28dc7) (ReplayFast.packedGroup 6 0xfd471380a90bf207e405984cb0992133c14d825512d20194012822d00a218747534201816e0b6405c805503ca01d40ff86f1075a014c0148001053a0a7c49283b10401087626684cf06c60c8416b4207899a132433542058c7602de16c80b900aa079403a81ff0dea1aec0298205016e087411c85eb040d08e621f84410569087626485b3040e10dc2f783da840f169c26684c91bae184c2f9866b049d02de059828d0166152426485410c8217ac2f789b908e20f6c05b8852840b079405c80b3051a150416c805500ea07fc37986cb00a600a400081f90a92132c26484cf040a24dc4df89bd1c26369449188570152081c02d8025008611cc71189b2840b079405c80b3051a0b6402a807503fe1bd435d86f30d96014c0148001043a0814427421d9c260a8449c42058b4e0ecc1d88205124a25344d0821d135d081626684c90be608e4306869f040a24846588926840b07e426584cf0152081c02d8025008602344a282051349081e11f8245069a0caa100c38d03e70d5c60c407584be02e4029895f00ea00a400080b3051a0a8448981f3069a080426684c900ca30641128581053e255c1b1820683e70c1c11e85d303e5097e05c805312be01d40f2802900020a84489884f07660ec44aa893d12ae08761a683530656081411f40758172079403a895d016615242a0828d0c8208744ad40758172014c4af802900ea0002103c66b061901d603a85d104030a6c4a741e584d202e4014800104e2096c029895f0e0e080205cc26d0412216c0f2834d052e09b4104821101721334264866b04ee1a7c12f89a283cb0a5c1368209041e02e40298029000207e416c84cb099e081c054832b004a016c12182f30602213c42d824f07620dfc15c89ad126e26540f289c085731a7c14d896e849f26fc34f89c2840f014c10382b9044e093c4b682991249093e14d82a11229081e1368209041e084405c8053005200040fc84cd0996133c285850d0a1e140c19d82f7034a020411480250bb6081c2cd884b049e0c4c16b829b132d0bde13682091b7a232215cc9a10542246a14bc2110172014c0148001099a1324285850d013a176c113866b00a600a4000854b0a1a0c2c2e986ae84ef09dc4de429186920d0440c427793821a1c4cf40b981660a4405c8297016e09dc15ac641136109de05980b9016e110413b429784da02cc2a082910a9202e4239820910a50a4601480010bce027213bc641137108e62f984410c1d0806150891280eb07e426684cb00e907ce14f89568173152426485411a3a1b542088470813b07e426684cb0bf216ec2cd40758bf23262029c029000202740298cab016608e2029c05304da027402a8075005200042ff81f901660b6426684cb0402109436386c90dde0eb46fa8955129e175405c81f30b360a341ab85b7071a0c341d885d312ad08062ff81f905b21334265891b122624540ff85d5017207cc378859b051a0d5c1d685b7071a0c341d885d31239014e136809d005200042ff81f901660a6410086e300a60a344918c1d124d080604e829900ea246c05984c90432080411cc631051908061368857069a0d4c11f884b100201bc0b38cbd10b107ce2ea8beb0026080205cc34d08e9027604e8029000202e413b81f3047109de136830103f217fc26584c9099e142c28181f304ee082442b82550532134c00989211a3a1b5452682331a2e1f7213bc299124d07ce1048caa83cb00c413680b30a9213242a0813305ca1c2c36f86b90e2e2f6456c838f02fa134c34f894b1366074c68e86d51c22079205cc26d013a089c014800106020bcc16c896f1256259405c8cab1bfa09f41ab896b05ca1a7c61e40b984da07cc1ab803112de259448a82e5084a1b2c385409d80ea02744cc8029000209b41d8884f03f217fc26684cb042a166c2ea829712cd0276014800100ea08242ff81f9099a132c6558dd112360d8c14c830b12ce16fc05c407584da01d404e425f8766213a11cc2991221081e4958915076600c42128c131c1507ce1048dd0839324cc709891c813b0cec01480010bfe07e4059809d061e0a3402981c90baa08f204ec33b005200042ff81f9060e0c3c6e882bd08ea08f4029c4cd09963582014c0290c72014a02ac033006224a2029c02900a618c449a80b30a82097c12385490512087449b405384be02cc2a0824704720a242a4847110a6081c16c84c900aa027417982fb1a3a02dc4db89bb00a626c205bc43d16e50276018825f013a07cc085843f016e257436386ef03fd07ce26489b71372256c13b8441020e26c420b88f680ab0b64148825f016615041238239051215242388853040e01540f982b505ee216c15c89b90d3e26ea15cc03104be0274085843f016e257436386ef076d0ad64cf843f133907ce2ee82070052188c19d830f047a091402f828703e610fc4d44287865a334a02ac5dd10a6132442b850b0a060bcc17d8d1d083601544288687078626d211cc6310051081e014823904be091c1038631132602cc2a48541132a0a2410ec4711c29081e31c802880ab268c269899a805300a414a821c805308e402a802907620ecc10c825f048e02cc14a89af1342253419682f30506212c18b82930e26249437481d3087220d20f8c5ab040d015611c8055052207c41ab828683e300c412f809d05b20e3438c87170e3a))) (q (ReplayFast.packedGroup 6 0x187406484bb1191244606284bd1c8d105e12d84169207151c6424417882e379247cc16d18fd23de3ab84aa91e307e46b78c0a8f2b14ac0498a450bde301c743477595a2001a342c893000e21122b5c49b0ec2036429c8cf4881706fc6ae41b1836221f206ec3e7093a15ac294816301ba31b420587750d0a1e52030c0610335205e35c846e80cf019c40b48ef931623cc08489048d9327b43648a5c91db32ac6cf48eb9d52322c3118cec880f054420348e18cf232e246fc9e9164a100c59448dd820a042c4e248d78212291a38ac8d70942125c46e42038226080a0c0c17303010ef61de83bf0e29235e46f849511c10b561ab82d48c27045430948d58c923982309c06503a63a22308c0091b99095612d82548af318442bc86128f0f028c13d8d7080bb01743c340cd84b60332467c545187d232e2a28d089193151c69746b588a61ad20cdc19b031a145a11ccc3704721b52462c8af1129094e12d82528c9f339c0f040bd8c9e393a05dc23d0baa397a001c0bb000602f2461c5a71c1923061fa83de81df03e407748bd80ca09da38fc6f50e3e380201ac035021610f461780bc91732274070884081a3096c06848b781be223a1cfc8b710fa0e7c43748b7872a0e6443648b38c02324a457c65d1121214e3018c4a8d1b0f6434647cf981a1f3a0ffc68303fd196633c81670cb11bf610686fc90a301bc044807d031230240b08cca906319e41a0868e905b395c2f587690d5d1c2e1a8852d0e163202415c61d1615034e0698565187120861048a368dc3064c370481b98b230da40cc6390251199e06486668fe71bb463583bb02ee18b413b47d7868220823a3c67906821d1a03dc07b02591f3e6c08374810f078c04344c1898228e2313c0c10c4d1e6675985ce8d37045469f43378d360cda3c7c1131181081e2d88206878f0bec73a402f805e0f1a3c2c5a315250f6629683d88ed318a4312862d0022166a3b3cdbf15e91d862948cce8e8b14a43c2473f86a62d22394c3a71a011b8e29487d68817127420546c79af6352c0808dca80a705c402943fb82920fea346c4b701063552313c4bb186901e628f8078885f189c12686e2810710bc6d683cd096e052404144ab88521ca21e9c68102f20eac1e986c686f30ea434c81b706f229cc56682970496093416182c517ba0de434685eb09551cee1a88332840312ec1004729892a33d21ecc14f07b11c766068cf28e33125c6cb87570ae91c5e0a4816a8e2b122c008470d8a5e232a385ce1b1d491c260478ea48dff18b45f746fd8b0217ac72f42bf829a0afa37cc1791189198e34083ab1c61104662d83a90a2a3222207cbeb1bfa104203cc0e111d601e2189c40f18e9086e3318750835b0abc29483490732059c33c81ad076a0c4c3a387210e461c3c3a586db063e396466c821b0b3e1be417246fb8c5a12d40748dae8df3330c38646ef8c3a190a376c3a90b311ba614b82b30cb1198e38786628dc710c4302467d8cfa0cca0d3c16f034d1b5e2a7855106e5171e31685c68da315142a7846c8d93041c59046c78bd6395c60a8bf08d87185468a460b8196182a35fca071d39016625b80588d73030464f468d8486383c11f468782ce19e41a18d108cd7116c146466386360acc14b465987320c6a1e5cd490795191e3d787c906fe1ed2167c2d3059e22fc3298b988c1307d40fc84bf050a1e8a2f1c8610b9f165c43545cb8942377a23ac47517ba04b22e4c5231951171e07484b5091a319c2a88ae88b8b151c1bb45b78cf2325a27dcb6104c213ea02bc0570b921da22d7c261141116ae28285070bb516a652889cb02fe2a1a23ac3bf08e9149e5458263171913ee5b0825d16d5132e265826104ce2c4a265caf904ba2bda260c3bd077e122400844bf897e130412e826f16c913065b7826516bd12fe13382751ca90c561618314897312246558d5f091512ae2f3859a88eb0ef423a8010895320c4136825d1509124653b825d04de09b454144838036003406a44818b1a1a0c72d4475896a122a239c0150012057221ccde5163d10960748e66882f09443328411815a0762204c5cf18a5055600d800d019900fe0c8803f02a90f6e086810117f90ede5ad8b4f07fe2d521c6c36f1b2a0dd21b8c37115fa0bb456f437185ce0ba456d42dd96022cf416e8b3486b32ccc58b835b16290d2e33c8e58866f0b1432a433185e234f2195c61d19de032425d874305121b543018a90862f1d543a5875317f6147c26a84030d110c4e157839919210c2e12a8d5f04a606ec2aa42f7915e0bdc1cf83a311650bde39488b0857f0d4c56942b98cee13ec67242b58a4e1cd436d8d0b08110a5e1d48b8484ef02a4078427184e2041408689d284e327a40818aa884d32c9c4f9810714bd097e1638654849f159464342398aca32ea10ecd3f00121822102c0091a05080630e80c908e107fe110833683cb002c15f40b78a42197c46a8d3c80eb02dc03a869910fa0e0443041c981be229a05bc89500eb01d405b886a81730a5441940b78d32165c03ac3870d323ada02ac02b1af9014e1a781a480a3074c08d81e8805302e40298029000207e426684cb0a16143405b85f9040a014402a85d3043a176c722830e80ab13342648e650619014610280b705b202e402a81e500ea07fc37986cb00a600a400084c9040207244d789ab1b4a) (q (ReplayFast.packedGroup 6 0xa4203dc07b05210de61bc82908317096c0c5448384b6120a25cc25b09710c2e12d830a8f1f096c3c7432b86560a420aac25b02a9262e12d8e208d37096c34d421d84b60872011c02305211f0e12d87c2831f063c148432f865e0a42383c25b0e0d260e67782909303096c632497f84b6356a4bec25b168125ee12d8bc292f3096c63947678ece0a424bbc25b1abd1d0e3a1829092eb096c6c44973968a0a4203bc077052125c612d8e708ebf096c3af484d909a0a424b7c25b195525b612d8c208ccb096c332496b84b6366a4b4c25b18451fd612d87f492cf096c613496584b63042140c2810521082e10582908427084c148421784b6085a13dc27b052109fe13f82908197032c148427d84fa0a42126c24d0521258612d8be68187030c148420984120a42128c25b04a1185e30b82908c3b1874148462184b6188206ac25b01a9095e12d8256851b0a34148461f8c3e0a42106c20d0521186e30d8290842b0854148428385060a4205fc0bf0521031606282908497092c14840c981920a42275c3991d1d06d60da8024881313ac204495f84de2a8a4adca5904de298a0bfc17f0b53256c136825d139105fe0bf826d04c6257a0bfc5a904ba29e40bf8a4e92bf2e240bf8aec92b7272c1318a08922b09945c54011802224522b8c0110ae124ce0088932927f004449f41bb802206ea274c01109d1093e008824e92af004468640ed802203b21f8c01107e124d6008893491e3004447849558022359a327c0110c9d214600888508f9f00443e7468d80221a32416c01110591c76008871c80f7004403d43d380220f4a35cc0110d711b0e00886c2810f0044043432f80220cba473c01117b923960088ce68e530044394476780221d9a42dc0111479216600888e68d6f004435b48578022239242ac0111d29088e0088222909f004472b484d802239420bdc01102f504d600881348af700442bd484b802230220eec01103b917b600885ec82a700440a94849802231ba41ac01118bd205e0088c0a90030044607459b8022166a012c01100491f7612e89fc8f972ef413c8a8e8f8f004440b47b984ca09bc5c7438b970209bc5b8438587160e1444a47b18022143c031857b183600923d6c989189224ba3d3c4e50acd1e865c8826d15011e6e3da879b0f4d1e7e34081f703f60eac0bc83388f370e1c3e4444b83f207d42258a9505210a1614284bf052106b62a28da080ab00440fc8d6e8033059c1a1805480231f2c00887b906fe1ec2008ca73002207a43cd87b8802300446bc87c7035a1ee400c84150f591e6e00387a0835b29cc0f5879f06ae1e6c51d87b9035a1eb2248c3ff14690a26248828905211e9616d82e3167d1e8e13d836e8d7f0e7441b428b8516299c14844158a421afc3c642918522213c20a839d1069105642782910fba0e64425429190b2216c42a884d109e10541488835035e102c1c3884b139e2122148c4150f460674611880105221e94647878c90ab255442747a58f46308c14b884b0566059c7174415882a1e9442581e90fbb213c3d189568f4b10540f48859082a1e9442b8be10eba1c9c3ee884f0eff0d043bf4415909e105442d862d000e20d41dd8d0e882b21543ee8859082a20d428c839d109d105642c88550fba037c3d1884f082a0d044258957984621344aac37f10b510563ee8a4d0f46127c20a83b507320e544258c2310990ad60398c45094a0ad23d2c95503d6216c0b6884f0f461e941bf884d07522b3434c86ed062a02a41f849559092213c1c3885a882b1c84392873918a237ea206c40d082a145a39dc68102e21cea2b8c1f91b0110e62b8825d08710ef60918119077a2f724a8c95104ce09d4595495195f209bc582494f84c62e2a4a6ca5904ce294a4a2c0a91abe30442aa47d394d21f4c25f481b85f6206a204cc6508111bbe25d86ee92671ac45dd869f065e2eda0c1c55d03060ba4499494395de0b9c17482db15cd036e06d80df1085248650f82df14012456106820b044523866e18e8a8b23164448a455f8abe2384675485390a6096236bc6d712420dba0ddc1bb127f30342bd802506e60b343e741a78102069a49cc30f026e0c22476c7550e9621b440385210cf223b21dfc6790eaa35b41df48ed91da2f8a49bc55b1b15245e2c1820d122d19ae0058213018a329a1c6c4590cd506ee0dd801b071919463288e84803f007c009800b003624d20c2c33102ce06146318c8285a70b4c5754935814a34aa499c52302c61af422141838a46058c0c1844290370be440d84ee925b19a46d8492188d6360c23649158b06162c48a457d9c9e1aba274c32f07b224821f8c52d0aee0afc6e743d784ee0d44626424f849e0fc465143a5874a0292069c16d074a0d3c15e82c10af9020e71e852f096e15941e684e9010611b41eb8e3901a524ae0b681e317fd24a60fd8c9a924b279c14a89f89247180c2aa4921841a166a1c6c24b0719093e264824e8fe71fcc566491d84120c3233ec11903d50b06160867c9237160c10a89178c3638ca48acc5f17e217fc2fa828491db195c1df48e18cae04f418748c3877623b456643bf8eaa1d2c1a189431941020e1df8082903b0ef46d9469d8686238219ec81d067910be2ce8e0084d709ac46143d98d3a10ba041c3d901051c662ad8718856b0ad43aa40559b6e33dc5f080549227) (ReplayFast.packedGroup 6 0x2abc08089f2800b03cc00283d101fe2752235c20b0519118e2318bb68403275c0828a1281e703cc100446988d209bc13a89fe88d328741338a0288c709d45b5445588aa09b44a64455929a09cc57c4451865e166c2f5864288332a7c1378a8c881302a44ba866487e7027c032802487b715ec1bb43d187a20f6c00243d187b6237210dc3a9118505861d4869902c2204c29088090436341c1dd88051bba046440a878d016e1d54401874b106217741c489928437204c40a821b100a1be41c38802843718a4311816101ca036434c879d016e2b3414b880312de0b14161871908120cbc305880c82c30ea46458c89100a058433c8809102620541a0878d0732086a1dec96f02550ce652f827316010b1e07a87510dce1cf473984f319b5096e4248eac84a720d4357403587fe168401a41038c62341a07fc10501fe272a079c10301e508065fe810d11ad076e6c78bd683a31a0419c418b8326079a07ecb2714be03f4557417f83d2001a0acc149004903ee1d486a7124503ce1ed8bfd01f62a32058c0b1175a09745cb40b184de245203bc961112500864568811112500360fa84bb001a008430e8913019201dc09480b1046e193c35686ee816312ec0fa80130036030431387c7025215940ac4077808e01040944021801a0084208814a80430084060862504aa2b340a54021801a12ec094802100ee02c4079815981261b52058c75f0c62104203bc9770992159423886150ebe1a641854021897607d4006812b03c604a4020828912e208cc114807d0cc600840e780b1004a056403b845102fe054c3ea8cd482ff2b3412981d10951056656685570aca094c254841908aa15cc476837d118901de35383d0804301f45f48817077a072c058400d81c600342a28547004218740c5807703a60dd40a5407781c6008430e818b001a11a42dd8565097607d4471812f008208cc473821704a601dc25440bd8bb6166a03bcbdb08c50086006856500ee03940ac80bd0a86150407480e303ea084410788e5004a31ac4cf846d0cca0a24562878f08ca008457d853112aa31d41f985cd0485056608a80f305121b544b78058817b01dc006854709762604237897f0b6a076c3214077801a159407180e503ea260c064804f0b821b54012820900b201dc0f1815919aa07d43b48625059a324c144400d81c6039425d81f5017a0034012804f0f8d00360fa80bd097605fc32185e70b6a080411b80e301ca003410b80c90cce074c235420181ca038c05e8209041e07d401281b3099e25141048289022a10e20bfc0bd01c6039425d81f502fe08041048211041e25bc0128289133e1e3c240859b109220d4163825b0ca912062f38e8c840318a405e82010aa2076c106820b03ea12ec07180e501921ab4235c93f12e5076e07284bb03ea260423787c7022a05cc35681da840312ec100898108d505fe07180e50bfa17ec1e8414b933a21f41c18894817b02f4283861d0976052c3a489710082269409781d30c621aba0a5c63b01c603940fa820f004a096c05e817f08ce045457d846d029613c4298414b829614c2236c1471a4905fe25d817f03c6238a0bfc0e301ca07d4107802504b618740c584a9017a05fc2958acd03a32674462417f817a07d407180e5041e009412d899f0c3a062c2dd81d1045214c40a98acd02fe2674404445591260c161c488ac84b70c141e38cd483a3038c07280250a0e141430a81d102a63354163859b0c52176a0e8c5070a0a12ec257854f0c62176c12f86c2817b038c30e818b0b76039425d81f5017a0f442a8845508a2096c0e880410466239c0478119042e094c254851d08c7106423188ab115a205443d83bf17c1118e1c488ae84a70c1429b8cd483a3039431d81f5017a038c129861d0c2a095407484bb08c60f442a4855108aa0742231c1f5017a038c129861d0c2a095407484bb0a82151c23481d1825e078c0e881d306ea118c012820f08da175c121848106a911b636183f30cf6145a231c61d0b7607d40068217133e090c2eb822505821b0a1e8ce2b03ea009435c846c84a712ec57d85ef148a0f4423184510a16366205ec5bb03ea02f452283eb106902f625d89a50a9e07d4129862f046e179c21280bd11ca0304071812884a712ec4d2854f03ea2684289851511ca0304071812917f208a412989a98c62176a129c61d0b76154c2a785450c2a07d442c8252934318742dd854f03ea268405e86310849268625d89a50aa6152c2eb89a101c61a9c0f049a58a9e1514023846d809e11b24d0c5530a9e15140fa8217004a267c12189a10daa12bc6ea878f03b126860fa8153103633524cfc2ff05e6335205ec6c307e602f24cec38906fa22223d1c12b1c2e04a2204c3a91269096e12d840885231e8c148494584b62512008c011052115c62b882908ddf1bbc148493392660a423e9c25b0fa5266e6018290927f24fc14841bb83760a4248bc91705211bf637e82908cd719ac14849999b0e0a422c8c591052113a6274829092af255c148460b8c160a42100c20105210e361c68290803f007c1484935926a0a4248ec91d0521244648882909237246c14848c384b6230a489c91305211e563ca8290932f096c61d499584b633a2308c25b0c211b6612d86d887b30f64148482190420a424c9ce8705211f3e3e782908ccf199c148482b9056))))) (q (q (q (ReplayFast.packedGroup 6 0xe243fc88d9093e236a120c30909ed07f65ba84a50a6505961c38828813b1d24136827312a502162e6804b8bfe17d414240398fc60dfc3f24031870221f2014c3490a420e6400c400f81020092000c001001e08cc11a822703fa00e4018400f841200a400084c91a3a15242a08981046a08cc0254001801e00a402784c91a3a07d42a484cf0a8202740b280010bde090c209808508e2028c0124165813a003c01484c91a3a07d40b285ef048505962a484cf0a82104c042895708e102760078029099234742a4854107c6266c01cc0290a161434000803913520272007c4c9005234742858503045608a4007404b83fa266a01cc029000217a404e40018992000427983e30fa900a60b28029041100c601c890d04de2412014c50d0a0600a42f7850b0836108401887d50002012c2678e7f045201543ee803905ca027201cc26d04f22632018c0290f9e142c28185ef0842106c5c9811f0482364a014c1650a9a152c285850d0a1e140c01882fb060200a401c842118020a8c2f2800106ee261c4c2822b170e0d7419a87d7104d0a8e26985030a1600e420e84210052241413c863d131900e601480390a16143428182370452106c4b18633131e176c04e82a3000100e601484d3131a13cc13c85e5120900a60b28039000200a415e84f104110af612e82808053152c2a6816500620bec01c8377000200a4180890712120d741d9887c80730af40b280290a16143428185e50072243404e8237083608a4172c6330bb500e601c8164857b0594014850b0a06108420e86710bca18f4486803984de0822018c03900621794000899102ca0974140821503ea142c28182bd007200c42f28001132207d43fe87de807300c43e783f50e561eb44978989079200e439986c105ca363407c86670126045c479836112310b96264828105ca2632395c0310bca19c6000825d09a517963e78d1289a708240b242bd8842179420e403182ca0fd42858503057a108420e86710e5600c431e84d2806313240148891006222141be82088e57243c014899089a7132448682e58d3e22aa15ec16507ea0af43d684d30052243a15ec4c911220af4442837f11550af62648891006200a41d98233121100c61ab84c911220b644828991125e26241e480310e561cbc36f86d305ca05144c282f3057a261c19f887689a71eb401484d28ce305943fb84d30ce205923fbc90f0ce300a43d644d391fa134c4854165899a13240b285bf0ce105960b287f70466200c27b47f78a06142c3fb4803900624ec17489a290070bac17889308bcb18dc2f28cfc8fef17bc21047df8526249a3eec90512020a6447d47d584c6097448247cf896e199e2858503083a08dc20d426184c21e1c000825d1281098633382610f9d199e33387871bca252a3e7cd8300011e8613187a08a4f09b429346878d0e253a3e3c52704ba29f2128c25115011e763438a888e93241413388fe8e7b09cc5b5470986d224e409b8aeb09ed1b9e1338a6a8ac7158c45646e59b0a13da28ec51d04ce1b92186c30d15e213da372c7dd13fd1a0e3418bdf0bb51afe208870715991ae61c187f68d1f0a9c34e468784da097453d467d82a239b21b4c30f06d213da333c94b04ea24f2332cd9d01da077232ac6af1a7625e224ccbe509322392328c97b0aa90986130893c8c4f25dc1b380d68b9f17e42dd862084a3097454740d792ee25e406b82508b2f10e42cb826d04ce097457b874914ad165e589826304c229643a48af8819b03e4066453d82f6329401244f780f22182242c497197d00660b383b50e8e1c8439187250e1e1d2c36d8c5106361a3c760859f003111ee2918e03103d0ebe0518254815f02bc6d58284835703e46c6417f8852125c1ce80e1058e071c27b84fd08f501e61d7807902fe20da03cc3af106e06ac43184850b2e219c434849b00f2377c29e88e90ea1165e1d7883710d206bc42e8d790b9d12160d58863075e20dc03a80d901c2219c749862d0dca319c434842710ca14440d7855b0b961abc42e886b0ea20e9c242885e83570ebc41b81ab01b2038437f886683570ebc41b8597100621a40d7885d0a5e024435f886b0f1a1d4407a8823038a2bec1a88709148a17bc42f81ab0fa209141f583a70d6226042e085568b2f0ebc41b817d08150fde1f2848e875f21ac2cb83af07ee217433c886b10d2189c0ce829710060d541598167103e1d443aa870f0e961b6c18e82190d0d189e3ef82af10d20ebc42e886b0c171e3451f84ea8bf70ea46cf43af875617ec43380751a0e18e4318886b10d20ebc3ef81790f360e242f1801f18d6322c14b811501ca0b24146820b00490ebe24f8a7101be0abc5db875117521a7c39c83af05723af22fec00d06fa1d0a2fdc0750c5a341a2ebcc8b0cfa28ea2e6cddb050917163cf8968807700ec46343f383ee0fca1ecc61707b10c9619286508b5f24a43cd439b87361e6a2d0c1fb0c9a166a2c9c0470502119c06a4557814a1f3a146ca69051914de10c85368a8b2a5414145438a8a171229bc06f132512fe2c481f50b26188425f453182de0fc228ec5af13fd13ce00084f184ba09944c644af819611aa254c2c305920d52240c9830daa1d0a1e8c00d0e8509c6138895304de2572138c26704ea263207fc05b00a903f607e80ff1482042c55440ff820a2de2079c271164e) (q (ReplayFast.packedGroup 6 0x63c27b42138fde0abc56686ed01520ea405286990a2a1a045f2887903d60e643a3865f0cba13dc454831507e10586076811111260ea4052869902c214540bb817318b618c41c48387109a24d427b82130519058644983a9014a2b346448be50236058469d867b0cfe0e24126845082c30ea46448be50232046c08a88930df622940528297159a01e431486310c6a152c146800d078e30dc4508491092a0e641d8893310f1044644380ed8516058403c851f07522b3437680d9015203b43f286730eaa1d2c08888610e8221bc3408a3b1af20f5c0f541118eba1b3c3aa874b094a0ea405281b70d32147c37c831510de31ec33c8dc1101205b466383f11122231434483170bba0444156882082c3157403c828b033a0aa46f181610ea21d543a586db01da1ce41f3849b0ad20afc311853f0cea14e406c86e3191621ba15fc7390ad23aa4208856b10dd0aa61d486fb01da223a145c87d01db0a2c33f842101da0e1c27b837f057e1abc2a782a90072034c43681791ad607ac1a781fe85530dfc2c08647070e13dc1c480790a4a19ac1958425109622041ef88830c16078c2e588070ea21d541a487390db612ac2f3885105420aa438442bf86fe01e421080ed051616041c384f7071215741c883ab10da19e41a080d3007219ac195888107be12842e586cd0b6e3af43a88755110a177432b870f0e961b6c6a788070d3a1d1410c85aa851701e421080ed0c8e0e1c27b838906fe157415f8391075621b41458679068200e4335832b123622041ef84a10b961b342db8ebd0ea21d5444285dd0cae1c3c36d8d4f0a6e201a15fc079084203b4323838709ee0e241bf855d057e220c6f187510eba1ce4393860b051600e4335832b1096246c44081e3106a12ac4038d070542311c43642bf81da191c1c384f707120dfc14580390cd603a425a881c8517034c4368d07122e20d2076c38709ee0e2434c83a9159a0a5c0528d3b0776093418a8411058a141c28a867f10920cbc14582150dd203b415f81ea88430e241bf86230c5218b430583a9014a0a2e1c384f707122b3414b82c50ae208541d486f90d3206dc63d831504960cbc21086e901e20a2c0048499031e07aa374c0e5109a0a32210c3a9036e1bb46cf84210519182e2ae80791106126c1f38de30ea21ce468c86751102037c195803880f301e443f888b06fe226a03cc0791115034e157860a80f32264069889b070e23443ba8079139e21c2069c0d310e20e6434c883f036e0ea463d867906820a5c15988990dd20674405802902ce0aac18d87130e1e0de436e878106aa3442374c0d310e222643f382af09d61c94628878d1135034e6bc80d3113514de34e853719ed034e44c883f01a6202c1a4881f0ea21c3c397887106fe19e40b386e910fd1cbe1bf887f0df21cba069c89901a6225c3a488710a5a105405b865700f205446a78c59186e0d4c18747498a5a13240b6868118ea198c1a7872f8e5e13da069c89909a219741bf887f1cd6105409e887101a61cf61c384f68e6700f4020828c8ca7194c325830c8a3b13ec5b184050a390a8e6e982a28e5f222c1c3889a877b0a34144812f046e0ef20b7c16f18491cae0e78d1a8e132eac50a8403174d1b160f484f28d83079c27946b98a06287220cc6b904f2106235ccbb704da2a7a132cacb04ca2b1a014c67900511ace2a2846105090c9e193832d05791a1e66b889084ef016c1018277051119c62a78d068517080c02d82770515199e34c88b2866705ec19946118be61842330c5eb109e0dda328c3a90c9d18462d38c290ac1003e253800e8bff02a40eb836710a5139e1fa84e68bd316c42d045e58b0609522f1c0590bde39046198b39028e1aca2edc1eb0fca1fcc2cbc0070fb514360f587f1000e1f6c3f9837f0fc5118e1bd84f685cb0b94133826d14d902f6114850d01790986090895084af178c3cc8586842f011c10b8583075e165a10ec16f00ba06920f0c1e912a1055614680a30db20c340aa836904ae36344c5897712ca0dac0f0845f095a08742cc81e904c215520f0c28d014609542c786d9061a262c1b587f502aa0da412b8611132a190c41685150a22390c231835303c20c860f3895084832bac12042d78fea190a12bc32106c60b5c2c78256888328ac5128441139913d624b84f51b1516d63ab85ca8b2b239471f41db8066076a2c3c031112915e62838d388a9725bc40c4491892228cc5e7840317a512462488a31080a2f42248c401092112fe0fc84be8a83259c32845338a4e1ea413c85948a4f1ef42c3450f84da2742281c26f04f2272a131cb8f04c62a32128c7a104a113ce279826d04c62c4a279cdb914b113c62788b2b04da298a278c27912b5134e17c866087171a1c3ce4275978209d41c543bd877a190a25cc1590a5a069a02bc6b110ad00ae015805688d710ec44f446392ee12e413b40bd8a16133405e4421822a02fc062864e883b10cc01243c9879215e220dc3510d8906c60d8883c82b3053c0ac43e38b4a110430783c99862000a1c2c0470b6a085a0e8c3ab03a10dde42486ae868f0d141a3880883a305e40e84361818a11aa19acbf118f50c261c284f6860f02b460f42f787222fc417b42fb88c609bc1338b7c85cb1cf454642d38a4e1f1a15ec943060e13da151c70905a613da0fec2a303fa1ae43fd42a386fa) (ReplayFast.packedGroup 6 0x29c0f181030a421bec25e83f500320e7c1bf8159114e05ac2fe88a282d715a42ad8497085239cc4d3835e82b314841bf88a710f6205433c816706361c4c6288be11ce622ac2ef88a28033040c29080f910da201c00c82b3111204d60b386790f1a105423d87510eaa196c387874b0db60c74418802b03110066081886d0cf2201c290839f00320aac444841508f602dc32b813d123a13da053c0a7016307ec0fc80a506b21eba056c7b5014f212c488821b0295028618e859f005502761ab85cc80db190c4b7828880cf17e412a87070016006c2604059829215940ac895718690036006860908ce112a006c00d0aa615442a6854700da1854312860501ae01b430a862500b201e400685530aa21814056858f0b0615342a381b706d60d9c0dc88570d5e149428a809d13021b541f881e709e2116c3c38643081608d4423884518aa1e3403383bf1161027614681e10092239c1f0809d0cda15dc190409d84820c340c5895080db00342a9854d0a8e01b430c85c106160a12036c00d014e0274024846701420a144c0806d0ed21ab40588135073e0b141b74135869a05ec160406d801a029c04e8467050a2604050845b009221242a9864300b21abc11b822b0bce1b542cd866907721e4c12f881b004a1414284836500d9029e2a9854d0a8e0c2a04ec849001a154c144854508b218ec318804f0d5e02740b5824303aa1b1436087a300ca029c09a83191a3e20920eac6bf029505ae2a6816b00e20754206416b8d8a023c360409d93021164006854705fe08cc11382f30602317436185ab02d6315c36a400d84e200342dc86310c76112c04e898103fa20d434c86a705ae0e2c11c834d073d08e61c5823904521a0c1cf42398716090c110839e813b09c4006809d05ae2a520fec001188505ae2d586f6801b09c41878001001a115c22685550c720a2435386a30ca9003618789810002013c0fa8271119e07f400683bd0512079c3d1808f0152178c36a856509da05442bb8541078e05ac3d841fd84e20c3c4c080010b8207d418b85ef0bce106436a82390aca07f4496871c862f09c44678643061e26042e081f502961aa4356876906e6193419b430f84e20a3204ec28d013a310a16bc6990ebd09c6233845b04e217042d982d7050909c6233827108b60c3c30485e710690c3e352864284e3119c35a82710003132400086d485930b2458382f115b50b2617782ed15c9085e4a8821709e10afe048807884ef08241a6830e83af14740e9c41f00f106463408179196d025604a807882c31bfc03840ed893635da041c3d5010501ee1bf887a80e303b403884f700f6026e1c0889480f701c427b837b01d901c60ff80ed06ae01e40a580210c8e08242b4851f03221d0c0388391122e19ac1ef807b0136074c0b0837f09fe21ec40a88a30b9619e40b380190942156c3a88755192e15bc387874b0db6100c34e87610532247a0b0c1ff01da0d5c0a58647032201c403d839104121d0c0108079112a21bc404888d0aba128466487510eaa1c3c3a586db0d3a328465a8cf6813703b41ab80210322171c0ff80710296191c03d82090e86245c33583df072201e428f86a7013603640eb80e301ca02bc01284cf0aaa159c0a98cd50566058444a8277111a223c47b8de082c30dfc43d88151146229c1098c8f1ce5026e1ab814b0e8600843238181013602fc47384750926190411f821902c20dfc43d88a3114e146c5bb82a10553274c55684031561058644a886f10123784647869c813739a4146408791c2266203dc20906a6023c0f182451d1611b4320807a80e303b41ab814b041206443a180f90c8e07fc03c86fb00e2021c0f1873f109501c603883570042147c0a582090206026c1bf887b102a228c45383bf1ce501c61ab80210a3e15a40a5820905b20cec1a9809b06fe21ec40a88a3114e19e40b38e730942156c49b83e70ade1d443aa85b70dc601c436d85e109861314263877d19b1026e28f889510de0584404888d111e157433c8de102ce10a449b83e70ea21d4c638869f0cb61ce439b844919b602cc04d828d03b618fc4ac419181da0d5c01081ff00f206441a982c906ae00841bf850d10f6370440a419181da0d5c154802100f2147c0a5820903fe0c5c15f837f18aa21ec3f88393068212946228bc70eaa19043a5869103210c5e0f58c55059321bc3f28dc110110aa615482bf8fca03b41ab802100f2225433987550e961d4c3c8855d0d2607fc437814b122e147c10486791b8220241a982bf0b9a181c30e863b0d4237b432b8d4f11890afe2c5858f1cbe305c15142a9872201e40768357004207fc1bf887b1ac61fc2145c209048909de38a888c820713fc0814191848a06441b441ff81da0eac3cf817906ae052c12b834d03fe082448d82c10b22166a0cec3ab02f20d34104824505820f4a0b0c4a509361f9437d888e82230d5c48b834d03fe20d2081c86f06862022076c10301da22b2081c11102c22b341d4807901da040c3f88599188a1d7439387f303d61dfc43d8d7906a222f433141038222058414b82b3159a0ea434c80ed00f2067437d8815114e126c6ef87510e1e084c43d8c8b0b8a0b2408180e506c20152109c3490cb10586076888882232254076c11102c203b444980790dda2b34292821318b625f43f9862d0c6207ac45e838704ee))) (q (ReplayFast.packedGroup 6 0x4a6094803884e327e40838a6484c7098c136825d14fd04264f48269021229620ebcd8303ad099e38384f284c3283c1ff8405141908665ce8b9b080228420dac41f00f2086413081b5143109861ff8405142d086620f821900f1072e13086e7151506260e5818884332ed450d8401176107fe1338afe83e32c0c1338b2883932c041338b26831307340e78816830f2234251889282e31f2c136895e82231ae4281850e8107020c136827917650246689843880570bec689802a81072a2c1378a9a80571ee45cf401980562254041887b0122211c0388019007222b4088881502e2228c2f781870fe622220c3cc690eaa148c1c9837d0cf206220b8c091108e01c44568111102a148c041887b112a006401c8771114e127c15d875d0e4e1dfa088c02b0122211c038889502da32cc444837b17fe13da048c8ad010621ec0d78894810700ac44a8083108e061c041884701222252087c1ff00e1020e0158a3b02f235ac3188625081e10e411c8256805700ac44a81f1108e01c429788ad03c600e4041887b03fe229c24f8df90ea21d7439c86cf0222188c0e482af03de365c23f810f00de228c1f280b3096e23bc3ec4111805607c4423808310f622543e483ab02e23aa4683888900ea0df408841ff8c5a19c43b541f1912a02440df81e9112a00ac041887b139e13dc1a28ea9074e1a641ce86810f9222b46bc86310c52229c0bf88a304e207c4155801f095e0d44626820d127d07c61a88ba0810722b4015889501060abc0f84083805622543e481ff01f207a403884eb0e4a31445f08c691156020c45141ff912a00ac0f8c03903c606bc423402b8056079c00c81ea8313059c19f86db0e22062466c831b063e01bc17082190353264c27b402b8056079c0f585c5191603a445380d9115a3aa4311871907a2228a0bac20904ad00ae0f381eb111222543e481ff00560df43cc8629075605e448d8769106a18c4160876506020212015c4bd072a0eac5f88ce10d2a1a5c3338075022a04642f6837d03e20a0c0fe86ef0cd600ac68e4091911222b40d48039035e102c43d8091114e0df407088890f92208c07a82c70ea2228c5f0861d06561a344554091881622b4444809102ea01e406c882301ea0df43a8832b0b96228a0bac8890f923a4c2a8843306fa095c335817510a906a645683970a3206a4453881517da1d44622870d00f103760b1817d081600e451080dd0692223a138c28d16ce0322130c26d04e62da212ac9fb156e2cba11cc2090b990856297807883e3085430d82848333029449f4155964e2d5c14a8b1a81ab0a3414280d508d2028c138899681ab0a1414680a302aa01243e981f101a905560cc828502aa0a1414680a30bca06640a58db104ea182442b80190642353c4628389115a211c0d7887a833308e412a819905720a34200826105f50666142828d0146363436c856503310956142828d014639ec12a42b995f601e2138c11d12a108e6726826f0471097e14283af051908e6726826716f5088e20f807913b610141ff89d883fb12440e941fb801a1b42046c49b092e01e4446800d083d003e046800e83e300343a141e1880609420eac293052a27720dacbaf08062ed20ccce6d03d625420c5c4b700f103f609580fd0071049609286c7007100be2d2843b0e5a00ba0b5c16d02d50616009809f02d505ee25e807882d706040da415985de07c2093c20906a902b6619807881570fa403c40a7801a187201cc7e5007207a42cb4039814e00e43f840a78fca1fbc03885db0dda03643f880ab014e1fb432e84150fc2273c39e40a78f2e020c05387e881571c343f540a78f1a1d4439c870f052e0acc1d486990fca125c2148d9719b60ae447584fd0fc20d0418e82a50635026e126824b044502463168d3707d21524741840a81170544029407b897a20f43da88950f1a102c3a9875502e202440418bfb0e962314448877309aa04f41e08c9d083e0cec0934077892e398a00cc07100320ea403b887d00f600641d4802080f72bec03b80190752148404d84f7125601ec335891b04121e543a18c2a80f72bec1e08093097a022c0068199111a1bfc094855b111e02cc73984971cfa1d4a03bc019075201dc03d886c80ef00641d48077014e246c33586ad0bde2bec3ca882b1855029e1d4808b03c60df44438807055600a203bc0770031022e4b5800d15f501de1d48798803300640538305015601dc443866b08c501de00c8879014e02ac04584bd060a0314094839900ee07340f188130a520d0433c8699052e31ec1598379042613dc3878781030902ae00c80a7060a1f1403b81e3102614a443c834101561a645668297036e007c159864f18f6039402a839904260de409b84a90e1e13dc5798781066102ae00c802080ef1f144258911043601da053c019112500ae29584c9097a15e420f84230dee313c2898835102e1abc07181cd01561da401284e104bd006637d84bd07ea03e400c888f10de02b40f18809020619e40b388950aba1e346b287590ea21d54448870f0e961b6c2958be3194233dc45d865b00560c7405382b318f9029e404886f020621f41cf81670cf214843c68d650ea2224438785df063605ac4464019814e078c00c8699036e31ec0ac80190d3206dc63d838906f21cf20acc87b102a00a415585ef01260de41aa82428033) (q (ReplayFast.packedGroup 6 0x2ec4f9856109ee00b437586f119ba1b7c36983ad03da0ec41d9835716862cf41c783630d3e2cd45ac830315c604cc0a0874f028613441fc8e7700f5051e593809104fe2d5413d805d01462c9c5808437012202ec2b086f50d7609ac5ab80c90c6a18b41018ea301e102ee16c82ef05be0bb41738b59166a2b8c59e841b05f9017605181f9128e2c9c07980bb012200f416c827b16020bbc16f82ed05ce2d6459a8ae3167a04dc192802502b6137c02e40bb81462abc0fc8d8316aa2c9c079809105320a8414e873304f62c3c5ab8b43160208b402f8231050e021405d8561004a2cd41ab831104921baa098c097026202a407e413182fa0ce45808a5f03f2009409881c915c6065c09b814705ba13da0e4c03305da1cc2021c1ab1602297c04885b9008618746ec88c11be22d4a0d5c2690071041601c809301122302048c091039206ac0f884f308ce07ec049878f04ba2c6c0828aa683f70bcc0e941f19b061c1c07e41ab839213c421c80a312da034617986428123072406881ab012213c20d5c1c901a20c7427982f30356024c0798361013e164a068c4cb08aa254405185f90c420bcc2dc81d7007a034404941c983e207240ff84cb12a217e431085eb03f507fe0f881c903fe13c410b8267008e084446041ff83e2072418e85bb09e6011c460825d16320ffc2008b1d046e279a0e4c1c904de09745aa831d163507c60f8826f04ba09b45aa8b1b1b06297a0f8c1f103fe0034133c26f076e2d3c11b840113ed07fe0ff826701f907fe233863b04ba07fc6c18b1883ff0ffc6c18b1c83e311544a884670c7607c20fdc5b903e307c41ff81fe83db014c5808b5506f60dfc2d385610dea1aec30685f10b99071e5808b4b0c7618c40f685ad16a61c7c5ab41bf9d52014a0d0c9c713d200e408589f28213042401c419d8146033a079c0f30259054631d8950814f062c32180a703a50536055830b18c103e646781fb0c39037e0558824811706fc05582ff091203642a782f7038d01ee179836080e31a0429e405384ae21f40d0886d069a014c4438523069200642ae8ec10eaa1d2c36d80710cae01ec03785c9027a0e2413b407b80a621f40be877510760684436814b033901c61a48cff0d1622d42ee806f02960a2a029c887100e21f4029807101f220ea038c05310fa00642ae81a110da01c40a5807b042a043c44180df01da188c683819d00e901ee00c807b110a21f40d0886d00e2006426c8ea480f721f40d0886d00e2022c75c407180a601bc0a6807b10fa054444284c90a5a01c400c88830f1a127c3ae86cf15ad05465f0875d0d9e014c43e806f02a2220c24f8ad682a301ec087814c80f70d2c09e807b110a054412b407b80f61dba1a5c14d1076014c0f4806f0e1622145f0875d0d9e0d2c4698215094a136c43e434b97c21d74393885f10fa0d143bc414d829a21b217fc0ab05fe123a0a6c1a110f9014e43e81a110da0dac1a7808f02960a2c1b58053029a051c43e81a110da023c0a587af031e082410f834b06b1014e047887d034221b41b5808b110a0d3c0a5888700a608545f0875317f6082412283590abe0324440436b90fa217c1b2c38700310d860bd81d286b3023c0a58999051a18f4094408b8a5a022a1a5c0bf0049068644381a101a600620d0c359100e0064443834b110a15640d783410cf220ec6c8877b03c605b409e8789034231446f1888306bf03a40b0435980320d2c4428d65110d068610a82bf03410d2e0a588870032095c1a58807103e11ec3a8813d0e1e105432b891d0566084a1a5c8870032095c1a588d110750d2e0f1834386a623e219fc7510eaa1c3c3a5869d172a0d2a0f5c0ab091503e60f48006812f03e404b40d181f20342078c0f901e107a607c81e8825f03e40f54039825e00e2095c12b007104b6096803885ff0bfc01c417b82f600e2049c093007101fe03f8038857f0afc01c40c9819200e2063c0c700710cde25d8038865712d401c4117822e00e208dc11b007104860908038822b045401c4123824600e208fc11f00710226044803880fb01f401c4113822600e2072c0e50071039e073803881d303a401c40e381c600e205fc0bf0071031606280388183030401c411d823a00e20f1c1e30071046608c803881370d8c04d402b80561062190c9db03a5019e0fc806684b706dc32840a5814a096a0c2c00b0309088e2ee8222863f156c242431d8b9e09f218dceb30b0d0c662ad8562862f0fd41f0430f87ea0f7203cc42300f10c2e2588078860b104c03c4301879a01e217fc4b300f10bce2f780788127024c03c42d7879e01e203fc07f00f10b16295807885830fb403c42bb87d601e215cc79b0b350a0e0fa84e884f331f436b4275903e148c0b3833f0d790646161854280e30644038425f8b22173210ec0150a61023e0478038829f054429684c906a61bf4104862d07b22124496821d0b3635cc1f7808f001e053c7448bf6829f0824007824b0a8901ee32e8018806313dc00c803100321e343a98bfb09ee197c2ae8075037e09d43408d791d52188c31a8631029e097c18482e9111e13d44f0888d007201ec240425f8ee622420a7cea90c4a0e9c34080750f36132429683fb0e760b2c3b4870b029e09e412f893502de017411f42798612083213ac01909ee09ce05b886e84e309c45964005800a) (ReplayFast.packedGroup 6 0x82400c84f7070e0522092c16d024a07a40bd41498412006427b85c1009e230404a813303ea224c1c080b700a621bc1a88ea506521ac40a482f30485052610f82210af615c4400832d0aad0156342838704e5009e10484f70b82013c1e0806f012a230400c8055004e05242ae83c5070e12b44474149870e224a013c08f012a1a14252802680ab1704027809511820c5c0408233026607d40b6816b034605244ab80550c3a0a220e3c3a900a506e614b805283570dfc00c41a186fe223a0c6c717004905f613d8dfd000905ce14480a9000905961d3805282bb028c066410b86ae39ec12c403b8076042c3208a26821700ec31d803b0c6a28b450980330216273410089ed02ba184c14f8a2282bb08ec01d8635145a28ac509826f0066042c0ae89cc807700ec0b98a130066289c4f6810b139a08040b28a2b0c8609141378049013e09ec2e08a0b051e28142ea80650c260664104817d00a505ce5138a29144a0ffc0e94165848a00cc509803b144e042c4e68201013e0a042c9825d031a05660b281d2807718fc5098033055e284c5148a2b04de0914104820d041618e451687b70f66056401d88c1111a11040aec27b052a282a01dc5f30b86167413784370c1e00643b6869f007505663d987b7145628b42f985c3142609bc104859d090e10bc34f8763007728bc2bf86451cc100ce019824300662814509863502b100ce019822b034205cc4e6803b00061b2c381815d141600cc13e8a2b0792284c145873d056100ee0ae8a0b034200cc13e8a2b02e6273421b843f0882289c2e0804f118205ea019c173139a0684146861d035600cc15e824100760ca43798a250d96000c21e8a270c7a09120d5c173051a284c502863102b30a6c516403382ba282c0b9828d0bf2280450981a10ba6288c1d887cd02e6273401981a10f0a05645148a2f0ba217a201dca011242090401d8329144905ce0d0815d141609fc51580190d3e09ec12285dd145e1a2c3c48c510b6208ec2e880c903f220d40b9824d0f1a00820b9c69f0bba28bc345878317f6190451385b1109205cc2cd85a109ee0af41dc813d06521dcc2358a24834306ac0d089cc835709b450941a182ba282c0c6ca1304de360c515415d82ba0974509417d86ae0d6c1ae8a23119a287a0aec17d0c6a09140ae8a2f034206ac4ef82f1031906ae17c84f70cbe00620d0c15d145e05f431a8a1f05c6063614584f682bb091c0be8635048a07d447a85bf0516082c12185d5031a0a242fa82b90b4219243258a1f06ba014c40083db037213dc035806905c2145c4ef84df02b90636509818d0526275a0bec17d1459063608a89ec82fb0a54509417394020bbc49085e9145d0596130821882b72e0c0f481e70c7618d45dc8ba3011e08ec0ad82090832083c34d82a71591056e27b8345112600c441e401d803a03c20aac20d0519051e2c685810f36179c0a2c7690c8503fe24e80fe828704bc0044141998a1ada09dc12f15b9049e27b8097068e04bc10281268267085429683168263036c154412796620b8456f410786a6041a092c513031a01e2083c0950515041604982f3051503fe25288a481fb0d5c4cc40cf81fe02ec07e8105019e04c4138810716122504278820b041a049414480a9024e190459482a5164604cc18580f10d561c6a099c9411b4e230422b844d095a17fc7024107820e0a6c52a4127817603f409880ff020a13c4104820d024a0a240678641048616ac225883509ee141c357813b024e04cc6b580730616381209dc52d0cde0c6c2b8836318b904ce0938eab00a605941c0882e826318e405d40cf817618fc06740ef88b22302067c12500ca0414115822701fa02ec225828909e202a4106820b004a03c407784ad061636740b981b31182237c2e980cf0275042631f828c81fb03f4082c28d01ff18fc05d40fd93d2271c13680bb01fa09f44f38633052a09c207ec28913d2271c136820b041202ec27b863901fa09c414d89e481fb0494054844b044e019436480f101de0b6c33285d313d5033e36480bb024a0a341048107019e090c032805509ee04dc16d8a5a819f08ac31b8a550536299205dc00903420424086803881230b2409b8d848113024c01c407b8712224a02ec8c1018a0412022c88d092a223a021c0e9025900260138009050a18c40aa402d850a119c2a2402780122c6c593802d044e009a016cb27012200b4105820900122c6c021822b004d010e59e81ab01e6090c1f984f705d20b6c6718ae2805b2c9c0048b1b0452009e1478b0e8013002407e8b270152002404881ab00b6009c6fe802d01e218ac318828d0e6608cc104828301fe2cf427b82cd05b62cd2016c00903560244044802d046608241068b3d09ee0bac16d82e916b22cd4571809b05f900b6318828c804f00240d5809114be2d5c0228b01051a00cc0218b4b0b5a009c66e829b07662c3c1168b3c804f024400481ab008a02a40138b5700b600b2022c27d046e190a016c0090356024414681310086071a013c1ab00b60244105808913320eec077400981460174593809104f609fc5808b55005a002401380c5008a00f402487bf01762b8c4f98b4b0de21bd436986bb01e203bc03d8b5701a209ac03983c3028901ee6fe862b0c6a28ec6d1402d828e2c9c048827f16aa09ec58085a700ba028c4a48dc3019e)))) (q (q (ReplayFast.packedGroup 6 0x6465668052831b1d9c02941899912014a0bbc85900a505d6755805282e73894029416f86ae180a0b1c4a700a505766a9805282b732cc0294153939e014a0a8cc8b00a504462e2805281f3316c02940e786ae2faa06bc3570379033e34c8052819b06dc02940c986ea014a051c2cb00a5009e1ab82d0802f026c00b861f02a9005e2568027002e026c0308e0501b6187431c828d019e2aa455a82291549018e029801900420dfc29a87771079009e2568017013600ec030818b0c3a240c1468289019e009c0208d4d03b205dc04b405198d617ec03180f0802f01840f4809b002e187431c828d082205d200ec6871125005e256806103d20734028812f013600ec00b861d0c72232c1448377066a035c126818f04ad005e00b801c8137028c0648047009e026c31f80bd0315032631f80d48147028c31f809b00c2062c006815d017b044404184030c8205c2051c09b0146116423085a905a618f40f0818a81470a240308019055a03341c4809f04ca12b445b409b819201040fa8061055a0064051809b017a11843c784ad04ca0e2445b40bd8c7e0a2204dc061019208dc0f4812f02da039c22e85f90b7618cc05e809a81cf018406487c3095a009c11486390a65035e03084ad004d026e4bb80d70c4e0db40db84090135032635987c30211028e051863f09e1028e03080cd0146118421c4061866e018422580f90182003423786190c2a032431883768193018406080c90752052a064c061018200342378c2d018e023c0f386c10e0e04aa063c1290e0e060a060c61d02a502260f3808880fb0934029406180fa018417940a787120062030c0610012018403e80c9022a052c31d82fb046a08ac31a8527082209bc0ad406180fa0324053811500320e24030863515c1029e03e80c9014e04b411b8150814f032400680190182031c06c814b06120e2403d87b500c2157407480e7107a009425382c3101209e40b18443072237da03ec0c1019200340b981830f1e032400680c102e6060c08e816f0032031c03e808f02960c241c487b50b2a00942bd80a70322216c0304183836a09740ac41739b0625b4321416f81920034049836082a702ec23740d581aa0c220a4c2e503960ffc537414783d20022079c1e901e505064248252821b16e42d9864280930eec029403b809218fc01d4101873a0e6441c40ef9476014a057cab513f20404596404982f60004026804902420422024c0010092050204dc36719110136000838d00020134024c0490211013607780af009a000404d803b118216f41868369061e1324666809b03f2124c1e0832b051a02cc53a811f047e0c8c2e981dd021a14b46998cc502de0092086c685021a37e43a98737028e06bc06e8804828f2104421855b08890436449883d01ba2022077c00101de01242a240ef81360a12057c00b0219013607780af009a043604d8001028202fc14640ef809a115c271830e815f013404d803b009a051c666809b01de124c000832b051a29d408f8001048a0cec11f804d118216242ca8285051a02cc057830f09ba1324273801907820db4086806b00d2145c33b85250d0a36ec75e87530e6e1a7c55984471171051e000838c8283026c01dc001071a00ea077c04d01360004077845b11823824142410d82a61b92077c04d013602ee000828c813716e4077403b851a0a14024819c804f02a4001c05b01e100060a080270412000402785c103ea000c46a8c410076006427b8257070e026c02bc273112500ee113835503a2095c0f383a7052202ea001c4f7068e07d4001835500ae095a001c01909ee197c01d8bcb174a043412b838705621c0415b814704fa09ec5e68a99087e000a0a3c8930e5209ca0a0c209003213dc000849302720cf41c38893192a21ba09cc2090265026e394824b01360e9c1994133803213dc755838100a5009e1048001009e07d40138deb060a01bc00c84f702660e1c4048893030620f2099c337025e025c009805b0b2a095a013c5c1041208cc00c84f70002013c01381430126230418b8437019215940538133067a2a5c5d1838700061b2c66841338192175c4b940a783ce0022013c20909ee00041a3820900de006427b80010782029c1c388091126061c09f82b5004d029e2e082090032013c04988c1062e159406484f70c3a10ac1c380619126126c447405983d206242aa402786022242000c2090292009c226845708b6013c00081f5066e01d42aa80590af6095a02cc0810282033a013c1490412006427b85c1009e04cc00081f5004e018432f80a7062e159463b80590102051c32186a902721c6c0b780c90dc209520a3c2090292170402780a7062e07d4030802718ee01640408565028e04cc0008235034e20d431a813904f6032422986b5158a07a439586608273068c002867b0e35029e1798209012a05241808061028e009c2e0804f026600040fa80790582029c41a876918ba1ab426981391d4a1ad40dd817d0511018630e8148804f052430e82090b821f443378d4111aa0f1c1048149028e009c2e0804f026600040308d350e36001406486b5028307a40db825680c307d403080c90186255c0a08cd503d101860fa88c902e60632013c149009e00040fa808f004e066c030824f03d1068e0a381a308e104e6464813912ad068e21682b8821b2f2c0868ba48293) (q (ReplayFast.packedGroup 6 0x186c091854502de0464246801b006e13340fc809900160064329819d05b20c1c2b384ef004600b41624037823a0a342a281f9033a000c32584cd0cd2159c183401b8096009c08e828d0a8a07e400d844b006e0cbc16a84f7007e350c5784035851a15140fc80130c36185c225858d099a0894047822d0282006c00586a70ba60c9c183824109ca055a013c027009600d42c7858d0b0a02740228115018a18c4001809d1b0608fc02a87c111820b041128b47033901561b081b503aa0562025c2090339009e09181210c7e009c1444035806a04842a28027804e067201ac1ab000636fc4468035065e190c042800102fa06d40ac828905260454190822315aa10ec56740359b7e16040a280350339011607e8128806b36fc01a8003111a00642c08dbf0ed2224c3c687510e72082411f85450bb204543e0848f06c206d40ac80b9111d00de01a811d0412151201ac1bd0ed2000c0138119023a048c0de864303f20c7400c800b01320114011c00302de123416c804b006a168c70e8037054236940118a48806f2a3401b8a46806b00d45b58037157500d600182a105360a7c5608abd14862ae411685d3006a0af41208329157d012e0de80030126230402585a303b62a741ff8aa08097000c0118b7e808b05bc24682d9005a024a01bc477034100b600188c1005a00dc150800300462f5201bc00300462ed2016cac3159e292c2d68e1c804f009c104802d0c860484146402d83e6360c31f8128804f039c0cd80bf0c7204a2011c37f00890076001828d07fe020c00bc5c111810036001826305ca0c7420c40038006003400b80c080070074013800d0c3a182401180c301960184016800301fe1ab404a812f03ba036c3428aa91556127c1d8888e805b18b4011401d804618b4006802d00021874011801d047e02142ea804b08a611940138609002e030c065806101fe1ab416b819902ee019406680f2805b009c00e801700c206d40e984a5055e224a013c0230d5a005c0308147001a030c065861d0c122394011862d0d4a009c00680c3003a01840c480cd0192000c078827b1d45009e0118625001a18740fd819c8047005c00e86430c3a003600e8017001a009c0e98095004e006400b8061025e002403d8389093e008a013c3090032003400e801700c200b401b81b500f60e0c2528147004e050c0b681630322071c4784037855a0182016c061055a005c0068061003a00640da808100f612940a14027808200f417240259012001c3ff401d80c2007409782f3004e18d401b8048803b007400c833b0bba01841a9835109ee197c34587890f16314439382f30ce6224c3bf88788047037c447401d804a0184179802d00c20154097802500420bcc00c80250bba0e046f084f70eaa1d2c39a802306fe00641c1801c804714b4203401d803222bc011813d003901561798025006f005c0308009005b12940104027802e009c0304025802e01840128027828e07a417984a50d09009631a8025002e337c28880f8804b033400b82f3004a0e6c2d7817309ce18ec0d64025804a18d42f582f3002e018431d802701fe0bea013c027185a0e1410781a30d360122012c0170182009413d8190804b18d42f5861d004a0a12013c00d000200b4012c07d109203e200bc0170136006423080c300c212b4304805b09ee017c0128027006e0d4402a819d02b500de27b8019033e12e4239866f0cbe03c412a4027804a017c02d801708c2026c30484ad089e117c06580c300c601840f488e501221acc0138245047600dc039819500b20c4c21a8de8804f13dc1a881931cda19bc57888bf059e07d431c81b3004e01d433d80fb0d5d024600b809b00c207a402d827b033a064202cc47300b101ce0d285070c7201d4690402580be005c04d805b08c21824227845f0196030c0308081004a133c039805980ea0162039c05f002e026c06184610196016c22f80630c12020401284f7003201cc119865f012239b43378cf8812312e409b866f0f4a2cda039c09100e60dc425c866e80e7065c736866e80bf005c04d805b09ee062c0658061025e01cc04b805f002a0814057820b02760b240998704815f025c102812f09ee08cc1068cf91882049a039c01701360184097805b09ee062c00c8063015e09ec32088df0c720e1c4048073124902be320809b00c204bc02d84f70316006421b824506760e1c449880900e604fc15a83cb13c5016e00b8461013618240c584ad0196030c03180610412042c02d86410c7202bc01280f1025e060409840af847e04bc46f806505520a84057405b802e026c030810b025e032c0c5809700be016c31c8b108417190411e410b86a6026c1048e190136005c06180cb08c2182410486b306a6117c031867d001e0204012810b1271018e04d803a80a70d5c031405180a2014a100c5fb00a505f61ab817c83ff0d5c12f414f829e014a045c357011507ee1ab823883f30d5c74041f586da014a007c00f00a507c61ab82a2810f0d5c04341ed86ae103a0f0c25b00a506c61ab81b0810b0d5c04241d98bae014a052c0a500a5052e1ab814a80430d5c01041d1874a014a008c01100a506660cc8052839b0d5c48b41cb862a014a00fc01f00a507261ab8416837b0d5c48d41bb8436014a0dbc357073d069e6bc805283471044029419d86ae095a0cdc3571bf9) (ReplayFast.packedGroup 6 0x54195812d01b2007200ac00b1126202441e8005001a03740bd80088017000c44988090a46004c008886f111a00140058493065605ec08b8dc7111e1d44214801507ce1c3c39c8479040206dc347400b8006224c4048523002602cc44680050016005c1af888e802f172c3aa87350ea61cdc3a887390942156c21480151066112406c86230c0e04b43dd86428017224c002801700261ed400280e9001607ac0c0803d00fe1072009c01309ee004402b80188027001400982090022001408480390256006c074889300420afc044401b800a04244498017801a002200ac5b50955004e00184f109e60c7422a4011800600440bc800501de1ed44468d6b0756043c44986230c7218c431a81ed0632077c006888f005607fc14480d90406000407683608023001400881a7037e224c00686390011004600181b1107a2234449855b0a4215cc3a8875301ea004419580268023000c446855b0ada0014004800d09420064316814d0d26022c21384f8801700141958042800b0054009800b0022001408a815103ce20f40a98030800b000c0088015000a004c446855b0f6a02fc0628115024215a4005886f03c220f41d181690a4219e42b987510eaa03d40e18cc10a76223c280862d07ed004e001801700260054008800b003604a406c8023111a21bc2ad85210cf215cc3a8875501ea1c3c3a586db003a20f40f18809020606e43ac8167006a3282011c013003604a400b80150022008600180d9111a21bc2e5875101ea1ce4255888f01d220f400ec3a3195d006e001800b002a0044249832b02f6046c6ef87510e72223444784ab16ee038431181a31079005e009800b000a008400d8001051a186c00b401b8006002c00a888d0022069c0df888f0c4618d45bb8360802f05940524013811e000c049811900de0054008800b111a079c40485cb02a21d5443786db19ed00360018022800b006c0028123023a1ccc006828d046e05c400e8092800b006c06a801b002a004401480050006006c0bd8013009e005a002c003111a0014006806d09420bca014c003003612fc00a8011024204540238029111a00642418077111e18b426040298006344a00dc00b003600a4001801b002a004431d863f0c6200b42dc86210bf217dc2a284fb022a1234046888e805b075c063401b8006006c091811d046618ec2a286310bf2188408681490125006e0018015002200b4091811d001a00bc2a28631111a019c00d402f800608dc18e80410b76024c12888c107fe0b4a016c00b1c5200a600180290b7618842fa831d0c7e18ec0c18d1d009e230416280790a2614442bb80f903cd00a6001831d130218fc31d8182802b00a4005802d02f60afc00a821505e604940e980790032142c16083891b6a000451b402d802200b42ad802903c6002c25080150202023c017851b068216dc15585dd003202dc27b8353051500be0148011005a078c00580150f5620e40bf887506ca13dc00c838919f6053c43b402d800600a40f18011001621040d78873002b054c00a40298006004400581e7005200bc016880d10e606e415982130e261c3c62886dd0f0237e467b8405194100b600881e70052002c2e587510e7200b4255883301b2188c0d1402d802200a42e587510e1e00bc0f3800b006e00b44078213056606e201bc35f10e900be005802f03cd00a600581e7005e000c00881e70a42002c0818029101a21cc0dc82b3026a0062014c011005205ec290855b092e39cc3a9873701260bcc0e983c1063e111430380b3083202ea01acbe319ee0acc050402983ce002c014802f82a204540e881b9037e0444051863102aa1da2014c00302f600440f38521001600b443a889d101e00a41cc855b055615cc0e38093067e0bcc00081fc805b0d7c0f3402180fa185c1444013824602f40bd40119126005400c8011004221e4449834103ce0e2400188790cf21f14450808f06a608240828d730d9a004c10e88a8804300440f3800b02a6224c00ac36509ed00460f18813001603344498529038e033c0dc82b3002a05440df81d90222028c08a80e301ca0f4c3128631051a06340084015869221e463d81670732084c389870f0dba1c843c08e2d19ee0ed4418833100de0aac2ee81a88017052c00586410c6a18ec00a8019005a078c025828d005e04540108003013a0a143008527006a0dfc44640358aba177401a85750eaa1a7c3a58d0702061a2a01ac497034100b600c800b0c76190431a81e7005a00bc0d58893107a0824018402f813a0a342188115091900b61bf802780062234449883d0362223c1d080e1058e071200ac00b0c76000c005822b005a08bc11882f3039a009c1468285013a031405f858f0c02230401a801500d6087c0348df303e20af43d3809d0b1e37cc15e81f1036e002c14682850c0217c40b780bf005e078c0ca80d7040e05bc5fa402f8242079c08183fd006615540e78bc9178e00bc5e2403585e6174426b8225045607dc1e98bf100e2079c0ca8326804f002c1958027022a18ec31a848d086208ac04e402d8c5e0212013c22b04620112005c04b004e047414686310015008e446801b892e223a005c0030096009c08e828d0a8a07e4005861b00362304049401b804e006c025811d0a8a0a340fc8035047a28dc01b802303ca0bd462e40238006012c013811d051a))) (q (q (ReplayFast.packedGroup 5 0x40c40480091b161d6c1858657118a04f444782c5016a00ec277400b8006003c006800710de00144498521111a00040c38dc70eaa1d2c3a084f702b60e0c005400f80060034003886f000a224c290888d0002061c6e387550e961d0427b875317f637043a6880906862242006c003000e21bc00287b5112614844468001030e371c3aa874b0e8213dc3a88739025e05b40068d2719f60d4c447889102c215dc075800f07060824043400d80060004097800710de224c290888d030e371c3aa874b0e8213dc3a98737001a05342138d4500150036001800710de224c290888d0002061c6e387550e961d0427b87530e6e223c05a800b85e6041a003c003111a00040c38005112614846e387510e720eac0bc8681021e22dc447847d0956336c31183e51ad615f410a812e800b000c0008005000e061c0058175028d001e0018001003207a4342878d0eba1c9c00280071082128c3bf814702ea20e2005c0030002223441e889310de057c634400580060004029801906fe061a000c00300160014000806f0022006434280071082023c012800d04ea18fc08f8839051a13c409c4011802206ac00540118002002c0028201038e01240898c550c6208cc146400180220bcc00580a7002200641b08001048a08fc002836102f604b4032803900160e1c27b834d0382089406882bb0f81004600580a70026005400b8001002208fa00bc00b014e004c002801513e22d3420280090c7e18e45a780190d3e0dfc00381bf0092211420a8838802b00140058015164a0ecc59d8635045e2d4414d8b0c802b000c02685b300720314460401180060014026800100ba004409680390c3634a43168085013e019407780f680270f0400580a7000a004c1c88c550162005411a884f0c7618d4142866117e206dc03e40158762237a009c0050026002400a80170c8218e45ae4017880618e44fc4015800a004c00483c10016029c00a84031b4e18fc4fb85f307c6271c08b82a113a500563118005002600241e0800b014e005432088df0c7e37142f983e314c2045c63c40158c8227d2009c0050016029c20083ff13de27a44fa83b30d5a00cc31d801913f208d44fb838713c610ec30840118006043402e400d80121284049400b8006223400a888f0852224c2ad800d002602cc3da800b0a4239cc3a9873708920014008883d02b605b40c28009039205ec08b80c516da05ac448821d03390046001888d002a223c449801110de1484739875101ea330200ac0030656002c449888d000a0024250808f05e602ac056400b80062234449855b002221bc0028809001620f422187510eaa03d436d8cf700de) (ReplayFast.packedGroup 2 0x34c439400d80321484760875d0d9e001400481c7001605b40c480cf019a05746ee80d9000e0004251838903de01bc0c7400b800a0004097800900020124316800a8013002400c400b8376071c067801f00a100261bf80078006001c4378679111a00040c388930a42371c3a987370ab60064006800f0016)) (q (ReplayFast.packedGroup 1 0x71c0c481910152033c06681730032001c000815d0396000c43c867906821dfc391874b0ef60fc445440038006002400280cd02ba00640038001001a) (ReplayFast.packedGroup 0 0x380190e7a0014005816d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22970 : (runProg 6 (evenMask 217) (s22970,get4 s22970 0) p22970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 33] [40] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h64 h78 h84 h87 h88 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s22970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4906 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z905 u20 20),Z6783,(R Z905 u20 20),(R Z905 u20 20)⟩,Z1850,(R u113 Z2725 113)⟩,⟨⟨(R u84 Z175 84),(R (R Z5140 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1140,Z6966,Z1140,Z1140⟩,Z2022,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z359,Z6046,Z359,Z359⟩,⟨Z1348,(R Z7301 u16 16),Z1348,Z1348⟩,(R u43 Z2225 43),Z3546⟩,⟨⟨(R Z586 u16 16),Z6438,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1526 30),Z7484,(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u113 Z2506 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4991,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z971 84),Z6833,(R u84 Z971 84),(R u84 Z971 84)⟩,Z1887,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1158 23),Z7024,(R u23 Z1158 23),(R u23 Z1158 23)⟩,Z2060,(R Z3179 u64 64)⟩,⟨⟨Z394,Z6142,Z394,Z394⟩,⟨Z1387,(R (R Z7333 u16 16) u88 88),Z1387,Z1387⟩,(R u60 (R u43 Z2248 43) 60),Z3614⟩,⟨⟨Z613,Z6558,Z613,Z613⟩,⟨(R u23 Z1586 23),(R Z7644 u88 88),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u49 Z2525 49),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5065 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1039 84),(R Z6885 u16 16),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1962,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z277,Z5590,Z277,Z277⟩,⟨Z1284,Z7076,Z1284,Z1284⟩,Z2102,Z3359⟩,⟨⟨(R Z480 u14 14),(R (R Z6246 u16 16) u88 88),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u60 Z1420 60),(R Z7370 u16 16),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2314 109),Z3708⟩,⟨⟨(R Z746 u16 16),Z6694,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R Z7683 u88 88),Z1731,Z1731⟩,(R u113 Z2558 113),(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5117 u14 14) u78 78) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1100 30),(R Z6927 u16 16),(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z1985,(R u60 Z2961 60)⟩,⟨⟨(R u23 Z320 23),(R (R Z5769 u96 96) u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 Z1313 30),(R Z7180 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,Z2198,Z3460⟩,⟨⟨Z512,Z6350,Z512,Z512⟩,⟨(R u30 Z1473 30),Z7417,(R u30 Z1473 30),(R u30 Z1473 30)⟩,(R u45 Z2335 45),Z3773⟩,⟨⟨(R Z776 u111 111),Z6758,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1781,(R u60 Z2642 60),(R (R Z4756 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4911 u14 14) u78 78) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z920 84),(R Z6806 u88 88),(R u84 Z920 84),(R u84 Z920 84)⟩,Z1859,Z2742⟩,⟨⟨(R u84 Z179 84),(R (R (R Z5146 u14 14) u78 78) u126 126),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z6974 u88 88),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R Z2043 u111 111),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z366,Z6062,Z366,Z366⟩,⟨(R Z1355 u94 94),(R (R Z7308 u16 16) u88 88),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u107 Z2230 107),Z3557⟩,⟨⟨(R Z590 u16 16),(R Z6466 u88 88),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1534 30),(R Z7568 u88 88),(R u30 Z1534 30),(R u30 Z1534 30)⟩,(R u113 Z2510 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5010 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),Z6843,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u45 Z1892 45),(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1168 23),(R (R Z7056 u16 16) u88 88),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R Z2074 u56 56),(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z402 u88 88),Z6174,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1392,(R (R Z7338 u16 16) u88 88),Z1392,Z1392⟩,(R u60 (R u43 Z2252 43) 60),Z3620⟩,⟨⟨Z617,Z6606,Z617,Z617⟩,⟨(R u127 Z1614 127),(R Z7661 u88 88),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u49 Z2530 49),(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5089 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,Z6895,Z1067,Z1067⟩,Z1967,(R u113 Z2921 113)⟩,⟨⟨Z289,(R Z5638 u112 112),Z289,Z289⟩,⟨Z1292,(R Z7112 u88 88),Z1292,Z1292⟩,(R u109 (R u107 Z2129 107) 109),Z3376⟩,⟨⟨Z489,(R Z6271 u16 16),Z489,Z489⟩,⟨(R u60 Z1432 60),(R Z7375 u16 16),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2322 109),Z3719⟩,⟨⟨Z750,Z6718,Z750,Z750⟩,⟨Z1755,Z7744,Z1755,Z1755⟩,(R u49 Z2579 49),(R (R (R Z4182 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1107,(R Z6934 u88 88),Z1107,Z1107⟩,Z1989,Z2982⟩,⟨⟨Z335,(R (R Z5845 u112 112) u126 126),Z335,Z335⟩,⟨(R u30 Z1319 30),Z7192,(R u30 Z1319 30),(R u30 Z1319 30)⟩,Z2202,Z3465⟩,⟨⟨(R u43 Z531 43),Z6370,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1507,(R Z7427 u88 88),Z1507,Z1507⟩,(R u45 (R u43 Z2383 43) 45),Z3799⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z6767 u16 16) u88 88),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,(R u107 Z1815 107),(R u84 Z2664 84),(R (R Z4760 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4915 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z924 84),Z6813,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1875,(R Z2758 u56 56)⟩,⟨⟨Z185,(R (R (R Z5151 u14 14) u78 78) u96 96),Z185,Z185⟩,⟨(R u23 Z1150 23),(R Z6978 u88 88),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R Z2048 u111 111),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z378 u16 16),Z6102,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1360,(R Z7317 u16 16),Z1360,Z1360⟩,(R u107 Z2238 107),Z3575⟩,⟨⟨Z602,(R Z6486 u88 88),Z602,Z602⟩,⟨Z1572,(R Z7573 u88 88),Z1572,Z1572⟩,(R u113 Z2516 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5042 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1025 84),Z6856,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u109 Z1930 109),(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z244,(R Z5248 u96 96),Z244,Z244⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z7063 u16 16),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,(R u120 Z2081 120),Z3317⟩,⟨⟨Z406,Z6194,Z406,Z406⟩,⟨Z1404,(R Z7343 u16 16),Z1404,Z1404⟩,(R (R Z2294 u112 112) u124 124),Z3639⟩,⟨⟨(R u45 Z634 45),Z6630,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1627 30),(R Z7668 u88 88),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u113 Z2550 113),(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5093 u14 14) u78 78),Z87,Z87⟩,⟨(R Z1089 u87 87),(R Z6905 u88 88),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z1975,(R u113 Z2934 113)⟩,⟨⟨Z296,(R Z5678 u126 126),Z296,Z296⟩,⟨Z1302,Z7155,Z1302,Z1302⟩,Z2155,Z3412⟩,⟨⟨Z501,Z6298,Z501,Z501⟩,⟨(R u84 Z1447 84),(R Z7380 u16 16),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2326 109),Z3758⟩,⟨⟨Z755,Z6727,Z755,Z755⟩,⟨Z1770,Z7798,Z1770,Z1770⟩,(R u113 Z2605 113),(R Z4432 u96 96)⟩⟩,⟨⟨⟨Z156,(R (R Z5129 u14 14) u78 78),Z156,Z156⟩,⟨Z1111,Z6942,Z1111,Z1111⟩,Z1993,(R Z2996 u124 124)⟩,⟨⟨(R Z349 u87 87),Z5978,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1326 30),Z7246,(R u30 Z1326 30),(R u30 Z1326 30)⟩,Z2206,Z3493⟩,⟨⟨(R u107 Z548 107),(R Z6402 u88 88),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1514 u94 94),(R Z7432 u88 88),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R Z2457 u16 16),Z3813⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6772 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u107 Z1828 107),Z2681,(R (R (R Z4766 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4954,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R Z6823 u88 88),Z936,Z936⟩,Z1880,(R u120 Z2772 120)⟩,⟨⟨Z194,(R (R (R Z5160 u14 14) u78 78) u112 112),Z194,Z194⟩,⟨(R u23 Z1154 23),Z6999,(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z2053,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z384,(R Z6122 u88 88),Z384,Z384⟩,⟨Z1382,(R Z7325 u16 16),Z1382,Z1382⟩,(R u43 Z2243 43),Z3601⟩,⟨⟨Z608,Z6538,Z608,Z608⟩,⟨(R u23 Z1577 23),Z7612,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2520 113),(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5061 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1035 84),Z6869,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1949,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z270,Z5443,Z270,Z270⟩,⟨Z1278,Z7068,Z1278,Z1278⟩,Z2088,Z3326⟩,⟨⟨(R u65 Z449 65),Z6222,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R Z7354 u16 16),Z1412,Z1412⟩,(R u45 Z2306 45),Z3680⟩,⟨⟨(R u109 Z663 109),Z6658,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7675 u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2554 113),(R (R (R Z4152 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5097 u14 14) u78 78) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1094 u87 87),(R (R Z6920 u16 16) u88 88),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z1981,(R u60 Z2947 60)⟩,⟨⟨Z300,(R Z5736 u126 126),Z300,Z300⟩,⟨Z1307,Z7167,Z1307,Z1307⟩,Z2178,Z3433⟩,⟨⟨(R Z508 u78 78),Z6325,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1467 30),(R Z7386 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u45 Z2330 45),Z3762⟩,⟨⟨(R Z772 u111 111),Z6741,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1775,(R u113 Z2617 113),Z4624⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z5133 u14 14) u78 78) u112 112),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u30 Z1115 30),Z6961,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2017,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z353,Z6018,Z353,Z353⟩,⟨Z1341,(R (R Z7295 u16 16) u88 88),Z1341,Z1341⟩,(R u43 Z2218 43),Z3500⟩,⟨⟨(R u107 Z557 107),Z6422,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,Z7464,Z1518,Z1518⟩,(R u49 Z2491 49),Z3830⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6776 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1841,(R u113 Z2714 113),(R Z4857 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4908 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z906 u20 20),Z6789,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1853,(R u113 Z2726 113)⟩,⟨⟨Z176,(R (R Z5141 u14 14) u78 78),Z176,Z176⟩,⟨(R (R Z1142 u88 88) u94 94),Z6967,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2032,(R u107 Z3045 107)⟩,⟨⟨Z360,Z6050,Z360,Z360⟩,⟨Z1349,(R Z7302 u16 16),Z1349,Z1349⟩,(R u107 Z2226 107),Z3550⟩,⟨⟨(R Z587 u16 16),Z6442,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1528 30),(R Z7506 u88 88),(R u30 Z1528 30),(R u30 Z1528 30)⟩,(R u113 Z2507 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4992 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z6840,Z982,Z982⟩,Z1888,Z2787⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5170 u14 14) u78 78) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1161 23),Z7027,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2064,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨Z397,Z6154,Z397,Z397⟩,⟨Z1388,(R (R Z7335 u16 16) u88 88),Z1388,Z1388⟩,(R u43 Z2249 43),Z3616⟩,⟨⟨Z614,Z6562,Z614,Z614⟩,⟨(R u23 Z1589 23),(R Z7646 u88 88),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2526 49),(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5066 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6886,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,Z1964,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z283,(R Z5608 u96 96),Z283,Z283⟩,⟨Z1286,Z7077,Z1286,Z1286⟩,(R u45 (R u43 Z2103 43) 45),Z3372⟩,⟨⟨(R Z484 u14 14),(R Z6262 u16 16),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u60 Z1423 60),(R Z7371 u16 16),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2315 109),Z3712⟩,⟨⟨(R Z747 u16 16),Z6702,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,Z7695,Z1742,Z1742⟩,(R u49 Z2576 49),(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5118 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1103 30),(R Z6928 u16 16),(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z1986,(R u60 Z2962 60)⟩,⟨⟨Z328,(R Z5805 u126 126),Z328,Z328⟩,⟨(R u30 Z1314 30),(R Z7182 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,Z2199,Z3462⟩,⟨⟨(R u43 Z519 43),(R Z6354 u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1503,Z7418,Z1503,Z1503⟩,(R u45 Z2337 45),Z3793⟩,⟨⟨Z808,(R Z6764 u16 16),Z808,Z808⟩,Z1782,(R (R Z2651 u20 20) u56 56),(R (R Z4757 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4912 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z921 84),Z6808,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1862,Z2754⟩,⟨⟨Z180,(R (R (R Z5148 u14 14) u78 78) u96 96),Z180,Z180⟩,⟨(R Z1146 u94 94),(R Z6975 u88 88),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R Z2044 u111 111),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z369,Z6074,Z369,Z369⟩,⟨(R Z1356 u94 94),(R Z7312 u16 16),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u107 Z2232 107),Z3560⟩,⟨⟨(R Z591 u16 16),(R Z6470 u88 88),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1537 30),(R Z7570 u88 88),(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R u113 Z2511 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5012 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),Z6844,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u109 Z1918 109),(R u120 Z2819 120)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5181 u14 14) u78 78) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1203 23),(R Z7060 u16 16),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R Z2075 u56 56),(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R Z403 u88 88),Z6178,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1393,(R (R Z7339 u16 16) u88 88),Z1393,Z1393⟩,(R u107 Z2270 107),Z3632⟩,⟨⟨Z618,Z6610,Z618,Z618⟩,⟨(R u127 Z1617 127),(R Z7662 u88 88),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u49 Z2531 49),(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5090 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z6896,Z1076,Z1076⟩,Z1969,(R u113 Z2924 113)⟩,⟨⟨Z292,(R (R Z5645 u112 112) u126 126),Z292,Z292⟩,⟨Z1293,(R Z7114 u88 88),Z1293,Z1293⟩,(R u109 (R u107 Z2139 107) 109),Z3378⟩,⟨⟨Z495,(R Z6278 u16 16),Z495,Z495⟩,⟨(R Z1434 u20 20),(R Z7377 u16 16),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u109 Z2323 109),Z3733⟩,⟨⟨Z751,(R Z6719 u88 88),Z751,Z751⟩,⟨Z1756,Z7757,Z1756,Z1756⟩,(R u113 Z2602 113),(R (R (R Z4184 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5125 u14 14) u78 78) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z6939,Z1108,Z1108⟩,Z1990,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z341,(R (R Z5855 u112 112) u126 126),Z341,Z341⟩,⟨(R u30 Z1320 30),Z7200,(R u30 Z1320 30),(R u30 Z1320 30)⟩,Z2203,Z3488⟩,⟨⟨(R u107 Z542 107),Z6386,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1509,(R Z7428 u88 88),Z1509,Z1509⟩,(R u45 (R u43 Z2393 43) 45),Z3800⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z6768 u16 16),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,(R u107 Z1818 107),(R u120 (R u84 Z2667 84) 120),(R (R Z4761 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R Z6819 u88 88),Z926,Z926⟩,Z1876,(R Z2760 u56 56)⟩,⟨⟨(R u84 Z186 84),(R (R (R (R Z5152 u14 14) u78 78) u96 96) u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u23 Z1151 23),(R Z6979 u88 88),(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z2049,(R u45 Z3115 45)⟩,⟨⟨Z380,Z6110,Z380,Z380⟩,⟨Z1362,(R (R Z7320 u16 16) u88 88),Z1362,Z1362⟩,(R u107 Z2239 107),Z3578⟩,⟨⟨Z603,Z6510,Z603,Z603⟩,⟨Z1573,(R Z7574 u88 88),Z1573,Z1573⟩,(R u113 Z2517 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5049 u112 112) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1029 84),Z6857,(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u109 Z1931 109),(R u120 Z2869 120)⟩,⟨⟨Z247,(R Z5258 u96 96),Z247,Z247⟩,⟨Z1254,(R Z7064 u16 16),Z1254,Z1254⟩,Z2082,Z3318⟩,⟨⟨(R u1 Z414 1),Z6202,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,(R Z7345 u16 16),Z1409,Z1409⟩,(R u45 Z2298 45),Z3641⟩,⟨⟨(R u109 Z657 109),Z6638,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1636 30),(R Z7669 u88 88),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u113 Z2551 113),(R (R (R Z4149 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5094 u14 14) u78 78),Z88,Z88⟩,⟨(R Z1090 u87 87),(R Z6917 u16 16),(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z1976,(R u113 Z2937 113)⟩,⟨⟨(R Z297 u78 78),(R Z5685 u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1304,Z7158,Z1304,Z1304⟩,Z2175,Z3417⟩,⟨⟨Z505,(R Z6302 u88 88),Z505,Z505⟩,⟨(R u84 Z1453 84),(R Z7383 u16 16),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2327 109),Z3759⟩,⟨⟨Z758,(R Z6732 u16 16),Z758,Z758⟩,⟨Z1771,Z7803,Z1771,Z1771⟩,(R u113 Z2613 113),Z4440⟩⟩,⟨⟨⟨Z159,(R (R Z5130 u14 14) u78 78),Z159,Z159⟩,⟨(R u30 Z1112 30),(R Z6947 u88 88),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z1994,(R Z2997 u126 126)⟩,⟨⟨(R Z350 u87 87),(R Z5982 u88 88),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1335,Z7249,Z1335,Z1335⟩,(R u43 Z2212 43),Z3495⟩,⟨⟨(R u107 Z551 107),Z6406,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1515 u94 94),Z7434,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R (R Z2458 u16 16) u64 64),Z3816⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6773 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1833,(R u49 Z2682 49),(R Z4803 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4960,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z954 23),(R Z6824 u88 88),(R u23 Z954 23),(R u23 Z954 23)⟩,Z1884,(R u120 Z2773 120)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5163 u14 14) u78 78) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1155 23),Z7018,(R u23 Z1155 23),(R u23 Z1155 23)⟩,Z2054,(R u109 Z3150 109)⟩,⟨⟨Z388,Z6130,Z388,Z388⟩,⟨Z1383,(R Z7326 u16 16),Z1383,Z1383⟩,(R u60 (R u43 Z2245 43) 60),Z3602⟩,⟨⟨Z609,Z6542,Z609,Z609⟩,⟨Z1578,Z7613,Z1578,Z1578⟩,(R u113 Z2521 113),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5062 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z6870,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,Z1955,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R Z271 u14 14),(R Z5454 u96 96),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1279,(R Z7070 u88 88),Z1279,Z1279⟩,(R u120 Z2091 120),Z3328⟩,⟨⟨Z455,Z6226,Z455,Z455⟩,⟨Z1413,(R Z7355 u16 16),Z1413,Z1413⟩,(R u45 Z2308 45),Z3683⟩,⟨⟨(R u109 Z664 109),Z6666,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7676 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2555 113),(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5100 u14 14) u78 78) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R Z6921 u16 16),Z1095,Z1095⟩,Z1982,(R u60 Z2957 60)⟩,⟨⟨(R u23 Z308 23),(R (R Z5745 u112 112) u126 126),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u30 Z1308 30),(R Z7173 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,Z2195,Z3434⟩,⟨⟨Z509,Z6326,Z509,Z509⟩,⟨(R u30 Z1468 30),(R Z7388 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u45 Z2331 45),Z3763⟩,⟨⟨(R Z773 u111 111),Z6742,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1778,Z2626,(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5136 u14 14) u78 78) u126 126),Z172,Z172⟩,⟨Z1127,Z6963,Z1127,Z1127⟩,Z2018,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z354,Z6030,Z354,Z354⟩,⟨Z1342,(R Z7296 u16 16),Z1342,Z1342⟩,(R u43 Z2222 43),Z3505⟩,⟨⟨(R u107 Z558 107),Z6426,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1520 30),Z7470,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u49 Z2492 49),Z3843⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6777 u16 16),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1843,(R u113 Z2718 113),(R (R Z4866 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4909 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z907 u20 20),Z6796,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1856,Z2731⟩,⟨⟨(R u84 Z177 84),(R (R Z5142 u14 14) u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1143 u88 88) u94 94),Z6969,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2038,(R u60 Z3061 60)⟩,⟨⟨Z363,(R Z6054 u88 88),Z363,Z363⟩,⟨Z1353,(R Z7303 u16 16),Z1353,Z1353⟩,(R u107 Z2228 107),Z3553⟩,⟨⟨(R Z588 u16 16),(R Z6450 u88 88),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1530 30),(R Z7508 u88 88),(R u30 Z1530 30),(R u30 Z1530 30)⟩,(R u113 Z2508 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5000 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z988 u87 87),Z6841,(R Z988 u87 87),(R Z988 u87 87)⟩,Z1889,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1166 23),(R Z7054 u16 16),(R u23 Z1166 23),(R u23 Z1166 23)⟩,Z2067,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R Z400 u88 88),Z6158,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1390,(R (R Z7336 u16 16) u88 88),Z1390,Z1390⟩,(R u60 (R u43 Z2250 43) 60),Z3618⟩,⟨⟨Z615,Z6602,Z615,Z615⟩,⟨Z1610,(R Z7650 u88 88),Z1610,Z1610⟩,(R u49 Z2528 49),(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5068 u14 14) u78 78) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z6887,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,Z1965,Z2893⟩,⟨⟨Z285,Z5625,Z285,Z285⟩,⟨Z1287,Z7091,Z1287,Z1287⟩,(R u45 (R u43 Z2114 43) 45),Z3373⟩,⟨⟨(R Z485 u14 14),(R Z6266 u16 16),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u60 Z1426 60),(R Z7372 u16 16),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2316 109),Z3716⟩,⟨⟨(R Z748 u16 16),Z6713,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1752,Z7741,Z1752,Z1752⟩,(R u49 Z2577 49),(R (R (R Z4170 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5119 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1104 30),(R Z6929 u16 16),(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z1987,Z2965⟩,⟨⟨Z331,(R (R Z5809 u112 112) u126 126),Z331,Z331⟩,⟨Z1317,(R Z7186 u16 16),Z1317,Z1317⟩,Z2200,Z3463⟩,⟨⟨(R u43 Z521 43),Z6358,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1504,Z7419,Z1504,Z1504⟩,(R u109 Z2360 109),Z3794⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z6765 u16 16),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,Z1784,(R u120 Z2660 120),(R (R (R Z4758 u14 14) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4913 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z922 84),Z6811,(R u84 Z922 84),(R u84 Z922 84)⟩,Z1867,(R Z2756 u56 56)⟩,⟨⟨(R u84 Z181 84),(R (R (R Z5149 u14 14) u78 78) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z6976 u88 88),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R Z2046 u111 111),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z372,Z6086,Z372,Z372⟩,⟨(R Z1358 u94 94),(R Z7313 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u107 Z2233 107),Z3561⟩,⟨⟨Z596,(R Z6478 u88 88),Z596,Z596⟩,⟨(R u30 (R Z1540 u14 14) 30),(R Z7571 u88 88),(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,(R u113 Z2512 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5015 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),Z6845,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u109 Z1924 109),(R u127 (R u120 Z2821 120) 127)⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5185 u14 14) u78 78) u112 112) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1204 23),(R Z7061 u16 16),(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u120 Z2078 120),(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R Z404 u88 88),Z6182,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1397,(R (R Z7340 u16 16) u88 88),Z1397,Z1397⟩,(R u107 Z2272 107),Z3635⟩,⟨⟨(R u45 Z631 45),Z6614,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7663 u88 88),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u49 Z2532 49),(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5091 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z6898,Z1077,Z1077⟩,Z1970,(R u113 Z2928 113)⟩,⟨⟨(R Z294 u78 78),(R Z5653 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1299,Z7152,Z1299,Z1299⟩,(R u109 (R u107 Z2140 107) 109),Z3392⟩,⟨⟨Z499,(R Z6282 u16 16),Z499,Z499⟩,⟨(R u84 Z1441 84),(R Z7378 u16 16),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2324 109),Z3735⟩,⟨⟨Z752,Z6721,Z752,Z752⟩,⟨Z1768,Z7764,Z1768,Z1768⟩,(R u113 Z2603 113),(R Z4332 u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z5127 u14 14) u78 78),Z139,Z139⟩,⟨(R u30 Z1109 30),Z6940,(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z1991,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z344,Z5903,Z344,Z344⟩,⟨(R u30 Z1324 30),(R Z7215 u88 88),(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2204,Z3489⟩,⟨⟨(R u107 Z545 107),Z6390,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1510,(R Z7429 u88 88),Z1510,Z1510⟩,(R u45 (R u43 Z2395 43) 45),Z3810⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6769 u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u107 Z1819 107),(R u84 Z2670 84),(R (R Z4762 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4919 u14 14) u78 78) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R Z6821 u88 88),Z927,Z927⟩,Z1878,(R u120 Z2763 120)⟩,⟨⟨(R u84 Z187 84),(R (R (R (R Z5155 u14 14) u78 78) u96 96) u126 126),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u23 Z1152 23),(R Z6980 u88 88),(R u23 Z1152 23),(R u23 Z1152 23)⟩,Z2050,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z381,Z6114,Z381,Z381⟩,⟨Z1371,(R Z7321 u16 16),Z1371,Z1371⟩,(R u107 Z2240 107),Z3585⟩,⟨⟨Z604,Z6518,Z604,Z604⟩,⟨(R u23 Z1574 23),(R Z7576 u88 88),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2518 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5058 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1030 84),Z6858,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z1939,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z263,(R Z5433 u96 96),Z263,Z263⟩,⟨Z1275,(R Z7065 u16 16),Z1275,Z1275⟩,(R u120 Z2085 120),Z3320⟩,⟨⟨(R u65 Z437 65),Z6210,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,(R Z7347 u16 16),Z1410,Z1410⟩,(R u45 Z2299 45),Z3654⟩,⟨⟨(R u109 Z659 109),Z6646,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7673 u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2552 113),(R (R (R Z4150 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5095 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1091 u87 87),(R Z6918 u16 16),(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z1979,Z2942⟩,⟨⟨(R Z298 u78 78),(R Z5696 u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1305,Z7163,Z1305,Z1305⟩,Z2176,Z3418⟩,⟨⟨(R Z506 u78 78),Z6310,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z7384 u16 16),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R (R u109 Z2328 109) u111 111),Z3760⟩,⟨⟨Z762,(R Z6736 u88 88),Z762,Z762⟩,⟨Z1772,Z7834,Z1772,Z1772⟩,(R u113 Z2614 113),Z4592⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5131 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1113 30),Z6956,(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z1995,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R Z351 u87 87),Z5990,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1336,Z7255,Z1336,Z1336⟩,(R u43 Z2213 43),Z3496⟩,⟨⟨(R u107 Z554 107),Z6410,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1516 u94 94),Z7442,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R (R Z2459 u16 16) u64 64),Z3817⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6774 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1837,(R u113 Z2708 113),(R Z4828 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4979,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z960 u20 20),(R Z6825 u88 88),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1885,(R u120 Z2776 120)⟩,⟨⟨(R u1 Z200 1),(R (R Z5165 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1156 23),Z7019,(R u23 Z1156 23),(R u23 Z1156 23)⟩,Z2056,(R u109 Z3151 109)⟩,⟨⟨Z390,Z6138,Z390,Z390⟩,⟨Z1384,(R Z7327 u16 16),Z1384,Z1384⟩,(R u43 Z2246 43),Z3603⟩,⟨⟨Z610,Z6546,Z610,Z610⟩,⟨(R u23 Z1580 23),Z7618,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u49 Z2523 49),(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5063 u14 14) u78 78) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6871,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,Z1956,(R u120 Z2878 120)⟩,⟨⟨(R Z273 u14 14),Z5458,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1281,Z7074,Z1281,Z1281⟩,(R u120 Z2094 120),Z3339⟩,⟨⟨Z459,(R Z6234 u16 16),Z459,Z459⟩,⟨(R u60 Z1417 60),(R Z7356 u16 16),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2310 45),Z3684⟩,⟨⟨(R Z665 u78 78),Z6674,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7678 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2556 113),(R (R Z4160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5115 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 Z1097 30),(R Z6922 u16 16),(R u30 Z1097 30),(R u30 Z1097 30)⟩,Z1983,(R u60 Z2958 60)⟩,⟨⟨Z309,(R Z5754 u96 96),Z309,Z309⟩,⟨Z1309,(R Z7177 u16 16),Z1309,Z1309⟩,Z2196,Z3437⟩,⟨⟨(R Z510 u78 78),Z6334,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1471 30),(R Z7389 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u45 Z2332 45),Z3764⟩,⟨⟨(R Z774 u111 111),Z6745,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1779,Z2628,(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (R Z5138 u14 14) u78 78) u96 96),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1128,Z6964,Z1128,Z1128⟩,Z2020,(R u107 Z3041 107)⟩,⟨⟨Z356,Z6034,Z356,Z356⟩,⟨Z1343,(R Z7297 u16 16),Z1343,Z1343⟩,(R u43 Z2223 43),Z3506⟩,⟨⟨Z565,Z6430,Z565,Z565⟩,⟨(R u30 Z1521 30),Z7475,(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R u49 Z2499 49),Z3848⟩,⟨⟨Z883,Z6780,Z883,Z883⟩,Z1847,(R u113 Z2719 113),(R Z4892 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4910 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,Z6800,Z908,Z908⟩,Z1858,Z2734⟩,⟨⟨Z178,(R (R (R Z5143 u14 14) u78 78) u112 112),Z178,Z178⟩,⟨(R Z1144 u88 88),(R Z6972 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2041,(R u60 Z3067 60)⟩,⟨⟨Z365,Z6058,Z365,Z365⟩,⟨(R Z1354 u94 94),(R Z7305 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u107 Z2229 107),Z3555⟩,⟨⟨Z589,(R Z6454 u88 88),Z589,Z589⟩,⟨(R u30 Z1532 30),Z7561,(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R u113 Z2509 113),Z3861⟩⟩,⟨⟨⟨Z35,(R Z5002 u96 96),Z35,Z35⟩,⟨(R u84 Z1017 84),Z6842,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1890,(R u120 Z2816 120)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5176 u14 14) u78 78) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1167 23),(R Z7055 u16 16),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R Z2072 u56 56),(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z401,Z6162,Z401,Z401⟩,⟨Z1391,(R (R Z7337 u16 16) u88 88),Z1391,Z1391⟩,(R u43 Z2251 43),Z3619⟩,⟨⟨Z616,Z6605,Z616,Z616⟩,⟨(R u127 Z1611 127),(R Z7660 u88 88),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u49 Z2529 49),(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5071 u14 14) u78 78) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R Z6889 u88 88),Z1042,Z1042⟩,Z1966,(R u49 Z2902 49)⟩,⟨⟨Z286,(R Z5627 u112 112),Z286,Z286⟩,⟨Z1290,(R Z7095 u88 88),Z1290,Z1290⟩,(R u45 (R u43 Z2115 43) 45),Z3375⟩,⟨⟨Z488,(R Z6270 u16 16),Z488,Z488⟩,⟨(R u60 Z1429 60),(R Z7373 u16 16),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2317 109),Z3718⟩,⟨⟨(R Z749 u16 16),(R Z6715 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1754,Z7742,Z1754,Z1754⟩,(R u49 Z2578 49),(R (R (R Z4172 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5120 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1106 30),Z6933,(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z1988,Z2971⟩,⟨⟨Z333,(R (R Z5830 u112 112) u126 126),Z333,Z333⟩,⟨(R u30 Z1318 30),Z7191,(R u30 Z1318 30),(R u30 Z1318 30)⟩,Z2201,Z3464⟩,⟨⟨(R u43 Z522 43),Z6362,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1506,(R Z7426 u88 88),Z1506,Z1506⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3795⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z6766 u16 16),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,(R u43 Z1789 43),(R u120 (R u84 Z2661 84) 120),(R (R Z4759 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4914 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z923 84),Z6812,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1869,(R Z2757 u56 56)⟩,⟨⟨(R u84 Z184 84),(R (R (R Z5150 u14 14) u78 78) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u23 Z1149 23),(R Z6977 u88 88),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R Z2047 u111 111),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z377 u16 16),Z6094,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1359 u94 94),(R Z7314 u16 16),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u107 Z2234 107),Z3572⟩,⟨⟨Z597,(R Z6482 u88 88),Z597,Z597⟩,⟨(R u30 (R Z1544 u14 14) 30),(R Z7572 u88 88),(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,(R u113 Z2515 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5019 u96 96) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),Z6846,(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u109 Z1925 109),(R u120 Z2867 120)⟩,⟨⟨(R u65 Z239 65),Z5247,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1209 23),(R Z7062 u16 16),(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2079,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R Z405 u88 88),(R Z6186 u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1403,(R (R Z7341 u16 16) u88 88),Z1403,Z1403⟩,(R u107 Z2277 107),Z3637⟩,⟨⟨(R u45 Z633 45),Z6618,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 Z1626 30),(R Z7667 u88 88),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u113 Z2549 113),(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5092 u14 14) u78 78) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z6904,Z1088,Z1088⟩,Z1973,(R u113 Z2930 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z5670 u96 96) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1301,Z7153,Z1301,Z1301⟩,(R u109 (R u107 Z2141 107) 109),Z3399⟩,⟨⟨Z500,Z6294,Z500,Z500⟩,⟨Z1442,(R Z7379 u16 16),Z1442,Z1442⟩,(R u109 Z2325 109),Z3756⟩,⟨⟨Z753,Z6725,Z753,Z753⟩,⟨Z1769,Z7797,Z1769,Z1769⟩,(R u113 Z2604 113),Z4422⟩⟩,⟨⟨⟨Z141,(R (R (R Z5128 u14 14) u78 78) u96 96),Z141,Z141⟩,⟨(R u30 Z1110 30),Z6941,(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z1992,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z347 u87 87),Z5974,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1325 30),Z7238,(R u30 Z1325 30),(R u30 Z1325 30)⟩,Z2205,Z3491⟩,⟨⟨(R u107 Z547 107),Z6394,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1513 u94 94),(R Z7430 u88 88),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R Z2456 u64 64),Z3811⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6771 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z1827 107),(R u120 (R u84 Z2673 84) 120),(R (R (R Z4763 u14 14) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4927 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R Z6822 u88 88),Z934,Z934⟩,Z1879,(R u120 Z2764 120)⟩,⟨⟨Z189,(R (R Z5159 u14 14) u78 78),Z189,Z189⟩,⟨(R u23 Z1153 23),Z6995,(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z2051,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z383,Z6118,Z383,Z383⟩,⟨Z1381,(R Z7324 u16 16),Z1381,Z1381⟩,(R (R u107 Z2241 107) u111 111),Z3598⟩,⟨⟨Z605,Z6522,Z605,Z605⟩,⟨Z1575,Z7608,Z1575,Z1575⟩,(R u113 Z2519 113),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5060 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1031 84),Z6863,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1943,(R u120 Z2872 120)⟩,⟨⟨(R Z268 u14 14),Z5437,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1276,(R Z7066 u16 16),Z1276,Z1276⟩,(R u120 Z2087 120),Z3323⟩,⟨⟨(R u65 Z440 65),Z6218,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z7351 u16 16),Z1411,Z1411⟩,(R u45 Z2301 45),Z3672⟩,⟨⟨(R u109 Z660 109),Z6654,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7674 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2553 113),(R (R (R Z4151 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5096 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1093,(R Z6919 u16 16),Z1093,Z1093⟩,Z1980,Z2946⟩,⟨⟨(R Z299 u78 78),(R Z5711 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1306,Z7164,Z1306,Z1306⟩,Z2177,Z3432⟩,⟨⟨(R Z507 u78 78),Z6318,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1466,(R Z7385 u16 16),Z1466,Z1466⟩,Z2329,Z3761⟩,⟨⟨Z764,Z6738,Z764,Z764⟩,Z1774,(R u113 Z2616 113),Z4596⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5132 u14 14) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1114,(R Z6959 u88 88),Z1114,Z1114⟩,Z2006,Z2999⟩,⟨⟨(R Z352 u87 87),Z6006,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1337,(R Z7294 u16 16),Z1337,Z1337⟩,(R u43 Z2214 43),Z3498⟩,⟨⟨(R u107 Z556 107),Z6418,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1517 u94 94),Z7451,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R (R Z2460 u16 16) u64 64),Z3823⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6775 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1838,(R u113 Z2713 113),(R Z4849 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4981 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z970 84),Z6829,(R u84 Z970 84),(R u84 Z970 84)⟩,Z1886,Z2779⟩,⟨⟨(R u65 Z221 65),(R (R Z5166 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1157 23),Z7023,(R u23 Z1157 23),(R u23 Z1157 23)⟩,Z2058,(R u30 Z3176 30)⟩,⟨⟨Z392,Z6141,Z392,Z392⟩,⟨Z1385,(R Z7328 u16 16),Z1385,Z1385⟩,(R u43 Z2247 43),Z3613⟩,⟨⟨Z612,Z6554,Z612,Z612⟩,⟨(R u23 Z1583 23),Z7619,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u49 Z2524 49),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5064 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z6872,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,Z1959,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z276,(R Z5588 u96 96),Z276,Z276⟩,⟨Z1283,Z7075,Z1283,Z1283⟩,(R Z2097 u112 112),Z3357⟩,⟨⟨Z475,(R Z6242 u16 16),Z475,Z475⟩,⟨Z1419,(R Z7360 u16 16),Z1419,Z1419⟩,(R u45 Z2312 45),Z3694⟩,⟨⟨Z724,Z6690,Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7682 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2557 113),(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5116 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1098,(R Z6926 u16 16),Z1098,Z1098⟩,Z1984,(R u60 Z2959 60)⟩,⟨⟨(R u23 Z310 23),(R (R Z5756 u96 96) u112 112),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u30 Z1312 30),(R Z7178 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,Z2197,Z3439⟩,⟨⟨(R Z511 u78 78),Z6338,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1472 30),(R Z7411 u88 88),(R u30 Z1472 30),(R u30 Z1472 30)⟩,(R u45 Z2334 45),Z3765⟩,⟨⟨(R Z775 u111 111),Z6754,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1780,(R u60 Z2636 60),(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨Z174,(R (R Z5139 u14 14) u78 78),Z174,Z174⟩,⟨Z1131,Z6965,Z1131,Z1131⟩,Z2021,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z357,Z6042,Z357,Z357⟩,⟨Z1347,(R Z7300 u16 16),Z1347,Z1347⟩,(R u43 Z2224 43),Z3517⟩,⟨⟨Z579,Z6434,Z579,Z579⟩,⟨(R u30 Z1523 30),Z7476,(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R u49 Z2505 49),Z3854⟩,⟨⟨(R Z904 u20 20),(R Z6781 u88 88),(R Z904 u20 20),(R Z904 u20 20)⟩,Z1849,(R u113 Z2720 113),(R (R Z4904 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22970 ok22970)
