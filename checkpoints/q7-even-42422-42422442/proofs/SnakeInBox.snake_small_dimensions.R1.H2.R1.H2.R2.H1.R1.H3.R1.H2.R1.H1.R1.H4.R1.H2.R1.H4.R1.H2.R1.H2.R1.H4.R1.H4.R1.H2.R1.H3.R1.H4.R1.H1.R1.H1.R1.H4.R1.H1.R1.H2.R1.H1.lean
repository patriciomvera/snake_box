import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s29671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 9371702681051725103134) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094124077) (lf 1071972721200316458) (lf 4094124077) (lf 4094124077)) (node (lf 1663131) (lf 882786899415564308) (lf 1663131) (lf 1663131))) (node (node (lf 110512261111943) (lf 3244397) (lf 110512261111943) (lf 110512261111943)) (node (lf 8633913991695749628042) (lf 11275272232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 97926681115943859833552900) (lf 738665114269679624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 6567806593440074252326) (lf 15906676933) (lf 15906676933))) (node (node (lf 139279) (lf 13423108168) (lf 139279) (lf 139279)) (node (lf 3154452497) (lf 8265069186607118663734) (lf 3154452497) (lf 3154452497)) (node (lf 130306960662733) (lf 1098968476816801804) (lf 130306960662733) (lf 130306960662733)) (node (lf 13503584176538450182190) (lf 855777396279197738) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3959676955) (lf 1143993478645547024) (lf 3959676955) (lf 3959676955)) (node (lf 100617327796375) (lf 123159127523406) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 6567779558648170446862) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056315) (lf 7674728343549600366652) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 9371783745845017919518) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148527) (lf 950362887816708152) (lf 34638576148527) (lf 34638576148527)) (node (lf 778271) (lf 6567806592340562624548) (lf 778271) (lf 778271))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 7315365933) (lf 112161729380396) (lf 7315365933) (lf 7315365933)) (node (lf 15503777927) (lf 8560117987306438590472) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 8560118003799113007142) (lf 16040911047) (lf 16040911047))) (node (node (lf 13959831694) (lf 5829855753602429288464) (lf 13959831694) (lf 13959831694)) (node (lf 7718002739) (lf 123157785346106) (lf 7718002739) (lf 7718002739)) (node (lf 131405666967695) (lf 882798990016725004) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372022478413690945710) (lf 7231952437086679138354) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120958896783508) (lf 9664659472) (lf 120958896783508) (lf 120958896783508)) (node (lf 66524816023607) (lf 950373879711924232) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 7674674275065304383502) (lf 1777863) (lf 1777863)) (node (lf 140204310388927) (lf 9003083069142965534782) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 8265060166213724373022) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200551866543) (lf 1098994320709419076) (lf 140200551866543) (lf 140200551866543)) (node (lf 106994141370981130044981282) (lf 8707664933691781955620) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 878288798956634136) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 918829986595995694) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 8707800026287440527368) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638012073) (lf 936839990548758566) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108257235077) (lf 86871082516496) (lf 117108257235077) (lf 117108257235077)) (node (lf 3422855189) (lf 13825065024) (lf 3422855189) (lf 3422855189)) (node (lf 44535388905489) (lf 1044936275599491084) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315699) (lf 9003056040948131495986) (lf 16846315699) (lf 16846315699))) (node (node (lf 6509813777) (lf 756688308335345688) (lf 6509813777) (lf 6509813777)) (node (lf 101717040758936) (lf 950352989795991572) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973385241) (lf 1098956382994857998) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 1071984263253835880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 8264961092519480180776) (lf 1400875) (lf 1400875)) (node (lf 4362575929) (lf 1062924286097981448) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 846766898489557028) (lf 1876069) (lf 1876069))) (node (node (lf 113811198697611) (lf 13087637548) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384971431) (lf 9371954891426951331886) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772278987) (lf 738671705165299724) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 7010591503803715354666) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 8264925050528321617936) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 1008916275747618888) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085524113) (lf 1062957271447273484) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880247) (lf 8560172056890246201400) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351717) (lf 9371846792941266337816) (lf 1351717) (lf 1351717)) (node (lf 138001394393267) (lf 1098994318561935396) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007699) (lf 9002776801278559600660) (lf 1007699) (lf 1007699)) (lf 3522847)))) (node (node (node (node (lf 548871) (lf 3211569) (lf 548871) (lf 548871)) (node (lf 100616656707719) (lf 783713200876404766) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685099180) (lf 93467079073834) (lf 12685099180) (lf 12685099180)) (node (lf 6510321749) (lf 9003074038853966594068) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001325701) (lf 3162479) (lf 92919001325701) (lf 92919001325701)) (node (lf 3020251149) (lf 95669054717996) (lf 3020251149) (lf 3020251149)) (node (lf 117111747289221) (lf 9002758780282980319240) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8560054953404329705510) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 13691805772) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362444817) (lf 9371954895824997842998) (lf 4362444817) (lf 4362444817)) (node (lf 1062970472298815690) (lf 828753594659684364) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17114718443) (lf 882798994043469866) (lf 17114718443) (lf 17114718443))) (node (node (lf 1532059) (lf 109960827043856) (lf 1532059) (lf 1532059)) (node (lf 9076653869361651925158) (lf 14228062292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 6789149494732342476814) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816699) (lf 9003056046445689634876) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 954849988058808350) (lf 7046766631) (lf 7046766631)) (node (lf 69823216705583) (lf 1098994319904112696) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826975) (lf 7674611236765148987428) (lf 1826975) (lf 1826975))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 1008900882584829996) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 7674692286165279014920) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 7674692302657953431590) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 8264825971336519286800) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 927851479636181056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125297862) (lf 93467078639628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709713) (lf 9002839868166017318962) (lf 15906709713) (lf 15906709713))) (node (node (lf 86441664369572064459407374) (lf 7379409281792660979736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8120705081) (lf 116008409006092) (lf 8120705081) (lf 8120705081)) (node (lf 2023635) (lf 7231970431693979353102) (lf 2023635) (lf 2023635)) (node (lf 1148553160883421374) (lf 9003056050843736145988) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 116558836432926) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551833759) (lf 1099008065611399276) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 6936804524210208047140) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 107212585238552) (lf 43433863667727) (lf 43433863667727)) (node (lf 7449468971) (lf 11677466670) (lf 7449468971) (lf 7449468971)) (node (lf 128107132035209) (lf 9003056017858387312648) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 9003074048749571244070) (lf 7315742763) (lf 7315742763))) (node (node (lf 1677910023) (lf 756683906530738192) (lf 1677910023) (lf 1677910023)) (node (lf 4094107669) (lf 1144030862041055296) (lf 4094107669) (lf 4094107669)) (node (lf 12396644407632502259728) (lf 855787287454646284) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121131093) (lf 1071954576439885874) (lf 8121131093) (lf 8121131093))) (node (node (lf 6510092313) (lf 8264961083723387158552) (lf 6510092313) (lf 6510092313)) (node (lf 34638710399019) (lf 1004393987374891044) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 6789140490831622602772) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 1099009159552991342) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 954855485616947240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 532537) (lf 6567680476157833232392) (lf 532537) (lf 532537)) (node (lf 7047258149) (lf 9002893903664964468772) (lf 7047258149) (lf 7047258149))) (node (node (lf 113811198828687) (lf 11678277678) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105872015) (lf 8264979114614571089974) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 936830091722391564) (lf 1679437) (lf 1679437)) (node (lf 1639370194860736556) (lf 9002839863767970807850) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 101715094462613) (lf 100065222246416) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091763) (lf 1144024264971583560) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728595) (lf 114357799878668) (lf 1728595) (lf 1728595)) (node (lf 1144050111280365750) (lf 8781587028970692018232) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 95119098552453) (lf 954846691940007960) (lf 95119098552453) (lf 95119098552453)) (node (lf 105015911211163) (lf 950352991003951142) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827037) (lf 8707664924895688933396) (lf 1827037) (lf 1827037)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 1138821) (lf 1138821)) (node (lf 127005875298439) (lf 819741997895434270) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356244511) (lf 950367285460631602) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 6567788577942053109796) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964965) (lf 7527172396562072010796) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670170696942895236) (lf 8707628889501600137224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 6789203551122010554406) (lf 7986815079) (lf 7986815079))) (node (node (lf 139273) (lf 123158389522528) (lf 139273) (lf 139273)) (node (lf 1369119578441187344) (lf 12482773050) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 61028331806735) (lf 1062940778772611084) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911055) (lf 8781695107665167712298) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627475) (lf 9371864802941729341456) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 17046683768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 6789167509130851991566) (lf 729159) (lf 729159)) (node (lf 2089087) (lf 9003083068043453907004) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 1144001175226941470) (lf 2751766537) (lf 2751766537)) (node (lf 69823216672799) (lf 950367286131720252) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764496) (lf 9002776810074652622884) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 909820593553129611) (lf 878285499884830736) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 130304812884139) (lf 6863008546213539004462) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729796874249) (lf 846751505326768136) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004648) (lf 846767998001184806) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7748434236364146507923) (lf 6346391609265000529936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 13422362688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 1044932977064558604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15973810384) (lf 8781505960878864318514) (lf 15973810384) (lf 15973810384))) (node (node (lf 999903581552459926) (lf 8264852997332330070040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953443865) (lf 122606955347980) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023623) (lf 8781496933888400261134) (lf 2023623) (lf 2023623)) (node (lf 70927023611969) (lf 1098986069808808004) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 10604183582) (lf 128105521160357) (lf 128105521160357)) (node (lf 1144019321196298398) (lf 639585914816921608) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892547) (lf 8707691955289546227748) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387275) (lf 954870333990141982) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228243471) (lf 900815591039369262) (lf 4228243471) (lf 4228243471)) (node (lf 8560262138234951729288) (lf 1098953084459974664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 6789203553321033809962) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 7379472327789397770256) (lf 10671562903) (lf 10671562903)) (node (lf 7852204053) (lf 983104) (lf 7852204053) (lf 7852204053)) (node (lf 15101206735) (lf 1062952873400696844) (lf 15101206735) (lf 15101206735)) (node (lf 134706416615636) (lf 8560136028093227171896) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 303139) (lf 918817891968090136) (lf 303139) (lf 303139)) (node (lf 94905178124558541550665770) (lf 1004400584444756004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 9002749779680795328532) (lf 14564368537) (lf 14564368537)) (lf 3178765))) (node (node (node (lf 79791760605864921497911300) (lf 3228003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 1144006672785080360) (lf 102815948431499) (lf 102815948431499)) (node (lf 565315) (lf 7674512142180183867400) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9002947946860493013028) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600842271574581174406) (lf 12483584058) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1071961176664260774) (lf 100063611715638) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 765702099425329164) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 8560136020396645777450) (lf 15906726061) (lf 15906726061))) (node (node (lf 119309428007049) (lf 102264245534736) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015777091751) (lf 116561923440716) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 1099008059235991564) (lf 1990867) (lf 1990867)) (node (lf 66528306077753) (lf 1044936277210497080) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1026915284316102818) (lf 10201530392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7010609527555859234970) (lf 950357389318963242) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810587) (lf 8707691946493453205524) (lf 1810587) (lf 1810587)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 7527109338470707314718) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956087) (lf 1098994319501459506) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810637) (lf 8560036937906308562980) (lf 1810637) (lf 1810637))) (node (node (lf 7379454317793297612932) (lf 3449251) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094009381) (lf 109962706092076) (lf 4094009381) (lf 4094009381)) (node (lf 13893181639) (lf 801715509052981256) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 801732001727397926) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059465) (lf 1335416) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 8265060181606887161914) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 801734195516096524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 1062942979138617386) (lf 16040714415) (lf 16040714415))) (node (node (lf 12617728148) (lf 116557896908816) (lf 12617728148) (lf 12617728148)) (node (lf 3825655833) (lf 1004393985495842824) (lf 3825655833) (lf 3825655833)) (node (lf 974871) (lf 8781451897892126474254) (lf 974871) (lf 974871)) (node (lf 115457138711704186097745982) (lf 882809989159747646) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 900806794946347038) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015911309487) (lf 122608164012092) (lf 105015911309487) (lf 105015911309487)) (node (lf 843877) (lf 7010564478907416199204) (lf 843877) (lf 843877))) (node (node (lf 81000834017446539126980612) (lf 1008913528579162128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129753983303844) (lf 837765192497971246) (lf 129753983303844) (lf 129753983303844)) (node (lf 128106595147973) (lf 7674728314962298044424) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 9002893904764476096550) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235091) (lf 7526983229984559317008) (lf 117108257235091) (lf 117108257235091)) (node (lf 7852204083) (lf 13690830912) (lf 7852204083) (lf 7852204083)) (node (lf 44535523155985) (lf 97865125216268) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 882803392089980978) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080579601) (lf 6715371531134182948888) (lf 2080579601) (lf 2080579601)) (node (lf 101717040758936) (lf 134154579509260) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777753) (lf 855762003116408846) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 1071971069114302544) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 7527055300772736909352) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 4362592313) (lf 846751500762972168) (lf 4362592313) (lf 4362592313)) (node (lf 1925283) (lf 7231970443788607258660) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 13087522846) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049810471) (lf 8265096203806836424750) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 846754799297871884) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 8707664936990316838954) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 6715398548333900709904) (lf 12282159251) (lf 12282159251)) (node (lf 7852040213) (lf 8265069196502723313736) (lf 7852040213) (lf 7852040213)) (node (lf 15101206733) (lf 1044939574134423564) (lf 15101206733) (lf 15101206733)) (node (lf 8121147447) (lf 846777893605834808) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351843) (lf 10201071640) (lf 1351843) (lf 1351843)) (node (lf 105016045559979) (lf 1044951123033391140) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008925627771322520) (lf 747678910594203668) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3293453))) (node (node (node (lf 84122371432583) (lf 3228009) (lf 84122371432583) (lf 84122371432583)) (node (lf 6862972516324592599178) (lf 8265060171711282511912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1613893) (lf 6789140484234552836104) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1062939680603734052) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973581) (lf 13087211584) (lf 1140973581) (lf 1140973581)) (node (lf 3154485289) (lf 900819989085880374) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323595) (lf 855774093314916364) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 846770197024440362) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7969822186296669536392) (lf 927820693310537744) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802102669479) (lf 13691191372) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 6051198666989325418510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445950943288) (lf 1098979472739041336) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 30239724216359) (lf 756691603112132638) (lf 30239724216359) (lf 30239724216359)) (node (lf 9224218816401005428890) (lf 950367284923760682) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 9002857866071852417044) (lf 1728715) (lf 1728715)) (lf 3309863))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 94568603549726) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575917) (lf 1098994318964588586) (lf 4362575917) (lf 4362575917)) (node (lf 2056347) (lf 8560226080294565445652) (lf 2056347) (lf 2056347))) (node (node (lf 84122371432581) (lf 3260781) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 6789149491433807593480) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 6789167522324991524902) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435957263) (lf 13423370312) (lf 5435957263) (lf 5435957263)) (node (lf 4362461201) (lf 116560447045686) (lf 4362461201) (lf 4362461201)) (node (lf 130306960629957) (lf 90168543707148) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503516619794991923246) (lf 8560172049193664806954) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302683) (lf 7527172381168909221904) (lf 1302683) (lf 1302683)) (node (lf 105015642742935) (lf 1008922872817385556) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206549) (lf 6936714440123032567822) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833403) (lf 8781532987974186729532) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 900806791725056030) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148511) (lf 1004407182856798264) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843423) (lf 6789167521225479897124) (lf 1843423) (lf 1843423))) (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 7315234829) (lf 8265069181109560524844) (lf 7315234829) (lf 7315234829)) (node (lf 8486430125394151096454) (lf 9002839845076273135624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 9002839861568947552294) (lf 16040911015) (lf 16040911015))) (node (node (lf 114358941237384) (lf 684626312492679184) (lf 114358941237384) (lf 114358941237384)) (node (lf 92487031319406406267060242) (lf 9371954898024021098554) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 113813078204559) (lf 1044928579017981964) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960233) (lf 8560118010396182773810) (lf 16040960233) (lf 16040960233))) (node (node (lf 14765490324) (lf 139647641436176) (lf 14765490324) (lf 14765490324)) (node (lf 66524279136281) (lf 1004417075240370184) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 8560117990604973473806) (lf 2023641) (lf 2023641)) (node (lf 1148555360443678942) (lf 1071961173509652542) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 112160789856286) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551866527) (lf 122609506189392) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 8781451909986754379812) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 878294296514854936) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154468903) (lf 927837185984954414) (lf 3154468903) (lf 3154468903)) (node (lf 128107668906181) (lf 8781587002582412951560) (lf 128107668906181) (lf 128107668906181)) (node (lf 1049465172316979368) (lf 8781695105466144456742) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295408773) (lf 9371657637358869921808) (lf 14295408773) (lf 14295408773)) (node (lf 7852154917) (lf 1008922871206674496) (lf 7852154917) (lf 7852154917)) (node (lf 53331750395921) (lf 1062950674377408524) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 1044932978675613746) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6510092319) (lf 94568200896536) (lf 6510092319) (lf 6510092319)) (node (lf 12416516248) (lf 950367283447365652) (lf 12416516248) (lf 12416516248)) (node (lf 6510288969) (lf 6125057704176870785044) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 1099005861018108008) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 819747499211669544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 532541) (lf 74775380721672) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 8781505953182282924068) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911367) (lf 107214061174830) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105904783) (lf 11677925422) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893197963) (lf 765693303332175884) (lf 13893197963) (lf 13893197963)) (node (lf 59930564993069) (lf 7674674290458467172394) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 31337759285257) (lf 95667175669776) (lf 31337759285257) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 123158724870216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 1098986069003108364) (lf 14027399313) (lf 14027399313)) (node (lf 17114783975) (lf 9002893914660080746552) (lf 17114783975) (lf 17114783975))) (node (node (lf 3020234789) (lf 918817894920978456) (lf 3020234789) (lf 3020234789)) (node (lf 103916399583387) (lf 1099000915631702052) (lf 103916399583387) (lf 103916399583387)) (node (lf 679963) (lf 765693309103718420) (lf 679963) (lf 679963)) (lf 3244321)))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 127005875314855) (lf 8264925058224903012382) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564735) (lf 122606956052522) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1062930884510711828) (lf 6510321741) (lf 6510321741))) (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315234859) (lf 100067101294636) (lf 7315234859) (lf 7315234859)) (node (lf 8412670172896167502018) (lf 747672313524437000) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 8707628905994274553894) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 139277) (lf 13826023502) (lf 139277) (lf 139277)) (node (lf 4362412049) (lf 12214796342) (lf 4362412049) (lf 4362412049)) (node (lf 1062970472097464516) (lf 846767993437601804) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943823) (lf 8560226092389193351210) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671579283) (lf 9371846788543219826704) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925142) (lf 15033368672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 6936723447322287325198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315707) (lf 1044938476233752636) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 1008893184392560670) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823216705567) (lf 1099000916973879352) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 8560054952304818077732) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723149) (lf 123156845821996) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729796874309) (lf 8560136001704948105224) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 8560136018197622521894) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 684626316250775568) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322978) (lf 954873077803057216) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191291231262545068174) (lf 828760191729549324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15973843176) (lf 828760196561436722) (lf 15973843176) (lf 15973843176))) (node (node (lf 105014032031887) (lf 7526983234382605828120) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825541145) (lf 116009482878988) (lf 3825541145) (lf 3825541145)) (node (lf 1728663) (lf 7674692289463813898254) (lf 1728663) (lf 1728663)) (node (lf 9408965512754617893054) (lf 1044942874280263748) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 882795696851320965) (lf 3211601) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 128105521160359) (lf 1008893186003435550) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551768223) (lf 130856850030702) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876131) (lf 7231952429390097743908) (lf 1876131) (lf 1876131))) (node (node (lf 81604190059559036492267526) (lf 10939990040) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4228243495) (lf 1144009971319963694) (lf 4228243495) (lf 4228243495)) (node (lf 8560262142083443769540) (lf 1044909888931430408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 1062940780115361830) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 7527028265980833103888) (lf 3691192343) (lf 3691192343)) (node (lf 7852236857) (lf 123153356161088) (lf 7852236857) (lf 7852236857)) (node (lf 12396644407632368042000) (lf 882808885621522444) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 134706416615636) (lf 1098976174204158002) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6510092305) (lf 819738703118647320) (lf 6510092305) (lf 6510092305)) (node (lf 33539064487979) (lf 950352990869733412) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 6936714443421567451156) (lf 8120901657) (lf 8120901657)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 1008898681950699560) (lf 102816082665643) (lf 102816082665643)) (node (lf 8657575993) (lf 6936615357632695353352) (lf 8657575993) (lf 8657575993)) (node (lf 7852630117) (lf 882795695508586532) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600770206283894702214) (lf 13087653934) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458746023) (lf 9371783759039157452854) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 1062930883167813644) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 828755798514925610) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715094446217) (lf 9371765723749927010320) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957927) (lf 139651399532616) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 1062977062656868364) (lf 696403) (lf 696403)) (node (lf 66528440295481) (lf 936849886153408568) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125905692598437) (lf 116558433779736) (lf 125905692598437) (lf 125905692598437)) (node (lf 138001528610987) (lf 1004403883113906214) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 9002812830075578630164) (lf 1810643) (lf 1810643)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 8264961087021922041886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956091) (lf 1044951123972915250) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843421) (lf 6789149506826970382372) (lf 1843421) (lf 1843421))) (node (node (lf 6198790635083801870468) (lf 3375481) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898317) (lf 7600959372857044434988) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412670172895966150788) (lf 9002776794681489833992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 8560090982201348735014) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957257) (lf 15033720928) (lf 5435957257) (lf 5435957257)) (node (lf 1369129474180087824) (lf 1144016568389730362) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 100949364644900102929465414) (lf 1071947978161569804) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 9003056036550084984874) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627467) (lf 927820696129224720) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 116009886015530) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 6936741461720796839950) (lf 974937) (lf 974937)) (node (lf 70927023726655) (lf 1071960073998024764) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 7527172388865490616350) (lf 7046766629) (lf 7046766629)) (node (lf 69823216607263) (lf 1044951124644003900) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013431976714764496) (lf 765702105196740644) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42334217707533) (lf 878288798419763216) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884133) (lf 819750793988456494) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485877828) (lf 7674701293364533772296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282128667113555558440) (lf 9002866883166711824422) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 6862900443329807499280) (lf 1220629) (lf 1220629)) (node (lf 4094107699) (lf 927853678659469376) (lf 4094107699) (lf 4094107699)) (node (lf 1712209) (lf 1062947375842476044) (lf 1712209) (lf 1712209)) (node (lf 15839592656) (lf 9002866889763781591090) (lf 15839592656) (lf 15839592656))) (node (node (lf 999903581552459918) (lf 711652312061558808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 66524816023593) (lf 116010422517772) (lf 66524816023593) (lf 66524816023593)) (node (lf 1630359) (lf 846754803861651470) (lf 1630359) (lf 1630359)) (node (lf 70926620958785) (lf 9003056057440805912656) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 7527046293573482151976) (lf 128104447385737) (lf 128104447385737)) (node (lf 1144019321196232862) (lf 747672307484426248) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892515) (lf 8781478931584518651940) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365063) (lf 1008913529518686238) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600047) (lf 109962840309806) (lf 7449600047) (lf 7449600047)) (node (lf 8560262142083443769480) (lf 747675606019325964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 7010564482205951082538) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 7527046280379342618640) (lf 10268893319) (lf 10268893319)) (node (lf 4093943829) (lf 17046683712) (lf 4093943829) (lf 4093943829)) (node (lf 123709085573265) (lf 1071960072789655564) (lf 123709085573265) (lf 123709085573265)) (node (lf 134706416615636) (lf 8707709980683172020280) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 319523) (lf 927825091357048856) (lf 319523) (lf 319523)) (node (lf 94905178124558541550665754) (lf 950360687451242532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272265) (lf 738671711339446292) (lf 15101272265) (lf 15101272265)) (lf 3195149))) (node (node (node (lf 79791760605869319544422404) (lf 3342691) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 7822320299542938452008) (lf 129205167038635) (lf 129205167038635)) (node (lf 1614019) (lf 666607520231620616) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 936838891037130788) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600842271574514024582) (lf 13087752250) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071952929991475342) (lf 12214337590) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947140) (lf 801730896981164044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 8707709972986590625834) (lf 15906676941) (lf 15906676941))) (node (node (lf 828746454143238280) (lf 9371783738148436525072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015777091735) (lf 1008918474770874444) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 129750962896908) (lf 1728659) (lf 1728659)) (node (lf 70926621024313) (lf 9003074058645175894072) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 8412490009117514285188) (lf 139648178307096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9224227824150620029098) (lf 950360687853895722) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827019) (lf 9002839851673342902292) (lf 1827019) (lf 1827019)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 7822257243650597011486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356146207) (lf 1099000916571226162) (lf 35738356146207) (lf 35738356146207)) (node (lf 794719) (lf 8781397866791225835556) (lf 794719) (lf 794719))) (node (node (lf 7379454317793767399558) (lf 3506553) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3020201997) (lf 7600977387255553949740) (lf 3020201997) (lf 3020201997)) (node (lf 15503794375) (lf 6936804508817045258248) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 6936804525309719674918) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731948680) (lf 1597560) (lf 9731948680) (lf 9731948680)) (node (lf 3959873587) (lf 8265069188806141919290) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644899552838074382) (lf 828755793682972684) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485231) (lf 9003083058147849257002) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14765211796) (lf 1008885489422041104) (lf 14765211796) (lf 14765211796)) (node (lf 8120639543) (lf 950352988990685192) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038938879508502) (lf 801718807587864590) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 115457138711701987074490430) (lf 936853184688291902) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 3825541129) (lf 109961766567966) (lf 3825541129) (lf 3825541129)) (node (lf 105015911309471) (lf 1044957721847988286) (lf 105015911309471) (lf 105015911309471)) (node (lf 876645) (lf 7231925407792333471780) (lf 876645) (lf 876645))) (node (node (lf 9887797121270329483274) (lf 107212048367632) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 129754989961386) (lf 8264979110216524578862) (lf 129754989961386) (lf 129754989961386)) (node (lf 110514274869385) (lf 9002893888271801679880) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257833) (lf 882796795020214310) (lf 15638257833) (lf 15638257833))) (node (node (lf 14295408787) (lf 7822131135164449013776) (lf 14295408787) (lf 14295408787)) (node (lf 4094058533) (lf 954876376337989696) (lf 4094058533) (lf 4094058533)) (node (lf 53331750412361) (lf 846777889042399244) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 8560226096787239862322) (lf 16846332147) (lf 16846332147))) (node (node (lf 4362330137) (lf 756688304577249304) (lf 4362330137) (lf 4362330137)) (node (lf 12416630952) (lf 14966325260) (lf 12416630952) (lf 12416630952)) (node (lf 6510288981) (lf 882783600880680974) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 1098992666878574672) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 8264925063722461151272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4362592313) (lf 855758700151930888) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 8560136017098110894116) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 918828887084204067) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026049810447) (lf 116559910174766) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 855761998686830604) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 9002812842170206535722) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546503) (lf 6862972500923845558288) (lf 10671546503) (lf 10671546503)) (node (lf 11363716799950966112276) (lf 113263120072776) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123709085556881) (lf 1062953972912341004) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800691) (lf 8781505964177399201848) (lf 8523800691) (lf 8523800691))) (node (node (lf 1368227) (lf 8265042148516679974936) (lf 1368227) (lf 1368227)) (node (lf 138001528627387) (lf 1044957720103157796) (lf 138001528627387) (lf 138001528627387)) (node (lf 761931) (lf 6567806583544469602324) (lf 761931) (lf 761931)) (lf 3326221))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695816810658) (lf 918826691014000680) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 46734412161093) (lf 6936714436824497684488) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 9003083054849314373668) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140973581) (lf 1335360) (lf 1140973581) (lf 1140973581)) (node (lf 4362461229) (lf 109963377180726) (lf 4362461229) (lf 4362461229)) (node (lf 130305886871749) (lf 936838887815544844) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 8560145027595900534826) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 972878684850667656) (lf 1008885487811166224) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105015642841255) (lf 139651667968076) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 666610818766503950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955258445950812216) (lf 7231979464182001549372) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88858040197222780681601030) (lf 7822176178857304195102) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9224227823600260169882) (lf 950373881993625642) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 846758102396534804) (lf 2056403) (lf 2056403)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 6715398556030482104350) (lf 96218610196615) (lf 96218610196615)) (node (lf 1423172670715281452) (lf 93467078975530) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 9224371956932425629850) (lf 936830094944108564) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92918464454789) (lf 3309933) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020251173) (lf 7527055302971760164908) (lf 3020251173) (lf 3020251173)) (node (lf 125907840344261) (lf 7674593206973476683784) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 6936741474914936373286) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140957193) (lf 1144024267454660680) (lf 1140957193) (lf 1140957193)) (node (lf 4362444841) (lf 1008906380142968886) (lf 4362444841) (lf 4362444841)) (node (lf 990906280989769924) (lf 765703198936973324) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503584176538449985582) (lf 8707746001783609655338) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269907) (lf 7600959357463881646096) (lf 1269907) (lf 1269907)) (node (lf 135802505322663) (lf 123159530176596) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 9002749776382260445198) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 882808889648119868) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 918821190502973470) (lf 3825541159) (lf 3825541159)) (node (lf 69823216705591) (lf 1044957721445335096) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 6936741473815424745508) (lf 1827023) (lf 1827023))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 33538124849165) (lf 113261241024556) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 828737106817253384) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 828753599491670054) (lf 16577781927) (lf 16577781927))) (node (node (lf 13959831688) (lf 7379382255796850196496) (lf 13959831688) (lf 13959831688)) (node (lf 133603213631667) (lf 12483231802) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 1062942977795899404) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960209) (lf 8707691962986127622194) (lf 16040960209) (lf 16040960209))) (node (node (lf 1302559) (lf 6198817661073102192664) (lf 1302559) (lf 1302559)) (node (lf 4362543145) (lf 1044951121154342920) (lf 4362543145) (lf 4362543145)) (node (lf 1777815) (lf 8707691943194918322190) (lf 1777815) (lf 1777815)) (node (lf 1148555360443547838) (lf 1098982771273924670) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 113260301500446) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015642808479) (lf 1099005866588143720) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925349) (lf 9002812838871671652388) (lf 1925349) (lf 1925349))) (node (node (lf 43432789811215) (lf 878301993096364056) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228243499) (lf 954858784151830574) (lf 4228243499) (lf 4228243499)) (node (lf 128106595131529) (lf 9002947931467330224136) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 9003056034351061729318) (lf 1925227) (lf 1925227))) (node (node (lf 954846693886673028) (lf 6346436645261274316816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852154901) (lf 116556286296128) (lf 7852154901) (lf 7852154901)) (node (lf 53331750363153) (lf 1098979471933243404) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 9003074055346641010738) (lf 2007157) (lf 2007157))) (node (node (lf 4362280977) (lf 8264925054926368129048) (lf 4362280977) (lf 4362280977)) (node (lf 1531963) (lf 1062965520469164052) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 6272631656766815633428) (lf 8120967257) (lf 8120967257)) (node (lf 3178761) (lf 1071986462277091436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 100066832859176) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8657575997) (lf 5460875831733246869512) (lf 8657575997) (lf 8657575997)) (node (lf 7852597349) (lf 9002866882067200196644) (lf 7852597349) (lf 7852597349))) (node (node (lf 113810124955783) (lf 900815593925050414) (lf 113810124955783) (lf 113810124955783)) (node (lf 131404458746027) (lf 139649654702126) (lf 131404458746027) (lf 131404458746027)) (node (lf 15772246155) (lf 801722100888010764) (lf 15772246155) (lf 15772246155)) (node (lf 1639370194860933164) (lf 8560118005998136262698) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 3825410057) (lf 6863008529720864587792) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730989123407855654) (lf 9371954905720602493000) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206673) (lf 107760730013708) (lf 15101206673) (lf 15101206673)) (node (lf 17114783927) (lf 882806690624864312) (lf 17114783927) (lf 17114783927))) (node (node (lf 6778331173) (lf 112160387203096) (lf 6778331173) (lf 6778331173)) (node (lf 138001394393259) (lf 116009483632676) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007691) (lf 6789203541226405904404) (lf 1007691) (lf 1007691)) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127004935774343) (lf 9371729702649489375262) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356244535) (lf 950360688390766642) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 1098959681529741332) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187435657) (lf 3342703) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538124898341) (lf 102266124582956) (lf 33538124898341) (lf 33538124898341)) (node (lf 7822338331541218279556) (lf 6936741458422261956616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 9002776811174164250662) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 14228414548) (lf 5435957261) (lf 5435957261)) (node (lf 11215908652483279650832) (lf 918836583665762362) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1062970472298815684) (lf 882796790993436684) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040943791) (lf 936842189572014122) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671579275) (lf 8265060158517142978576) (lf 10671579275) (lf 10671579275)) (node (lf 9076626847213796245654) (lf 1144037459111116896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 9002758783581515202574) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250171) (lf 9003074060844199149628) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 86869472182302) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638307647519) (lf 116010825809976) (lf 34638307647519) (lf 34638307647519)) (node (lf 8657838161) (lf 8707628904894762926116) (lf 8657838161) (lf 8657838161))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 11543707692) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120437257) (lf 8707709954294892953608) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 8707709970787567370278) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013723795) (lf 83572547584016) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177395601554) (lf 1008916274136809536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125297806) (lf 855781789896425484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130857723298000) (lf 9002857882564526833714) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 105014031999119) (lf 7600770210677578252312) (lf 105014031999119) (lf 105014031999119)) (node (lf 8120639529) (lf 122606552645644) (lf 8120639529) (lf 8120639529)) (node (lf 2023647) (lf 8560136005003482988558) (lf 2023647) (lf 2023647)) (node (lf 70927023808609) (lf 1062957272789778500) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1105927) (lf 3293521) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 123155906297886) (lf 128104447402121) (lf 128104447402121)) (node (lf 860289795624386718) (lf 134154579607668) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1925351) (lf 7674674287159932289060) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723245044590043146) (lf 13087473688) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 3154436111) (lf 7822320302841473335342) (lf 3154436111) (lf 3154436111)) (node (lf 7969930299079227113608) (lf 1062924287440945160) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 9003083055948826001446) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 8264898028930557345808) (lf 3691241495) (lf 3691241495)) (node (lf 3825508373) (lf 15033172032) (lf 3825508373) (lf 3825508373)) (node (lf 14027448525) (lf 936852081955274764) (lf 14027448525) (lf 14027448525)) (node (lf 16443654372) (lf 7010609525898806263864) (lf 16443654372) (lf 16443654372))) (node (node (lf 1297071879068254224) (lf 100065759117336) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 34638576115755) (lf 1004396186398179364) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 7010501419716539875348) (lf 15101272277) (lf 15101272277)) (lf 3293449))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218878664843) (lf 92367030321192) (lf 96218878664843) (lf 96218878664843)) (node (lf 8657575993) (lf 7674485120582419595272) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 8560226089090658467876) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600842263877932630150) (lf 107214866481210) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 954863182198341686) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 1098959680723648524) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639370194458083372) (lf 7231970447087142141994) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 119307280490633) (lf 837748699823554576) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107957911) (lf 113263388508236) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 1099005860212703244) (lf 1745107) (lf 1745107)) (node (lf 70926621122665) (lf 8781695115361749106744) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 125905424130181) (lf 1008889887468552216) (lf 125905424130181) (lf 125905424130181)) (node (lf 102816351084699) (lf 1098994318696153126) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 801722106122747924) (lf 1810635) (lf 1810635)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 9371765731446508404766) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356211759) (lf 1044957721042681906) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 6936723459416915230756) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723179) (lf 7822320301741961707564) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302198343) (lf 765686712033951752) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 8781451911086266007590) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957257) (lf 15033983072) (lf 5435957257) (lf 5435957257)) (node (lf 1369129474180055056) (lf 8265042167208377647162) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 100948774286038799349235726) (lf 1098969576328445964) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718415) (lf 1044928580629102634) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684845205) (lf 113259361976336) (lf 12684845205) (lf 12684845205)) (node (lf 4362543159) (lf 950349690455752712) (lf 4362543159) (lf 4362543159)) (node (lf 729111) (lf 8560054940210190172174) (lf 729111) (lf 729111)) (node (lf 115457138711704186634747998) (lf 1098981671762296892) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 7600959365160463040542) (lf 31338833158153) (lf 31338833158153)) (node (lf 96111964126363120197550110) (lf 1062965523153518652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709958095064) (lf 6789203550022498926628) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9887652990688889487364) (lf 107212047908880) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103365704237220) (lf 7379517380278345973806) (lf 103365704237220) (lf 103365704237220)) (node (lf 99135164195684672269221896) (lf 8560145008904202862600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757367775272) (lf 855775197255942182) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5704458261) (lf 711647910256951312) (lf 5704458261) (lf 5704458261)) (node (lf 3825623077) (lf 1008918473160097856) (lf 3825623077) (lf 3825623077)) (node (lf 44535523156041) (lf 1071954575231434764) (lf 44535523156041) (lf 44535523156041)) (node (lf 1990771) (lf 855781794325708850) (lf 1990771) (lf 1990771))) (node (node (lf 999903581552427150) (lf 86871619387416) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 66524816023577) (lf 116010825220108) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023575) (lf 8560145012202737745934) (lf 2023575) (lf 2023575)) (node (lf 1729453183464112192) (lf 1044949471350030416) (lf 1729453183464112192) (lf 1729453183464112192)))) (node (node (node (lf 2617434119) (lf 3490133) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160329) (lf 94569274638376) (lf 128105521160329) (lf 128105521160329)) (node (lf 1144019320927797406) (lf 765686706262343688) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1990891) (lf 9002839860469435924516) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387271) (lf 107212987891742) (lf 96216999387271) (lf 96216999387271)) (node (lf 7449468943) (lf 8265060175009817395246) (lf 7449468943) (lf 7449468943)) (node (lf 8560262142083443753096) (lf 801718802353078284) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 7674647268860702900266) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 7600833256674315042832) (lf 12282175639) (lf 12282175639)) (node (lf 7852236837) (lf 918844283200045128) (lf 7852236837) (lf 7852236837)) (node (lf 14027448465) (lf 1098981670956531724) (lf 14027448465) (lf 14027448465)) (node (lf 16443539668) (lf 8781496956978144444472) (lf 16443539668) (lf 16443539668))) (node (node (lf 352291) (lf 1008889885857677336) (lf 352291) (lf 352291)) (node (lf 94905178124558541550600218) (lf 1004403882979688484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272217) (lf 6567788569145960087572) (lf 15101272217) (lf 15101272217)) (lf 3244301))) (node (node (node (lf 79791760605869320014209030) (lf 3178857) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129204227498123) (lf 8265042157312772997160) (lf 129204227498123) (lf 129204227498123)) (node (lf 1630403) (lf 6125057697579801018376) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1044925282094219300) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187857) (lf 123156241842240) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 1144014369366474806) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344237589254090412032012) (lf 828752495148040204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 8781496949281563050026) (lf 15906676909) (lf 15906676909))) (node (node (lf 972861642219094152) (lf 900799095143661584) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505339063) (lf 123158993305676) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 130850474541068) (lf 1744981) (lf 1744981)) (node (lf 66527500640313) (lf 1062950675720011832) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1026913085091496068) (lf 6420223629252828135454) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9224227824150620029082) (lf 950362886877184042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056415) (lf 828743703887020052) (lf 2056415) (lf 2056415)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 837756400163045406) (lf 1384489) (lf 1384489)) (node (lf 69823350956079) (lf 116010423156786) (lf 69823350956079) (lf 69823350956079)) (node (lf 778319) (lf 9002758795676143108132) (lf 778319) (lf 778319))) (node (node (lf 7379454317793767399556) (lf 3187075) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7315234853) (lf 8265060173910305767468) (lf 7315234853) (lf 7315234853)) (node (lf 13490512007) (lf 7010591485112017682440) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 7010591501604692099110) (lf 15638257863) (lf 15638257863))) (node (node (lf 114358941237384) (lf 139651063988344) (lf 114358941237384) (lf 114358941237384)) (node (lf 7717969971) (lf 8265096210403906191418) (lf 7717969971) (lf 7717969971)) (node (lf 114912858300559) (lf 846770192460890124) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452463) (lf 1098971776157646890) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120958896783508) (lf 123154966773776) (lf 120958896783508) (lf 120958896783508)) (node (lf 35737953558569) (lf 1004403881100640264) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777875) (lf 6936804512115580141582) (lf 1777875) (lf 1777875)) (node (lf 115457101795695841518534718) (lf 1044939575745380414) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 4630814725) (lf 4630814725)) (node (lf 7046897705) (lf 9371846796239801221150) (lf 7046897705) (lf 7046897705)) (node (lf 140200551866551) (lf 1099000917376532542) (lf 140200551866551) (lf 140200551866551)) (node (lf 827459) (lf 7674647265562168016932) (lf 827459) (lf 827459))) (node (node (lf 9887797121270128132100) (lf 10939924496) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062952877763674276) (lf 9371783754641110941742) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614601) (lf 882780302345797640) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 8560226090190170095654) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268876933) (lf 8264852992934283558928) (lf 10268876933) (lf 10268876933)) (node (lf 4094058517) (lf 1008919572671742016) (lf 4094058517) (lf 4094058517)) (node (lf 53331750412305) (lf 855785088431357964) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 936846587618525234) (lf 16443662515) (lf 16443662515))) (node (node (lf 6509813785) (lf 7527028270378879615000) (lf 6509813785) (lf 6509813785)) (node (lf 12416630936) (lf 950352989393338382) (lf 12416630936) (lf 12416630936)) (node (lf 5973385289) (lf 1062927585975828494) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 1062977063999078504) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 95668786282536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 532543) (lf 936823494652559368) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 8707709969688055742500) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 918828892922937388) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105904807) (lf 1008901982096457774) (lf 105015105904807) (lf 105015105904807)) (node (lf 15772262603) (lf 1071934784021839884) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 801734200750653482) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282224791) (lf 783705504295010320) (lf 12282224791) (lf 12282224791)) (node (lf 11363716799950965997588) (lf 8265096218100487585864) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 14027432081) (lf 1098982770468175884) (lf 14027432081) (lf 14027432081)) (node (lf 8523800631) (lf 9002866893062316474424) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400995) (lf 900803496411463704) (lf 1400995) (lf 1400995)) (node (lf 103916399648939) (lf 1071972720797663268) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007709) (lf 6789167512429386874900) (lf 1007709) (lf 1007709)) (lf 3162383))) (node (node (node (lf 92919001325703) (lf 3342697) (lf 92919001325703) (lf 92919001325703)) (node (lf 8633859947400709554314) (lf 123156577386536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 7674584199774221926408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1071946879858491428) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898509) (lf 1597504) (lf 44531361898509) (lf 44531361898509)) (node (lf 3154485265) (lf 8265060179407863906358) (lf 3154485265) (lf 3154485265)) (node (lf 121510062301381) (lf 1044925280483049484) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 8707718980185845383210) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850651272) (lf 79172890787856) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015642841239) (lf 8265096221399022469198) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 6125057700878335901710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445145505848) (lf 8707718990081450033212) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 88859811120685952419553314) (lf 8264898036627138740254) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548349) (lf 1044951123436044330) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 9002866873271107174420) (lf 1728667) (lf 1728667)) (lf 3162411))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 6862972508620426952734) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685107373) (lf 116009886285866) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 1044916486001197076) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499205) (lf 3342701) (lf 110510650499205) (lf 110510650499205)) (node (lf 4094009387) (lf 8264925065921484406828) (lf 4094009387) (lf 4094009387)) (node (lf 117111478853765) (lf 8560036922513145774088) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 7674611237864660615206) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140957193) (lf 13691543628) (lf 1140957193) (lf 1140957193)) (node (lf 3020234769) (lf 123157516910646) (lf 3020234769) (lf 3020234769)) (node (lf 1062963875027697860) (lf 801731996492808204) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503584176538181550126) (lf 9002893906963499352106) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269899) (lf 900799098364952592) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 9371954912317672259668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 738668412804562958) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816747) (lf 936852085176664124) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597587) (lf 3195197) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 927828389891932190) (lf 2751782921) (lf 2751782921)) (node (lf 34638576082975) (lf 1062965522885083192) (lf 34638576082975) (lf 34638576082975)) (node (lf 2089183) (lf 7010528450110397169700) (lf 2089183) (lf 2089183))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 59927477723173) (lf 116559775957036) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453701) (lf 7231970428395444469768) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 7231970444888118886438) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 7526956208386795044880) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 918844280247222336) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532684431) (lf 1098971775351734284) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040927441) (lf 8781478939281100046386) (lf 16040927441) (lf 16040927441))) (node (node (lf 4228112399) (lf 711652308303462424) (lf 4228112399) (lf 4228112399)) (node (lf 4362543129) (lf 1044957718224109576) (lf 4362543129) (lf 4362543129)) (node (lf 1728711) (lf 828740405352136718) (lf 1728711) (lf 1728711)) (node (lf 1148555359906676926) (lf 936856483223175236) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 8265096195010743402526) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551833775) (lf 1099005867393450088) (lf 140200551833775) (lf 140200551833775)) (node (lf 1990885) (lf 801730902215770148) (lf 1990885) (lf 1990885))) (node (node (lf 43433863553039) (lf 918841536568459288) (lf 43433863553039) (lf 43433863553039)) (node (lf 3154468879) (lf 1008901980485582894) (lf 3154468879) (lf 3154468879)) (node (lf 119311039013001) (lf 936823497874341896) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 1044926381605847078) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 6420223621556246741008) (lf 1237015) (lf 1237015)) (node (lf 4094107685) (lf 14227767360) (lf 4094107685) (lf 4094107685)) (node (lf 12396576851988690042896) (lf 101163660148748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 66528306159701) (lf 1062947377185128498) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 6509764625) (lf 819738699360550936) (lf 6509764625) (lf 6509764625)) (node (lf 34638710399027) (lf 122605479657492) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 6567779561946705330196) (lf 6510288921) (lf 6510288921)) (node (lf 3211529) (lf 1099008060041363564) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 837761893963087912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8657575997) (lf 6051171642093026263048) (lf 8657575997) (lf 8657575997)) (node (lf 7047258181) (lf 855774097744314404) (lf 7047258181) (lf 7047258181))) (node (node (lf 113811198697607) (lf 1008901984982138926) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403384971407) (lf 837769590544482358) (lf 131403384971407) (lf 131403384971407)) (node (lf 8634004080183119200394) (lf 828743699054886924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429720636300764741676) (lf 8707691958588081111082) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84122774184073) (lf 8264961079325340647440) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 13422755912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8265082710607389065360) (lf 1098992666072973324) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 8560226100085774745656) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274378863047984037892) (lf 8265096191712208519192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911276715) (lf 122606553399332) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 7010564470111323176980) (lf 1007643) (lf 1007643)) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 6863008537417445982238) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244527) (lf 1004403883919212594) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 6272640672762163413028) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (node (lf 24741897609229) (lf 11543248940) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412634141899923931268) (lf 7674611221371986198536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 765703204708368422) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435957261) (lf 14228676692) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474180087848) (lf 1008908577555349562) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1695823) (lf 1044926379994693644) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 8707908131370195288106) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550660251) (lf 112159850332176) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651826838) (lf 139653010145376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 747675612059320334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144052310303654074) (lf 1062952874743267388) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 3825541157) (lf 10603724830) (lf 3825541157) (lf 3825541157)) (node (lf 69823216672815) (lf 122607895576632) (lf 69823216672815) (lf 69823216672815)) (node (lf 106390194929471084095537232) (lf 8781415881189735350308) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 13624500363) (lf 3277185) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125925) (lf 139649520484396) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 8781496930589865377800) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 9002857875967457067046) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013756563) (lf 6198817656675055681552) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376418857106) (lf 109959216431168) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8781650092566125265038) (lf 936846584397053964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15973843152) (lf 846774595070951474) (lf 15973843152) (lf 15973843152))) (node (node (lf 999886538786652302) (lf 7822131139562495524888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8120639513) (lf 116009885581324) (lf 8120639513) (lf 8120639513)) (node (lf 1826967) (lf 8707709957593427836942) (lf 1826967) (lf 1826967)) (node (lf 70927023808577) (lf 1071964472044535876) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 9371954882630858309662) (lf 101716168319113) (lf 101716168319113)) (node (lf 1144019321196298414) (lf 134155384914036) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1990887) (lf 8560118002699601379364) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 1144021517937393688) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449468967) (lf 8265042160611307880494) (lf 7449468967) (lf 7449468967)) (node (lf 8560226109437932765320) (lf 1071931486695702536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 1098969577134391334) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 756683910288834576) (lf 10268893331) (lf 10268893331)) (node (lf 7852204069) (lf 1144037459110920256) (lf 7852204069) (lf 7852204069)) (node (lf 14027448521) (lf 1044938474622779404) (lf 14027448521) (lf 14027448521)) (node (lf 16443654356) (lf 7231970454783723536440) (lf 16443654356) (lf 16443654356))) (node (node (lf 1297089471254298640) (lf 102264782405656) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 94902964506261946789871642) (lf 950357388916310052) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368585) (lf 7674584206371291693076) (lf 14564368585) (lf 14564368585)) (lf 3326217))) (node (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204361732267) (lf 11274813480) (lf 129204361732267) (lf 129204361732267)) (node (lf 1056833) (lf 639585922467348488) (lf 1056833) (lf 1056833)) (node (lf 7315693605) (lf 8781587017975575740452) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600842271574581174410) (lf 1008913531397734458) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131404458745999) (lf 1008906378532094006) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162573) (lf 81372450553868) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 7674692304856976687146) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007061) (lf 8264979093723850162192) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669491) (lf 8265096220299510841420) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 127551939608588) (lf 1728707) (lf 1728707)) (node (lf 70926621122617) (lf 9003056044246666379320) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 774711505958748292) (lf 123155503644696) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 138001260109995) (lf 122606687617062) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 6936804515414115024916) (lf 2056413) (lf 2056413)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 837756396404949022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356211743) (lf 1062965522482430002) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810645) (lf 7674593222366639472676) (lf 1810645) (lf 1810645))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 8265042159511796252716) (lf 59926403964941) (lf 59926403964941)) (node (lf 4899528711) (lf 7674647250169005228040) (lf 4899528711) (lf 4899528711)) (node (lf 7449927719) (lf 9002812839971183280166) (lf 7449927719) (lf 7449927719))) (node (node (lf 663569) (lf 1144037461594194016) (lf 663569) (lf 663569)) (node (lf 1369129474045837328) (lf 109963645616186) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 100949364644900102929465358) (lf 91268055351308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718383) (lf 9003074050948594499626) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832607381) (lf 8265096187314162008080) (lf 14832607381) (lf 14832607381)) (node (lf 3825655849) (lf 1004392885984198664) (lf 3825655849) (lf 3825655849)) (node (lf 974919) (lf 6789203537927871021070) (lf 974919) (lf 974919)) (node (lf 115457138711704186634616894) (lf 8560172060188781084734) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 8265042151815214858270) (lf 57728185999397) (lf 57728185999397)) (node (lf 96114251527134608856825886) (lf 116011094245436) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709958095056) (lf 6936777502612443775012) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9887797105876965343236) (lf 918841536031588368) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062952877763674276) (lf 8264961095818015064110) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614661) (lf 855758704581525512) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757233557544) (lf 8560172046994641551398) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10268876947) (lf 7379409277394614468624) (lf 10268876947) (lf 10268876947)) (node (lf 3825623061) (lf 112158239719488) (lf 3825623061) (lf 3825623061)) (node (lf 53331750412365) (lf 1098976173398310924) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 8560172053591711318066) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140077751713934) (lf 6420223625954293252120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107875993) (lf 116011093688332) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002143725928598) (lf 9002866869972572291086) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3187075) (lf 1062963869859545168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 783718698434543656) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4362592317) (lf 828737101985054728) (lf 4362592317) (lf 4362592317)) (node (lf 1925315) (lf 828752499980042276) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 10940039198) (lf 96217938927759) (lf 96217938927759)) (node (lf 25841409253391) (lf 8265069182209072152622) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 828740400519954444) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8560090984400371990570) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 94567664025616) (lf 10671546515) (lf 10671546515)) (node (lf 7852236821) (lf 112163608428616) (lf 7852236821) (lf 7852236821)) (node (lf 14027432137) (lf 103362683437068) (lf 14027432137) (lf 14027432137)) (node (lf 8523817079) (lf 9002857885863061717048) (lf 8523817079) (lf 8523817079))) (node (node (lf 417827) (lf 83570937298968) (lf 417827) (lf 417827)) (node (lf 105016045559987) (lf 1004407181514620964) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564270233) (lf 9002758786880050085908) (lf 14564270233) (lf 14564270233)) (lf 3260685))) (node (node (node (lf 79791760605869320014209028) (lf 3211625) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102816082649227) (lf 7822338313941447966760) (lf 102816082649227) (lf 102816082649227)) (node (lf 1663171) (lf 6567779555349635563528) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 9003074047650059616292) (lf 15906709733) (lf 15906709733))) (node (node (lf 9346855575561) (lf 123158389325888) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 8265042165009354391606) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724082885) (lf 846766893925957644) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 9002857878166480322602) (lf 15906480301) (lf 15906480301))) (node (node (lf 972878684850667668) (lf 918813493921579024) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107859607) (lf 9371954907919625748556) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 134149009473548) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943320) (lf 1071957874974769208) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1026915284114751620) (lf 6862945487022662680606) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9224227824150619963546) (lf 950363986388828202) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826971) (lf 7674692292762348781588) (lf 1826971) (lf 1826971)) (lf 3260711)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 102265185058846) (lf 2751782949) (lf 2751782949)) (node (lf 69823350956063) (lf 122607492923442) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 747687706687225892) (lf 1040479) (lf 1040479))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 4094009357) (lf 918828890037256236) (lf 4094009357) (lf 4094009357)) (node (lf 15503843527) (lf 7674674271766769500168) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 7674674288259443916838) (lf 15638257831) (lf 15638257831))) (node (node (lf 114358941237384) (lf 17047249022) (lf 114358941237384) (lf 114358941237384)) (node (lf 3959840787) (lf 1008908579166224442) (lf 3959840787) (lf 3959840787)) (node (lf 114912858267791) (lf 855777391849848844) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 6936804531906789441586) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14765490330) (lf 9371954874934276915216) (lf 14765490330) (lf 14765490330)) (node (lf 35737953558553) (lf 950362884595482632) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 7231952417295469838350) (lf 1827033) (lf 1827033)) (node (lf 140204578824383) (lf 1062953974254895166) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 7600977379558972555294) (lf 7046766601) (lf 7046766601)) (node (lf 105015911243935) (lf 122608298229822) (lf 105015911243935) (lf 105015911243935)) (node (lf 876647) (lf 8560090981101837107236) (lf 876647) (lf 876647))) (node (node (lf 9887797121270329483268) (lf 13087408144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 129754989961380) (lf 900815587818078254) (lf 129754989961380) (lf 129754989961380)) (node (lf 128107132035269) (lf 8560226073697495678984) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 8781587019075087368230) (lf 15638241449) (lf 15638241449))) (node (node (lf 14295441557) (lf 711647914015047696) (lf 14295441557) (lf 14295441557)) (node (lf 7852236851) (lf 113257751363648) (lf 7852236851) (lf 7852236851)) (node (lf 53331750395977) (lf 936849882931986444) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 8781695112063214223410) (lf 16577880243) (lf 16577880243))) (node (node (lf 4362330129) (lf 8264898033328603856920) (lf 4362330129) (lf 4362330129)) (node (lf 101717040758936) (lf 1098994317085540366) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901717) (lf 9003083042754686468110) (lf 8120901717) (lf 8120901717)) (node (lf 3285391) (lf 9003083092232709718120) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962452104) (lf 819747495453573160) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8657575999) (lf 1044909887320064008) (lf 8657575999) (lf 8657575999)) (node (lf 8929278100447367282850) (lf 9002857874867945439268) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955787) (lf 11544059948) (lf 113810124955787) (lf 113810124955787)) (node (lf 96218744414351) (lf 123156980039726) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 78073915621388) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 6936804527508742930474) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159239) (lf 7527055287578597376016) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 104462195081228) (lf 15101206729) (lf 15101206729)) (node (lf 17114783987) (lf 855785092860592184) (lf 17114783987) (lf 17114783987))) (node (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 103916399648923) (lf 1071979317867429924) (lf 103916399648923) (lf 103916399648923)) (node (lf 761883) (lf 8707628896098669903892) (lf 761883) (lf 761883)) (lf 3440927))) (node (node (node (lf 110511187370119) (lf 3178861) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633913990596238000266) (lf 9371954888128416448552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681115941660810297348) (lf 8560027915313891016712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1098968477622763556) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140973577) (lf 139651063988288) (lf 1140973577) (lf 1140973577)) (node (lf 4362461225) (lf 112162400469046) (lf 4362461225) (lf 4362461225)) (node (lf 130306155323589) (lf 1062939679260966924) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438094895) (lf 9002866885365735079978) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269787) (lf 9664200720) (lf 1269787) (lf 1269787)) (node (lf 135802505322675) (lf 1008919574282502222) (lf 135802505322675) (lf 135802505322675)) (node (lf 119311307415701) (lf 6272631653468280750094) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955257345633878072) (lf 855787291883847740) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 88859811084653856798556166) (lf 92369580261406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575931) (lf 1062965521945559082) (lf 4362575931) (lf 4362575931)) (node (lf 2056395) (lf 855765301651292180) (lf 2056395) (lf 2056395)) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p29671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a465982d118d940de14582a1104f40dc6474405843a0c3c40388090f6e1eec3fe88272116323c1ee84051951422e3648264a11340ac63881d9008a238c0fb86471f9a0d7c3438cc502560cbc8448ca907ba0f5c6478cb320ee116464f50898696115c64f83691965238e8158c71043a076414188e3191e422464f824304a241d4642900d197e0d7c83886951f9a1ff43ff88010e6a1cf43db87bb0f7a331440387f310e219940ff80090c821b2466082b31952118c1875089a11240ac63881d921163f3439e8cc506964232847c6cf0da21812845c8e3191e421c83887fd0f6e201c844908b211b101c654508b85060874230830ea10f421c647508991c6323c141902b18e204ac0ec9043065233141af9075193e0d2c65482b318ba330405186c904d21ff43ff87b70f76201c3f9906d210f4034162837b196541b664f812b03b20cbc3a0865b0652011410e908706f641b4659508786be2e845d18c8503f60134029802918da029e05580a72107065c3025075a0ea323a471d02b18e204ac0ec82ad1952238c8218329198a0d2c64f83691966115c58848e3855a32a40f582830256011410e81d907ce0fbc1f6826b04e209cc659845711c6196c39e8029198a01341a58c9f048609446428cbf05961a540ff830f20e71fc444e880691c732a46598457094233141a58c9f048632141658ac8894307647e68cb3025601145d08ba30942238c23b86050b061d4a471c65f0052084432f80290ece057c1c744a183b23f34095804517422e8c121836d06de0edc64281450596160447185b70cbe1284014502ba056323c83e82ad03d641ca83fc02104e20cba83ec1d920fa19143238687198a0d5c65483dd065e008413f507d83b207dc008801320fa0cbc32a827ea0fb04cc1ee83ed19520d5c662901f0c2e0682830cc5d0022076414f82a3195233041ee9060a05740ac818c28918b940ae818835f20fa41fc6628351193e094465f826104864034642821d21061a0c344902b198232e42788c5ca10b201c18850838d2a07640fb8013005601241968c5d1972195481984e909e21bec660507f83b21a1c39e81f700260cb283ec261050607ac83e8c9f048609448068cbf20fe3304364866304ca42063fe87b710fe3f8283fc2b320e732a41ab907a88cb1194663503184c20874818907d20e6327a83ec1eb06a241ee66290798e7a1d32818d077193e0d241a88ca92062331283bc26120eb0874839c24304a232148068cbf0d2a07f43f987bb0ffe41c662e906f81460a241315031843a0764343873d03ee004c00b802b0092410c62e8cb907ae028c1448cb3058a098c3fe87ff0f6e1eec40387f3206232141218c9f20db1164187503183fa1a3434b90310cbe330c27886cd198141ae3f98815913e1ffa3dfc7bf102941a60ec81f6a0cf41743e8502783b2409a832c47300921a24247506388e601243448490a0c31b4c13f505f83b219f40f8505d913a1ff2286c01904f9141e28685ed0a0d416e23984930052186482cc4df0a11415e00d849d028a175c26950559fee0682829c6eb017a4146442904f90be1f62826c5cf2097185c2c55045a08a1ff2824c7d5208f224441950458f6e40c2821c73d065d41060ec81eea07f0764024868903e540f6440903b91221faa46ec8dd066e0d0464f8c7d03ee07c4128824311b632fa81cc6dd015e09fa81bc3dd19512a16343873d065e004c0fb4a5381521aac46e81f70c8a1a0c13e82e70e59236e5428c850d5608a452986950582236c46e8013005607b462e90252066323c173872d206b1b4c37d5033814640c43db87f10ffa07f4131835f06360f141948c96a0631f4405e502f8f7a21c43204a85990a2374542902da01a0b341678c6d198602a436c827ca05719843418cc10d920994814c6e70ffa227443f502787ae0ca419580130c8e07da812cc5d18da047c07d8952a047183c2e68632a04313c459b40f183aa014c16b81fe81df03bc00c80f0a03f1cf43a849b998fa32a41a98c7087670ecc1d083b5137140760ef818503120cba80dc0510d2a07fa498c1a7126140660ef8ff7005204ac0cd5017830e40560578604a02702ac302501181521b4c140500f8d461b34390483d911e20f2806cc850586323a2b0c6230ba61584319500b81a64012804c229043e31fa803c145033540160c181aea00718947f644c3898612e42db500183be0f9c197865504f53ffe3c6878b0cbd3ff67ef81b709ab063401444cf89aa16842674ffb88e6161434284928daf076434481f68dab1b5c36a86049ff31ce43a64ff7830a061c0144ff58bae05ea7f9c8630d6f228442846b58d6e18e435a4ff1831a02c227ac4d909e93fbe27185309fdb12642974feb8f121e9a7f4c7890e820cba7f3c6d905013f963b284529fc709e413e81890db605f636e860482e705f42d2817290970f8c056827e87e720c444f884a87e30fcc30183f09fc31b243724fdf82ae062c0db4fdd85da086a7edc18f03613f661ca840d06360d9a7ebc31b07fe0d6a516c17502ee022c1dd493f945a24fc52581bf133524fe0e181cb127d28b65168b4b038225f24d9c9b3145a2d2c0de89d6936726cc52581bb13d93f560c181b09fa73f4c1d3839915e13f4e4eb8395139526ce0e481c313653f4632c86451f9f01140fb4fcd82560cb27e5c1d103cd) (ReplayFast.packedGroup 6 0x11840f78005078a1022230c1ef000a076414187c3191e149c64b8461193e090c128900d197e1eec65482b318ba330405186c90cc6420413347bb878a0f24659836906560ca439e812b198a0d5c63844618a4e325c0f78005078a07642308cc1056632a41a4834b18e233143dbc12b208511861c98527192e1f0c647828303de00141e281d90d9211846548c5d01461f64662835118e204ac194908704ce1ff43ff87b70f76201c3f9906c8fb3149c64b81eb20f1149e3e18c8f050607bc002831b079632a41598c5d1982028c36487d9193e0ce4662833718e207bc14187c3000a0c6c64783cb1952317405182b319821b241e68cb303d207ac0ec8ba1174640ac3fb8247197e198c373887f0f6e1ff413382c7059231b466180610d463f741c183850a4d1fde64786c9043a321480682670ffa1ffc3db87bb10fe1fcc0fe86390dcd1f66647821d04860944642900d197e1a540fe906b04cd1f0e0f48283043a07bc00282af055a33046548c5d08c2325c19e88e320020cfc18d8c71193e331412182512056321465f869503fa198c3fd87bd8dda12863e1888688c307bc00283ff043a0f140ec84a1025631c41ab8349198a327c39e824304a20cac6428cbf06be0da423044a183de00141ff821d078a07648218329198a0d7c1a58c9f048609441b48c85197e11866598695059640c418743ed913a1fc20f7c1d903a607540eb8c85191e325c0f78243193e1ef40f582ad19520d241a5846118e2331409590430e7a09c4139826b07ce0fbc1f684a08f7b074c64281ef0486327c0eb8c9703aa323c0ec907d18e2011409581f70c8e1a1c1978cc507ba0d2c65441ef83aa323c0ec81ef03da1a0c15781f083df075c64b81d5191e0764141906103dd07b6004840503da3312002c1d9000a1ef4141903703e11f061518c5c8f7b00140ec87bd0d0607c40fa82b3008a32a46388357067a331483c8c968f7b00140048cc5080a07b4647831d198219ac3758cb918ba028c278902904d11bae0ec80490d1207d2232c4f10dd510160048cc51982076481f81f103de32e4321867d001e011465f8c5d0a0e31c42789025068a0d4446d872d192e327c1b58fdc863b00246628cc103b21b1436386c91986323c0f6903f03de32e4008827d18ba141c17384f1204907b666081d9055a32a462e834b067e0d5c64f8c9718e2011409581f50c8e19f43448fcd065e32fc65c850706d60da413584f1190a07b465940099982076434381f103ea004c00b802b0092011462e8cb90a0e31c427880090d8a1b1c3648cc3191e0ab46548349067a327c64b873d20860cb432f83e704d60dac34c8cb3190a32fc0f6c22905962962004ccc10cda13c423886870dce220444287bd0f8220cc3ec84810aea02f40518c8f055a32a419e901f192d001610e8405192e40b40028c9f06660cdc19c88e30d4232a46388cc5191e0a0c0f482b320e2317466087fd0ffe1b243db87bb100e21fc3f9902b061e1b9c1ca86390cc607f465f8247190900160f68005055e09443994005800a094465f8243190a1a548168405192e0874647907520e20c743ff87bb0fe607fc00484651982198c3fb4465843a40b40f68c8f20e21ff43db8005056632a44038465061d07b60028251197e090c6428695205a101464b821d03b2422c0088013005601240f6804518ba32e463884710cce0cf41a28ca9198a2044647907720de40cc18e880109d213c43de8cc110e2190436286fa9023049c65c866708e21a5446e86d304fe1bec1ec84e919660d840fe87f10fe61edc3dd882f1022120419185750e6a1d4246eccb918ba330428384f111b9422e0028251197e090c6428695205a101464b81d903ee198434186890d0e330465c8cc508e21cdc3fb8873191d40c640581fd14a71ef43fa487383b207dc3448cb90d06330462e850709e2294c81247f7a1161b2440287bf8c821f0c4394005800a1b8e8188c8e800b0a0c1288cbf0486321434a902d080a325c10e81d92112001466186e303ee191433086830d121a1c13f8cc11972331415086c708e21cdc654864107b221bc65987bb06c21fcc0fe46e3a1120a0c1288cbf0486321434a902d080a325c10e81d903da011462e8c7105460a7c1a28127198232a466286d304fe0f6465983610e9a07f439a87f70f7e0c8a002d0890506090c642902d080a325c10e81d90db209f417382e518da32cc029836103f61fc43f987b70f7620bc43a87b9102221bc00281f7005601240228c5d197231c40508471024e0032002c251197e090c6428695080a325c10e86610d061a243438cc11972331423887370d62190419187490dc6001424050898506076400881f7206f317434182a3198140b62028c9703b20b0481b82830d42327c121902d19091a860ec8337067231c43508cc4a06f101464b81d92002323c8068243048e327c65f8333066e0ce46548c71198a011434381f70566317466080a30cc61b2413487fd0f6e21fc373902b89d213c47fd8cb8a0030b040ec88e3193e090c1288c85059e0b346618c6d0db202a413e82af0e651f9644587e491c707641998337067232a46388cc5055a1a86022868703ed149e3aa85810b0a16dc267847500c6149c35084a2880b07648158c71008a04ac4718fd103ee191c3418fcd065e33048449037080a0b04843827d2002)) (q (ReplayFast.packedGroup 6 0x8bc10f8c9f190a0dc41dd42638016325c0028c7d03a21b8c64282dd05d60ba46478cc318da0a1416d880111221fac1a0834318e2331413186610cea3f3a408c1d10fd61fd40f3800103f51b8e4088c8f0582001463e81d10dc6418462e80a3021602d43ea87d1112222743f587fd03ce18ec13346e38dc620460058c97000a31f41728cc30d2e20443f8889d10fe1f9c8198cc30016325c0028c7d03a20cec65483d91ff6330433786c70dce079c274803d14b13fee15884088017002c84841ef83de1fa2005c00b193e001463e8ffb2126323a7fdd08d210232cc16283c507c20f7c0028c7d050a002c64f822f03a20d341a78c71198a41847fd81e70fce22743fe9070a12f19fc37d4ffb800a31f45d08ba31ff542060058c9f000a31f41eb9080a12b02b43024ffb8cea19bc65c8cc1008e1f0c7fd509387ba4202286c6a30db2143410d50918016327c0028c7d069a0d3c6388cc50f6f077c3db42db8d960b6c0528266a11b002c64f8005210231f2845c05f0b6d4226095832983be0ca2843c0a505ae099a840c347195141f60338216a0f7051483bc617033d41d631f86e6a08b41743f3483590be20d2816c0f5016940361f687e6a003077c323832c9373191c32a86fa91bb19fc3a648278cf21d3222bc69b0cbd0efe24e8028807311c42bb847e8017001463e800b043e321410e836b03be08cc65f869f04320194033801b17422e8c19686470e7e16dc1df85d70d85002e0ef800518fa0744413836b13720f1446e82c108ae323c142900d20ea08641259001197e00e439a82630fce22743fe886d208a002c0528cc305da31b2131c00518fa07448164039800a31f414282c103be07447e6907718e2330c01c82ed03ce31b43f380a5113a1ff41315075800a31f432786a30d3e330c65f866920ed40361e2806120ea31b439e900d1989115e41389b911ba0b040028c7d05ba0f746598ca90532115a46ec3c506d6077c0028c7d11ba41d4109821b04961a8c65f8cc30cd241dc64783dd07ce32a4659829905a6115a83bc1df000a31f40e8828505921b2c132880111221fac0f380391f9a31c283ac36b20db077c00d832ca063029482248dd878a0dac0ef864f0e7a086c662806118da403464783dd11b940360028c7d0ce607441638285014a098c40088910fd640b2005c6cb0d1e002a4dcc82706d6077c0028c7d06560ca439e812b198a0d6463844579372115c3f481ef061d209e0ef8c85104e0b04166900d059e0b2c6368cc3196602a436c83e70501209e0028c7d03a2209c44e87e7206e4004816d03103cd26e60028c7d03a20ff414c8355198a1cf48168cc10cde079c4dc803d19721a142c28750a05b077c39e902d000a31f40e88ba1174619fc83081e7137219d43348fcd197232fc1b78473008e16142618490a0c3001463e9031806a3172413cc852062209a829c0a101f602d2818c7fd0fe2077c0028c7d03a20d7c818836903f618e431f8697196600040038053198631b481b81e704ce1fa4647889f0db20b9c054880905020f746548457061d40de0028c7d20670a6c62e4827990a077c0028c7d20660ca4196873d198a209c0028c7d078a074481b8c8f07ba0d5465450378ffa1fc413282630c7e001c0ff50338ffa077c0028c7d025631c481b9033000a31f4829882785320a144135053878a001463e81d104ca414a81bc00518fa04ac3fe87f1190a074431f81ff000e40dc1e2904520a7323c1ee89b8a08b07441428262a06f001463e812b18e2077c819c32b0e7a0d646625031800a31f40e8835f06d6321410f81fca05b0db4096832ca05719e483c50258b9e16da800c00518fa1984339907a9f9f32e4542c5850ea9296665c800518fa0d041a18c71198a238e0238ffa91bb076c0028c7d195226e419d8355192e33141b5873d1f99002e133800b0c81236e4058879912221e20c8c193032200a2443c4a509d24192440c10b18b921ce0f880b490e3227c3e948339002294c078481385a60c3a408c1d3058207f40ff836100a632cc1718c6c8fef1b6c302448188e219c42bb84808fb307647e747c38a0613ec30247c19026224440041f583b219f40fa45278066149a3ddc6830d4307640fa4527821602d2249c0630b6d118623984928643019c2db40098d92075405184f100110c76030821683ef0c4c0f8c7d303df227c40441ed83b207c2004d02904cd00160ec81ef000a0f140fb8321050607b40fa8013063a33140049043055e0acc64b8c8f079632a218ec1f703b207b40fa804518e23174015801306420a0c3758cb903de00141e2834506ae325c6548329055a0acc8438c8f19820c7405184f1208a099a0f6cc5d06420a0c0fb868303da323c660831d0cc21bac65c8037014610162789052864307dc0ec81f10d0633043e0840483ef07bc00283c503b211840fb8c9f0d42325c1908cc506a21f0a190c1d9150907de23081ef000a0f140ec83210d0e07dc0098045208631c464b833d081232a2190c251197e11840f7800503b233141908c970a4e32a43dd8357191e1f64638432184a232fc3328243190a1a54230821d03de00140ec832106360d14638804503ee1a0c3448cc1197211c43ec8c8f201a1b240fe86410fe6227c43747d99fa201140f78005078a076413f908910e51f0e6388045025607dc323832e8a4f) (ReplayFast.packedGroup 6 0x20c644f88308fd3227c3f44841911e210242dc89910b521f644c88969033228440c4823914a208a415c82b1119217e415887c906f20ac41b484d90be21323e6c85f0f9921be44588ae8c832274320486d913a22223eec89d0fb91906436864090bb21bc320459b90ba166a42dc85b0b35432e34a820183a60802864c021065d42960c1815103611e6e30f879a8fff189c3ff455b8c46156a851c5d72149410e2a790a28f8b15b43e244818076120216dc1d505b50c760ed831c974318a45d050058c524012808c1dd20213fbe0ef90429fd7189c7f54fe98c4a3fba7f3c1df1fd1325e0ee8fe6891711cc245449188e612423a1c5710e85212e0ee884a826315cc09841f383b207ca10cc1db0431086e0ed821a84f3077413c46378c4618da318c6230c61085e0ed8216842b076c10a421383b6084a2c7c56d0b1d16262b685888b1b15b42c644e788ee139a246c4730919123e239848e8a57189429544a388ea128a140c1dd050109ee0ee827a84ff077413f427d83ba09f2296c6250a5914a631285288a5f189429745318c4a14c23d5c6270f551e8e31387a28f4f189c3d3400b8016325a197c1df065d0cc60ef8330865b077c196432b83be0caa7e6c1df1f9906d631481b4835f18a40d741b18c5206c23d2c6270f491ea631387a8871310ec1c44c6d8ebe31b281cc1dd20713f7e3148fdea18f00a444090c5829e05d265cc6131971430e3098cc0a18304cc0cd50bf830642f60ae8445036f18a40db4fd58c523f5285dc5ef033942e609990b78c32066a85ac03f013242ce00d8144a163035c857c18f087e06ce31481b29f9f3f3c3bd50ad8c4e05742248fd48fff1d8c3ff50ab8c2e050c0cd50a98b6a05da542c35106b23922428c629150920fe23c84cc9077125427a84b5107620fa259c8510965034e06780d30051429e2b1808d02ea16cc26950a582a202340ba50a38e323fb254ec5351539228e452861f11461e5a850c7830c3e10943ae8796a13f189c38a87a30f4e16c43b2844d01b6323a21ac629089210d284ec6290e2a03643d185b1191d426e42188389fdb18a40748fec8af715ac2bd46358c4618d2261c627098542661208c80a12705cc63ec17502aa0eea435c49918f921564358854908722944214a5983ba29623dcc56d0f711fc622186270fe1424631487f09fb718a47ed508da09a1dea1c4c62902ba063c0db4387870e16d41c45081827e05542e88176a0fb17bc2f883f4905318a441444c3887a130a838c52101dd2e8e2f885e9174541860468ff49973188c65c504d8d6e2252825cff7033540de2998124a067020c03c8028a0630ea4811c7490ef5402e2b6904c904b2284412481f914a207a498c61712611c6e38d8cc49f9f26444494859914a21642cd4cc58ebe1d8c32f4cc38ada412a660c6230abe174c31846338baa188c30985650c6532fe4558847911e211a65cc5650c6d32ce31484431fb5327e2b88604991f155429747e1905a1f822adc6110ab618ca642c3551c8d208644c882098fb1c542944c718f0e1e1432f4c6d8ae21e143a14c5d8c4e1e2422187aa8b1715b42c545878ada161a434c86b10d10276313844b0e2e1ea204dc09b001e027238ec71b0e3a197a1ccc7090e1e197a1b3c39906cd2e8e0ae81b09743056c8054a85831a033c0d74a598da609f24c8c8a51145251630f875d08321e5a498c13f0339220609e813700512146428883b914220ea414c43b02ba3f6a408c15102ed1ffe34c87a28ffb21a4435889a8feb05543b2838a8fe305447ed47d38c46408a0f3c03d03cd1f162e786170b111ee630a84830b111e4e03887f1113a1f1231ec6a70d4a16da261c789086b1d943d2426383b60eec1bc85b70d4e41f20f2c6550cb204bc197400d800a31f4819888104c632cc22e800d04c632cc160800b192e001463e81d1086a31b40f28c8505da0b7c6618c8f0d9609941b0c7ff113e202418941e586c2087c186880b1122079440844378d0a2a1221ac00d04c632cc160800b192e001463e8cc7034e130c403889d0ffa20a421b84350f260d846618c8505c240c464744c385820c4a006c2631966002c64b83cd191e003416f800518fa317414d8c6d01f600d416084c30626202444f87d320a5130e0028c7d04c60034659800b192e0f3464782df023e317414d8c6d01f618f410e822f193e08cc65f869f0f720b8420884130776330434f8c5d17422e8c1bb8379098632e428384f112721fd44c844c38cf6130c36147f58f56180c0db47b998da32cc0058c97079a323c0ee83c719520f145d186d30562212c13f801904320ddc0db89308c7b098c659800b192e0f34647800d05be31b462e80fb000a31f401a829b023e0f1c65481d10c7a079c3378669066a330465f8c9f0562092c4a2463d84c632cc0058c97079a323c00682df18da317407d800518fa0a6c160831f8fd2227c4048310801b098c659800b192e0f3464782c1000a31f40e88c8506c2087c0068c6d05ce330c34b81fd0fe222743f38c5d000a31f410f800b192e074414d803503ce0d041a186610cea31c47e78cc4801b001463e8c85043e002c64b826319660d8416081d100a607ec3f887f3113a227c3f387b9206e0c7c62e80350142079c31e800c83cb18e40e887f503ca07f23f5c64f0e991b8e32a874c84c7098c10e800518fa))) (q (q (ReplayFast.packedGroup 6 0x396c14d8d4e99fb0a7c14c8cfc9c4b1c542b38732854b00fc04c429385260a9468e829119ed0a9614b8e248527354472e828f1de50a361468293054a38b2146cd25051a33fa712c2a91c4947d61518efc90af0a24695481d90ae20741ae51f39a020a8c73b4deb868638323fecd03054639e23bec7fd0ef9379636c827a9b8f37946f58e4506a2371a6f5c34f069a37aa6f2cf291bca0d6471a51f1a3e23cac7a587711e8547c68f88f410ede3c8a8f8c7730eda3ca28f7c289050a33ca8f6cd19053638828f5c68303d918be351862ea3d3465c7e551e78c1e173431a51e58f4e1ea43b18c70a10f1d5c84351e38c16186a8f0c64b0cba1d328efc60b0a7e186a8eec0e501be00a28edc7330a421caa8ecc045009216228ebc6170b0d475638a85550e61474e2e7915ca3a306240cf51cf8e7a23728b8c32b0e8245c28e6c74d0d0a1622297c52f0a5a16cc30081b68f73173c3dc46d18da2139a254c4a910b1436e13e86d90da61cba0d1c6170286068a3cec6ff092a136486d879c81a746bc06950779fee41da069c0d309ab46bc0da81b302b613528e5ccc50f51472606880d50051471e0c38185238b021403d8028833306642f881a28e371e9438d87a6a387153c38a8730a383023c8d651bf8c8e0caa8dec55501b20482091c08f024546ee35991b990be1fba8dbc21b04b546d63c188a2a367063c0d951b18b4a16cc2685195811e46528c1c757230546be0c58157036146b62b181248263062c09851ab8cd207ba8d4c6b300e21f3443d51a789b2145a8d2c1eb1989468e2ff87a6a1ab056c86a51a181ae06ca8cfc2bf20220ad28cec8390969458e38b872a8c2318448b15165830a0ca21adc57d22ca0d6a8cdc29b1cfd46667dd8f3d068639ca8cbd03b0fa946563608563099d464e8c9828505360a6468e5193a32633c414f8e24a3270a241438cf6a3230a1414d8d26a167003c859518f808a46363439068a3170044010814493cf17144f347b58c5a1ed28c4c04708c1461e06d812293cf16fc2e589e6a30b18342be469b8d3a1a6c2db45c793d2171c5c147518d0e1d428c1c7ad230145a60ea828503cd32168b49183190a3cba8c1c33f068639828b4ce7f22d23e52451c8a30c35460630490f8a2ff04ac0a2517d820237028bdc5bf22f31d2430690f88af711ec2bd51758b7e45d28bbc77b0ffb1ff430d51758e9243e28b9c7570eb22c228b8c73f0f4945be39f8fcca2db004413e516b8aa218da8b4c33b1e95459e30c819ea2cb215440d51638ab218da581c749160545863a489eaa177180c85d4815902a20228afc6030bde066a8aec4990a9e134a8adc091076e05547fa47c5890e050c3e2515989421b9a8abc7170f51228e4518860a2ab219c28c51538aba047a8a8c011012913ce2de84f2a29f02a4014514d8db20b8413e514b8a861514548514988ee18128a3c7171fd5451623c8504a2871c542944f8188f63e028a0c5b5036d44fe63887a2a27b1d5c3bd513b8406096289cc6cd0cbd0fd63c483f4a26f412423e5135906e1fba899c5d5225944c6340848e831b063406f81aea25f128c2db512d8c2618d2826c579209a1dda895c4df0a1544a639d874ca24f0e6c3bd51258f121eaa891c4990a5144860a98174a23f02340b9511d8b46446e2da8174a233180428451178d0a124288ac49520b5218e30485bb0a7e11ec431511389221a04284511181ba038c014462f80c218ba887c61921ad44360458172a21705444288ba1110144261928742a20f1a24230510582a240120cec5eb0339440e2da817a90cf211c433510182a205ea863c153218d43fe02d8258a1fb16c429850fb889206c287cd08d0af943de38b87aaa1eb039480250f38c26067a878c5b5036143be0ae9004a1db05743b28449071543ae2ff850aa1d3015c04a50e7888643963c487a48f2b17943ca470b89c21c2c29450e3807e025241fc83f0af11b5666287a28a4b1b5429284e6a1c3137c28250df892a145242ec6b110ba21da86ec043091915863098560950b057c5424ff39fe615e286dccbf0a2513ce23d857b09e6210442950cd8c121d2486650d98a3232fc3cc48638af61adc431861a8967183423d84b30af5435e0c1819aa1ab055c01450d3835e063c22750d18d0a123a3aad04d0af11d3e3aa86470e9d07be7e581ef062d433e3348fcaa19b186c7f9857ca14f060c84fc617033504c60ab8130a13b1a8c10d50878f06187a83fc7650f4941be33d848e8daf012436b505b89b2144a82bc047091d406e1018386a01313e43024ffd8fda413c05f4fe381323f7601f80430b113f5e0af8c8f80ba16da542c159005122be023905a914b427484f48a1801e415a44fc6291ff922760ee8fe29133175c8534009852e002244bc3951fad22461ab8a8490d7153c435488f8c4a323a0f3c67503cd22360e990868a1b0774286488b844e4022444c02320fd20b6116901a8f2f075483741fb83a607ea317c1db1fb90c8e0eb832283ff074c0ff41fd83a607f2133c1d504cd09a60ea826884cb0754132447d88e211f223fc47108fd145630e85148afb15ac2be45798ad615e230dc61b0c5d187e30f8796835318840d447998c3e1e623cac61f0f291e7630f879c8a37187428d45198c3a1462289c61d0a25145e30e8516903b20b440e47c991221f2242ec89f10b9) (ReplayFast.packedGroup 6 0x4b660e18b84a5af47e42e890d1257d431e2d290c6a5ab35dc1a18d38a30f3d947ba84f11a8d28b62d185b50eca28b240ec81d2309447e15182891e0942a62d190a898fb175c0468c7d223d29fe2aa918694eb29d453f875721194b4e0ef81db071947d614491f4a5a311a42318f58a59f11a422e84631e9928562088a14a2f3175c0ba817701220eea4cbc9972047070c0e58940932f29340df899c927724ec0df81cb148d24ee49d81c3132d20fe2df90228eff175c8fc813f098205d21e9c8a7104a0f4a03bc5bf0e9245e43bd8133112a05d435b85b3107d01d603a800100ed1de63bc85930efd4b363ab83a90b7e1d24846877b162e4b2e44992c993224ad28d3c79b197e469a3aac7550efd480e8fc92bf24064342963c3b702f54b1646b88d900514b0e0a9807f02e94b0609f819aa11b1724306847b0e92423295fc13f19854af621f8fdaa5771d943af832c826b172c09a917892e726d40df892c92d725ac4b9841912c94ae60ae84451fa9048e2b18122a56f154c31885a10b4a14ac30081ae8af718342bd496b881a104c4b54a15881a104c50a49b1936206fc0e18928936326c40e58920a49b035403d811a97d7076c5f5503d855240f2909c2292425460e2e291828a4b17b429250cd8b8a4332259c5bd0965492e20c924c96272c4c925520b8512482a0abc157035d0d261a883488b8f279c2e352b58f5e4ad2947c609251d2c4e1608b12a40f01949034ff189c63fc2870c61921c143ee0ae90fa90d7189c43541e783a2079a286c2e10a190f462e683d0a56b1e0c209861f8eae187a959c7630ebe31c41cc87a6a04b15b4812508da11a15e2958c56d0c2e4abe302852581561492956c18f035d4aae26c9208a55323f43d9891aa54f3d4c69d84f11e9d46860c191a0a54b17bc0cf52a388e611dc30c855d0a0947e630b91f88c1f17343078586a53f11cc32d86490b9a183c94f52a188e6196c32485d1253f1d342c3529d8f1e18128dac757236931d66e38df3066a374248ec5631239222e63a888b1c3208c464351b1a3623fd2153c1e105260a9c14643e987d2181294dc285053a3b9a8ffd1ff056d4a463b29290a3f317448fc491d88e611d404685d7099923fe2aa929691f323e43d987b1123923e647c87ad11fd3e0629a8f80a533350c1458d1aa52f11dc23a9142a52b158c04952938c2e1622948c1550b6d22d60e088b49eb705741c74f3187ae0cba731cf5b1cc60cd4798528f8b76186a2f3c6fd0d561caa1e8c60f0b110f3e1e885e7079d485e05486d9242d4a362a08b2c8e270704491470d8e261c3432f406985c601a2474c8e911d6197a945cb4d145e06f44ec5289837a26ea92ecaaf0dfe2a92541d25d15054a1e0ef81dd07f14a163a1865ea5071b7c32f521180a64842416c1d310594a0602d8092a4ff193413e49a58392269293ec37108a949ee1b892798d3e085293bc67d04a601040f9526d849a49b2910c7cd0fd92f6e1449220974f13c45484b97972e2e9c1188bda972f08cc5cb52758d460862939c05b00ae0bca938ca2908f6288a924d249146149be2158ae6801319b4004526d8d3e49ae02d8218a4d31b241334b138c52283458984330852285a589c6270c5228c42138b12972f08fc5cb526795922d4c37f8b40a48b1a8c10a4bc980c2084a506d24514192e662198b1295872b0c10f8227172d2b0e5cc82311791257656180c512b9498636386e6941b189c3148a0d157a107c5034a0d8c4e18a420884131419494e01f809697d71a7c9294b9d984a2e74612821d17aa089411d8bc924c22e5a5cec21d043e08bc1188beb24c22e72932c05b042d498e02d8212a4c3016c92fc69f042d497654087ad14f9496e0858316a4b303dc027806ea4af107c20c8413141d49568cb80b4a4a7085c00f865ea4a3413c05a524f885629c2500c413140149362188425142d492e3138629157228242158acaa46b014491a524988462c4a923c6a3042d49163138629083a106c2078a20a487014410052418f662e3a91fc4b10d6548c61709230a47b015c079523b8d96099a91cc68f0d6516162c29188a41f001c907523782ca01ba91ac69703fd48ce052921aa463189431386d90d461c82917c0a9192d48b6359922b90be1fea914c0a5058e486690c830c9f431a8c18e4eff80c203ca612ceff184a08cc5ea434986920d3472f4eff845e08f45ed45999caa08cc7b7436586ca3e841648efe86cb0b141698f1a86c70d942cc8362a44f02a416f827ca44b00dc23e9049016d488e0178fcaa07b19bc90f903d0dcd46ee34791baa443028c90d51bb8cd246ec90fc0351f9548762609064a4371b2c164831124332054133521380a6484a90bc2e704f9485618881f10171484e34a9211859a0c44907d07303fd41d631c9074a41b20dc3e7520b81460b0c133455b8baa156a3ccc6ff0f31482624a853b0a29481e2da87a30f4a1a8c17583830435481602c81670549433e388849f0a513fc606f8ff0898b131433d8043092137de1418df71c060acc6e78ce9006a08cc86745918b8614ec30d4513915622b442388690a26164430d52038ba2020c0a08174a40304fc84f51ff857e09ea8fec0430cf6131424751fb855e47aa8fcc13f0b11069e71c81a71b0131d61198229047e31d28fbd1f71de20a1472d51f7850e0a647154cfd99fa)) (q (ReplayFast.packedGroup 6 0x1dde9ab877b13b22d342e888fb11fa185c24492bf02fe4bb459c8745166243dc0aa860b0a7e0e4c9be8af2894f16fc2b58777209a224c44d885910d2129c30d53878dee0afa25ac4950a6a12d29c2c6810cfe161a9abc77b037a2d340b09356a7071e943d1871708992b2e2138acaa70306f44e8514598e2181242ac08b2225078e0f18e548af321a442a861b0af214cc8a2537f81160492356c3ad0d59212e369884aa6fb1d648bb53798c02067a9bbc6eb0a154b6e37082a32531422e031908aa22b048409280d100ae00a2889c55d024909ae13582b4a21b26644c4847b131d14168898504a1f30bec1848962a17341443734d5d8c9200a2558c41b15612e3e2ae8120890f121c7ee91d90095265e8b587150aa217b42f785290b621e8a40cc53522291dee3bd910d034a0ea49bb8d5d0386265c5c78913122a2dd42448757083e4b6c9b885bf107e224c4c892b50c3e206459046ad8d5a1de26aed377038606ec4f748198bba062485c90f88ef706ec0e1910d034a0ea49bb8997122624545ba89ef0c3212243a79371170a16fc9bc8b070eb2105c0a6877b1126225440f88191fb22c840c4925722ce42dc55583fd02660d7414d919107b235729bcc1c326ee06944cb8913122a44345ba81bb13de12249b8874f0752130c9bc912187fe2c82244d2010ba204fc8fc8187030a1224014903322414dee2ae8506a6f318642ae937925b24df49a484db26f54df62ae8f57033205ac092537b8aba18649a4812109be48f409253798aba18642ff86032692459a9bbc611037606fc8868cb92266249a960c61525814c663e2931925d14d26204933f8dee14228bbc5c522ed4b6638b935ca543158c399526f84d60ae2886c1c300ed43de8fc92d7027e010c0b94431886249ba825c39b15e52b5e26c936680ef01dc899933e80ef01dc0df8b4c94eb1c5438b8ad6945b101c0d0407780ee26723efc18903351d56340848a82ff175c09f87c5258647e42398a74828f0eb4535407780ee2d340a391ad267d051e274933f028e04f409f848d0e9e4dc45c28b6308f63ec20a3d33f11324cfc274814726e22e141d4817f160e412c5b1860d08f61d5453e417f8eb242345b14147945a0ea48fc86170ba24afc90192d7240241943a287eb028e05540a98fdd02fe180c0c4817326920eec08d80c103521f7c43e87790d56096c10d82e921ed31f62038198913331f43608898a0970edc8864a759fee480203bd33f034a29d45a683a916c6267404685632096175c96d860d00ee1d5c5c7504ba3f2185c2e8813f257e4a84342904aa59b01d43e487e294eb4cfc5a683a9259a29d48b9908d170a2c840c4920094eb0ea4252815525b21d3c9b88f79076e2e14252860d08f629d43aac6ad0ea94b66274935ea59b129499f81a509d20f1420892cd25b247e42e8813f257e4d7c83286850e9a055439e937588a24dce79a8dff0682399a966c3c5094a4b345c753718e922e129afc6170ba24bb2826c5bf20994cfe9af933ea6df02d40ff936d94a61f529b5c49509654da6101825aa6bf4d7c0d29357197225ca273c6dd09cd13d629c84f4a6cf14e428a536586da16da8a3c441228d0efe23a83bea6c70624879536190e21f1a9afc1bb26ad4d763b284470f55455e3b2844722ad0bde10182f6a6b71d943d15357834a4d5a9acc2851cc14d5e65c92e2a6ab15943e95015a02a22723bdc75907421dea3c9c82d00a21e4a9a4c41126914d4e52d82fb14a94d4620f841b15c14d3e30b874e956f106c20b8ab6a69b325c98d81870c094d2e4238852a693105c57453478d0e44a29a2c6450dea0a0415c5343a03a066a3f5c6430fd54c665429318a6833d5c1a98e54a67f27bc0dd8b4ca67b086c24f86a30a61431631e82188ed3194432d876921894cee23b84e311014ce62df90f8a66f05541c75335871e0e1c3b0832ea35b02348d6504b8f8a4b0c30b904aa6672f9c5e38341183d412e3a6865d2095441e0249106a66312340238198a65f1c943d1532d8e922662995c0450d414ca61719010a64f011497f532582560cba991c29b1aa14c86832860ea63f084c10a80650c794c762608fdd091d4c6e0578280a633127481253178da609fa98ac07b0412095a989c603033d41be25f906ea6231474302530f808a0512986c73b0f1d1b8e32286e2818b031428a530b8e761e3c322912882b30e1c1c78159065d0dfe1bf837d0b6d4c263b287a8a60f1cf4979530589b214dc37f85130f354c0e02b80d125d14c06369827aa3c714dc8f152ff8d0641a297ec0db0241402e34386a08b1f185c805858e8e9719fc3a544e18e2a13828e6cef9053238ca8e1c6170c0904d61d781349987185c435d1cd19851b56073802889c321ac8e185ff09c21af436a50ffa1fe097a97cc5c50c164be297dc6f10cbd43fe87f80949c4b389439552f98e923fca97bc0d9200946263409188a24f1d6489352f580b6025a7f9c53f08f63fcc30d52f38d0e1d32978c13f0331163e832858ea5df174495f52ed827e4b5c975cfdd02e9495e0c48407033d2bae20b841115d5285692b8a1514414ba609d814300514b9e35d86bf18e10bde38b844705ed4b963a48b46a5c728bc4ec81b912fd4b860c3819ea5bf3b9c3b88f16a5bb09fc3229068a18b11d42b785b68273174409c90c48eab16fc3aa52db9492) (ReplayFast.packedGroup 6 0x6ba453d033114d4f9e22590a4941f02ac0764a0594a21d24524441188224f9c507840f14094f9e2068415140d412682480bca7cb12bc91252918c4e4a4220bc153191d10462088416a68313c4912532da65a2682988d2e516a12b6e25e805d09452ace3a48ada88472ae4504842315654ab60aa8151089940560d59310a01b130c13d8de50f4537be6f787730ede3e226f7cf950ee23e2a448cdef11224d0278fc3551c690cfe19f8f289c6f3c7c19c834f1c6d3c7e72483431e3d21260179243201a3f2a3f0c18907ca4052131d31f06ee098a3ccc66f0552487a381c2cf0e0518860a892ac87a70c6c1e990a08a271bfc26c85130f3106a631088451092216c3f081a8a7c7019c10b53e185de1cc228bc51710c110ee21d90a4a7bf05747ea407f82a601fc7fa53dda31642cc07653db8de6197a9ecc789081120ce419888ca7af0b7c34f831ca50715bc2b885f90bf64a0a9eac67b09214f4e25f848a84d3028c3648268a7a31bdc28353cfa5522452571cae315be1ecc56450d3a1a61152908c697043e4842946d28d12f54f3600c8011012d0aae1579276852b05ac0cc429380320044049428d85260a34155829519e14f2e316897aa44300c491080708ff71fec40293c983fe001c13353c782ba14649e2c603036d14be225871f01d214ba65fc715198a44fa1dfc5d7077e00a403f84cc8aa7154c65f52038ba205fc2449202a78704fc85349a786d20ca2389c713069a0d0479547139bea0cd46f6433d9362269c38989d486774f0c19d8dd3067a391a19dc353067637b29e1ce611bf60d0479753c1996212bc7c253bf893613429dec01b004203b2910d22103cd1df62e2877c972f4c7c10a869f172d4eee0548280a6a7097c12c8a8780b6086a182d35305fe0c14543520d8cce12bc03a920d08f94ee63dd82bb208135760ec8d5d0d414ede75a8229044e087c7ce8cb71cce4bae02081f484f302a413c41418ba20504975533f8e7a0caa991c61909b6153499f5183809e00b407b8070a283450415f93290569450602287bb0d420aec32280a905c60a0272ed3231cb93d5e95791409e5b1b6c13f4f299eae391479683471e513d5e8c18e5f066a3d5a8c1c333067639520b9c17302f604f42d585af02a6460a9dac629030645229d9c39703f20c6c7485305a60a30729d8c13d0331145e42189910a2d4b7615683dd273a0cbc01092dca75f08cc90f53ad80a60b340ff53ab80b6091404c53899c9e08a47094dc99b920d1472a41b3830606ca991c29d05324c8a72ece5d05424e2272eccff053e3972897c63d225d4ea621c83bca74f007c00e801b001e039c8e48566a74b0ea47e9427b8db609ea9d1ce0d1ef20d3473f47958ada15c43a945198eca1eaa28bc5190a2e165c3ca52b789861d9414086db0f4532fe06c92b70bda17c429585b3035d178e33b86c28353178c0d4479b8f3632fc28d53a18f121e8a9cfc6790fd61b0a961c37125854e76009801107ba0ab413f8655065d4e6e0c4907aa73300b433184f1272f12bc23e539587ce325a9c9c2af25fd4b0e17482430425460602f80630b6e05bc1de4df386520cac00d864f043537be6f78df306aa3722884c6dd04f928561cd91808d5b1ab450a45258c021492589c761221115ee2de857a941b175c961418b941a2c4a0abc18b02ad4c6e36e931a8f3b14d43ce5077834641da8c0c5bf230120ee29a883aa1fb43f43d453918e6213fc395538f89ba1b7a9c6c6f72717155c284512596621ec45b54b9196a21ec45c84441888244929c4c2a319ed4c3e095930ea6fb19f43ec535787ae0e3a982c5730ae20cb2976d1c9023d271e1d7839b138d4afe7b284af1ee11af635e92be95cf16941c84427884e2b9a95fc6b90cbd4ace2ae9348a50f137c05851498ade45228c1cff70c0945767198e79052e340a200c401162114b626d852ca28b1d248934a2d831228b28a1c4db0a9a142236ac20f05e1132e36084ca81c3038436a46f98c321be415f8fff8d12142a64fc65f1ffe327a2bcc4db0a9a450a24cc4990af1229e8e4811a87ab0f54453513d8c164c1235bc4d90d6d440e09f8172a1ef31b41cc504d8b46440a219c433158d412e3a2913c904b4acc3d242578406095a1eac82507a92afe29f8abe9f9f1a042304aeb83124a1a558c3af075a26ea53cd015015a09f2450c3a1076a272220bc4171561226e12e82570d7e41a2104c20901e5226618881fba0e607ea44ac82b0ff5223e2c490d10b151dee03b8a788ef3011482044878bae0504243477783be076c1c846b78236049406085330a291ab620f8aea8ab71d5c7e792b48953089c91a44a7808a402a242c3710f4904763bd935713b204742ad8b4c823b1dec08e8af30eb205343bb8b470b7e15ac3108609090a2cc4972904b224e129c8bb84a9112515e606d8719111d12163bd811d15e61d643bb8b470b7e4d5c4ec92e5209622640999180823b1dec9ab89d90c664d5c3bd89d90eee2d345a386090b7e047459892e525f22ce42ae861926fe29bc356889b10d215e42c884db168104765a3860902aa16fc47d88fd011a175c2b1906102ea0e4c9728133027a04dc2be90cd23061adc5a988950c4e1de435584d3099e457445085a709360efc5a08ff70a6e047459c80ab0c3212148a24777a6ae1dec4ec87770c56156e2ad80771671)))) (q (q (q (ReplayFast.packedGroup 6 0x20f446943a1818a23f41d084cb0bae430c48e88b91fb2009400f862902a24294802860f0ed1132e48a856109950e8646480c511fa242c48183a1039223123bec5cf23ad0e861d087590f6611cc328801f0392072c45891950ac6231c10c83c11186182c29b877d04523a7a481c0c511fa009400f85d7123a22cc0c18151214a06bc9b3860f889603b2265c473002e11d400f85d30996157c30748d18bae4a42464c8fd1192244406290831222247445dc1cb1175232646891331191234647e80c50ac22342466ce791ae60a3c78c40c591fa031465c9133119a071445f48d1838a22ea463d2a3118d22de06b93e8818b240c48a88b712164f3c2e191e310c2210c95580c111fa031446888d5220a420e0e488c891a3170c8f1886110864aac06088d1220a2abe0e488cc91a3170c8f1886110864aac06081c90386230497c847323f2441408e88d0818b245445b890b279e13a447e85670b86478c43088432556264426c853b092a005c00f88bf1236031406392b511b223ac48f93e7012a2abc00648b7922a23f48419145039622da8a2c91521064514012801f01da23f41e281c9039622cc0d988b103064ab40d7514591fa245484191450392072c45993e7116145161e286570c32196c3c793b51167070c0e588b2a27b3be41458f8ea137035c8825083a54624227f9c55d27a13f660df88d291ab070c46a460f812613321e8c3d1231e183a78fc449278d132e23984750ba6157c2654dc982ba06d26e3c449086a05749e24c758b763fca557c8cd00da240a54cca991b8e0ce41a18dc8854f3f54a149004851b0a9c1464aad9e522aac78f8e3695573ca41a58e36954f0654841483d82ba009400f92b901da401225ac83d09692a96311861303124522550c18908a116262e88588953b18a40c791489533371c63a833706823952546c25325d52a2e2fd85f50b6d280e043812493871b4c913470795c2103c59147058e0a18fc383495792ae2e445c64957a4822d4a470d1d903e9237e6a287731ad922ae37a92fa807319942578038908f043c18b4839849e402a410c6c9241520662df91448f3b184c8b5461f820231aa30eccf5050a346a2cdc48d0335145624a847b09b212d484d85148ad7187424a856b08f621642cd8839108e187a0e9c1d30d2e1efa3cdc6f70e5d18ce8df86a08bc3060c8b345c9843e3dc40fa8e568aa7164424a915486cf10943ae83668a0b10bc89e44d78eae1e0c3ce414b8c66270c0a588211555052e5568a99094a052c5458553140620a4546815d0c66270c54b8183257242b43098fd5200a2a3c5448aaf081603040e28757256a255c45592f7108e2a9492e849510321e6c2b28aa109ae1f4c85b8505007e04922a9c6331539052e31989c30296280c0de81b9284a2aaa0a5d41515562ab43ac8a990b9218cc4e1814b11c2237c54b8a8f038a255c0c18553154a187424a93551126207c4c888591fb215ac2f08a8d154e25148558aaf0886034a9aacaad0b922a5c8a29355154d505631989c3104307245474367a14222a4410814b06360d9a319d133155618cc4ab81cb151d18ce3198a8e942b1d243ac8a148c6744cc55588e111be18cca0a8aaf2856280c0a890b127f610ec97b8a8915422a2c552875d27f950ae89981c315555056319913315561fc4a0a506f808e41ba319c6331556102446f88e10386280c8858198a853035c227542782a24af26dac44b23412a668618a988c3f12d4035861e952f2a5c6da94259972255a6daca97151e44cc6da4efb88924c226dac1c5138536566ca82c705a23bea6cacdb5058a36526d1cee505860b1c750862f1b45481e8ec918c85af3a846d182d71dc9452e903912f864244ba4a8d14b12a614fc4a8417d82fa0fea748cea31c260d0c7485423a8463a7c10f8e4ca84708bc1128e16a843207c7ec541f81424f22a0ec64f0ece0cbc1c5541b859e3a429cbc031272d1b7e38486dea83308cc75054178c0606c241dc47b107550560e18a02a48b0dc49225413807e0512246c047091950460b781690b6d503e2a79122a81b193c3614a9d951e06ec4e146378c2618da54bca8f15561ecc5564a91952214ec54e4a91952e14dc548540b87ae0caaa04c52b0e414cde8269336a80f17442c3522d845a1a54257866d007748b44164039807600e2100c0510d2a08b410051a38982468c04a4073906e1f3c039540582d60f0a9a1d3252685500e0219130a803195433f84090ea6185c0c4908ea7ff13b44c1520987c21d0419751a3a5ae123289ac67508fe44d40f350e3a1c6066a86cd1a30af51ade86a85b68c3f125435b45e58dfe43622edc7ad0b8a14ec2ed92091086211c43088ab0c36177430f45db8b8a1d5c2f285db11454d9e8028629003e00943b492b901d94d2e26c934b26cd468e4278843103143f68d190fca7fb1ec420e913c8a27182c29b8512a18f431c0bd53fb8c32060c885819a891312240bf92d6a7f3186492b53f78c324de428549f5928e296c0e081c713ea42944db53978cce4e5a1fbc18f0f12110c1fb53c9820a02d2446c6970d960b649e440f187da4174078863f111948ae0ff922b0d6145d61d487570f5e45d29fad11105c646ba9f9c06105be084a87ac15321e940e681c86d3212a09fa9f8c3351e894fbe36480a327db02f48338266a7d715c419753e982a2) (ReplayFast.packedGroup 6 0x33b412886911806417c375932b00562ebc14182b317f22f040838bff09e21204416c8370fb602fa2b7c1491796339c5cd8bfd047e2ebc2b7828305662ffc331882d17f212bc9cc84f1106a221443d90750d6520b60a48bcb0bf215b42f591072716418a2b7cbfd02922f2c5cd85a70b3a1b5c5fc84d1095e20b45899327180615bc5e0482d97f22ebc2fc85eb17fe142c1518ba68adf2e6c0a48bcb02f22fcc36b8bf9095e08fc2b68577007229cc54a882f04860fb45958be905f620b20bccbaf02f205245e5859d0ada169c2b7910720c6155c269456f9736041c0bc8bfd02922f2c1c9856f1782058c11d8bf9121213c45ff83511626300a0bccb9b02922f2c1c9856f1782058c2ce85ab02f208ec4228247175e339c0a48bcb0bf217ac82f86eb05662fe42858bff09e226f2422c39319ce204c19b8bf0902715c42b985a90b560cbc9ab832c8d2309440fa456f8ada15cc2d5859d008a05ec0a2456984924a022a5c695275915260218fce8a8f19a411186950d6506762fe819c82932fd45f98149172233c20a4cb9b005e33fc1418bf517e608c42a387e70fde1fa41f6885f101215245fd811502923004254831117d20b041698bf711b22ff43348d1282932e6c2a48bfb022a00bc11885470fd220243f7885f0fda21343e68cff05062e4c2b4854b17fa12c40a48317039201d22a5cb9b0a922fec08a802f0462151c3f687cd0ada1a642a5856f03b600545f4805100e2129425693d517f115265cd884510262ff43938b9b108a204c5fe8c010a9203fc3488bbc908b2e6c1188cff03c20ae4422872917f91a465fe8b9b18021a44603484599fe0a0c0f08baf05721c948dd8c00902733fc0f08d5105711a4e038800701691a4601782310a8e1fa440487e707da33fc1418bf517e612a44098be917ee0ba446c454b99fe078415c4549805e08c42a387e910121f9c1f68cff05062fd45f984a917d2092c34f831105820b5418e8bbc89530b3c254451b85820c420a4c115046200bc33484b1009e1acc35a854900e201d42a5868f0d261a442e584d90292216c422851a9aa315b425284af17f213fc3aa4d138d1e48fa2a3ccff0506151c7e54b918ada15cc4abc16b282522464ab889117222d2a67fc14b05362eba2b7c5710ade19dc89c4cf18bfa17ac0cd404f809e03fc0384bf58ae20d1c1a6834f066a2fd45e08c0317e233949928bf716262ffc5d782a9080e116c5474ced8cf21e52673c5fd0bd6067a672c5710ae63cc22a3c6610ce61e5460143f388fa0fcc2a34cdd90e202da669c2871aa1321e96d929905123b9a641cc8305360a8c1448e2c9907320c67f82851a49320e145829d19e131d61a793f098bb21d443b83ed10e2432c00080bc962719fc3ca4ab18ada470a557cecf1f8608b4668495792ae22443d68b4c955b16c43d08528954b1d8c3af88aa89d713ac6b28fa709de3eb2291c6250b4e148c302489192ae1ec43d78b8a89d713ac7db84ed1ae513ae27584f11ad10d2e226935b08a50d26448834b0692372c1a78df8953b2cc423d8b46867f0cfc71b8f28867f0cfc556434b91220d241a3834b1ba1247e34b8848923b3f94226491b87d217521f5c6cb05b248d4835826687d30fac1f44911805a042403844578ec2115a487c37b05d237ca30ec61d05360a2471143f5831e0fd2485c4af08fd108e2088422921300c49064903805a496236fc7870dbd00f601e913491ff1d9480648f985364eba479c60b18e9029614580a491df0bac92248ed86d2502a475c04127552366125927a904f1ce441348d385ca4e52292c5f90a4920e6020883890970ac442544e7815e139a467c0af2211232694b80c4918f23fc06248c586060bf454748c38db24d32279c60d09e523061d48ab0917318049604431883e10c245ac78b1625204e22f88129167186430b846091630bb47d048a38cde3f2a052c2c7014a49a2097c3df025e3fba433c341068a39fa430c861043e08a473648619d7a08cc70b47818f02218411e823b190d21863c08c83047e3a823c0c225044e08a465047698ed2087c11293888ed31da411794188ed3384c11e8e188caf0774008802501521352328cce719da0ce467246498cde488a186c30d059e0b3466e430d9a260b5466941fb83f60c322eac2e7245d132e0ae9334887f0c3c83981fc8743112c38f80e921f9031647e83a1122a132c062891b154a1e242ea811d037e22fa1d0c91b2552031408e81c31169031606288f30742245421f88d9253e063c00b80270c26401a2eac7af123d10fe46c862902a2192432886570baa10fa32bc3a11229194646c87f10c930e84062913311dd132e06288f28743031446c88f3074223f221fc8290ed10e861d0847323f22aba1d0c83d10c2246c2e2862b1216195c32d86510c9210fc54e878110ce1d5c47e890f0c120e84474841d1146132c29e92a3117d219e41e891e887f20f448f891b12161d5c21f88fd27fa0e84475443f8c3224221d0c43f234242941d0460f8c1e3172430c91b018a1ecc47688f9107b439c307c5b51965144e29b860b0b26165c30d886720b5132e48a89090a26247a1d0c1c910c1031646480c511fa242c1d084cb0c1e20f44594861839622c2307c91d0b8a1ecc0e481c3118e23048f190ad10c24b2446744cb818a132c1d080c511fa430c48e88b9037e)) (q (ReplayFast.packedGroup 6 0x499225dc4bb012d437e062855515450ec629a90de873b0ec41ce4fdf85c21c8256bd3bd1fbd29864218ad68a271bfc28993fc87630e7c1d88a608a2b16f429a851483a7074c3f75223818a4722906c47b1f093d362358f4ca3e7107420f8a0aa3df106420f8a12a3db10642098ae8a3b307e474e51cd86160c0c52d4abb883a104c55d462181b21882411c15300f205ea40fc5b70c7a4f8a1b1c81f10460d8a8e1c6c125413f6632186bf26a512ce24a853509652c7e582840d163d3d6e7bf84591eb1272613e801103e526ee02b89ba937f3f7c19649658eca11247ad45958b4616942ca49598f521e9c2da93c4912f325c2ea8fd8902f0e544e4439d873a27222cad4170f490e761ce89be879f2594207895886c70d8c16183ce8b270c6c44b835b102e16542c9942081cb06340728028904b337c0818d688a0b1d74282439987322092851cfef1f291cb62ae91c3024a05ac37b855d1fe6428c39651c38dee05442ae8ff320c21cb68e18125024213142ea872ca387418c15c51bf8aba1bdc7f991a9898a1cca8d0c449073210d28cac6ef27b5455629880c497132e243d98b46831f1e240c74ced8e2e112c3d3418f831e18a422190e719da3faa8a4c2e90639451627383e8a25f0e0c1c2912e899720a4265513986f20ddc89751358ed21e04741c0410f750b5e16b8d891b22484c7414d8985860b1c6c449c191820e9c1d289c0a21323047e950c99cfe08c46684299a1920a6414d8d54a193397c14f8d009def0a1477b4f2b9e5642ac14e8c749e570cd419c91f2882310447958e47069e3d2a855ccf305463902854c647281910462088e5706863de2841d1ef23d941ce30e8335067239e27d0cd71068a34ca675cceb1f4141ae028869523512f06332876d17813bce77a82d51b2514ae23b852a91b7236c18a4287850e3be414f8d28850f0a241438d569a87350c75a82c51d1d350e16182cb1e012df638682f096df2dbc72b823b19012dbe118822f19492d768e6828726b12a8e23a84770a52031254dca9b053e0a846a14a9b9a760a8c7a94a9383ba1c3464b4a9195222a8c54d853f152514ae23a852b01892c7658e8299053e340a58ecd5705363982386c719018a1c3226bcad917062e1c58e8b6f16fa135c5ae4c5f98be35541448ef698bf0a7c1438d2698a7314c114822718bd314e629823f1a1d334e8358ef30512334a779d06b1de60a7c692506b85420a8c1458d1ca0b70b34742500d8cba1d8401483270e8514ae2aa852aa00f010497f4fe5a66a0e3c09590a89fb302b40d74ddb9bb6377477483451da1376e6ed8de1066e3b6a6edc3510672376a7e7c3391ead3e866ef82a319c53d5e69382a31e2d3cc61458d7099d70a241458cea9e5f1f6432393249c5b38b49ce90689e53481c2c34e9f850a0a6c6944bf5a5362fd273ccd01051238c25face2305163942389c71317ea374a34dc63d0d361da25e7c339179d393e68182891c6538de9d18df59bea0d3c1a88dd29beb37d41ac8e569c5b191432390c904fd385e123905e9c2701048204df99e4a0d0c7b94dd1851233ba3fec7fd053a0a6c6b94dcba3ce44cc0a24d518c0217c49bb4d13808a4c9432386a0899746bc0ae81b50996507418e4cff8bde4c4a678c5ff0f3e14c2673c23b0462393a2f2c0c70bc9272e0698427830642aa211c15102e9104619a83391cfd0cf619e8ce70822071c0dc8a2a88230cf40e28ce68767104421183b3084210b450b43b3884e28421d1c3a307660ec41ce89ca99db16a47ab4ce7867a339c0e481bb1279339e4bd81bd12690fd622183f499bb0b9c02b8521023226ea603c66d006e11f24ddc0a901d90e8e1d189bb076627021d1cc0714be0e8c5364c07873e0ecc53147c799ba1f1a601c66904723f2a1f5c0a304420a3c1f54793805a1e4a469c1dd11a64a12600c88103312ffe12388b097fb1a0c15987d893db0a2c4f3c0ff058e029440ac8150621171e2e389e70b7617044f6471d8f0a1e1c38e91ca97f70d24992833e97ef3dfc5fb8f2e97f3076c0ee82f087331e143c3839923952fde1e68ef897eb395c19b8e4697e74bcc9904bf1a70a1cac33d86790b0d2fa62d887a897b3080c1c84bcb856a464c54b4bc180a61a54166922a977b17444354baf8c5e3ac25d3c04503e92e960ae80d7036d2e6e2b993ea84f30b8c13c4b93820e02fa415c2cf10552cae33d93d2953f130486e4a9585aa0c420f8c1f1062129ee336846494ef413c08580be88cb1b1c2324a7394e608cc1188ba494e72e5411f8bd88a9708a42a548ef848623ba4dec2e5055a0f646f249098cc61b9a46cc68f0cca08f43b886b090b71a8c175821a909b091493248458c7e482a415c69703f9204e365856f0d1e201441587008aef4944401456f859248ea0bcc2c90d964fb20a4c149179605e45468149179605e402085f90ae215b42b985eb17fa15bc5fc8baf0ea2300c4098b91049e2f043dd857717fe142c2788a7704520d145f48bf106d60cb2409c81302922f2c3a88c0317fa2fcc3b8823d175e15bc5fc85f90bd61a0c5ff850b054613c453d81eb153d204e0a48bcb19ce05e43a88c0317e60104350824510260ce45f847518ae215b43a8456f8ada05245e5906302f213048838ce70bf217ac28482b30dad1206278890882f305245e58ce702f22fcc5cd856f0cfa) (ReplayFast.packedGroup 6 0x31e0639363039d07e65778ac703f229aa0e7c1cf018e20a415b43a7894a159a15bcb4d018e062415b89310e9e3e541d1d37117150ade15b92c0839f073c06342b7874e205a0e7c1cf056e0e8c21c845d1efd0e8e15b92d10746073c15b840d228e06242078939125605343ae92c3135e24c40458b73170629fc8d68b7f16c216f42b5440f87260e8c8a38189149e292c8f791731efe4ea45208931235a291c8468a36881b0eec96842b7a56a28aa0e7c1cf149a0e8c95a82b725a20edc96142b7856e4ad417f877a839f293495a92d10746293408e83a3149a073c22a92b50f122bac4638c3718722b7417d8baf15523be438e827116fe03246d980f300be018c0308eb1059e3e4c3d085b7077a05bc63e43a3949a4ad40df899a873b0abc52c42b795aa01dc56e41cf9efe073c15b84c323e610cc5a742b7956e4ad20e7ca0b145647cc20a84c31425031e2b0818321e6031a091c3ed2109031e2b082b7018e035c09192d1039e36cc07a811b049e09541248b1d1f160c169098eb0839f035c09192d103062e9445b83b882472e8447b85630241031e2b082b71742060c5a680c702ba42b497b895b0246470448b87070332067c09986070c2e135c9988f8522ea4aaa091c15d200a0c147ea40c7969a031c1de92d0818f158415b8b4d018e048c07a8183034a058449881cf0fc640ec968839d043a49c4045933119623e144ea8acf095e0bec7c581e704a239821ced0a5060b0c148a081988247231c5d0910503660e7409183a311ce41dc99887768617191499542b78ac2103c95c840f05820adc2b088a1138a10347bf895901d20bbc17182e91f263be4758830b125125664a6892992de259c4cf8367125125360808db29143158420782c1214a441417480e905de0b8c7588f931df222844ce830b8d961a5c1858309022e04443fd8f871962217c2b384a5098213247c28f8b0cce48e2450c561081e441407480c501c6037447a8c00873b0e744d4440f856e1584063840f11421c1c4a68f7f25a20edc1b8895d1d620b3c16191a691434bac4bd4777959e3e12207d0ef018d0e8e6d98ad920090ade2b083a302ba455c2248dc71df610d43b28f7f0e2a17543c2877712c23be492288a1081e3e1c392913d129a0c0c54481eb056d103e4ac840f163214e458d495995aa14e453a48a1858a2b1a1d1c56123da027438b93e7089633b41d085a30b623dfc4ac80c501ba2d341d18b1f11422fe47ac915525ce1cac39886f50d02159c79684d104920bc28f6c561030606948f6894d08ba3dfc90692cd26264bec4ae531392624cc47c28acf25f70c0c4ce52cd8d8249c44ae8baf1df240442ea872aa4e3129410e8161012232c408889d4a41b36cc882900512ba2b660ad82d5059a3e4c42d8eb0959f2b54567847b15b133c638a8cf10f4547b6563897b175e04440808ef9196236cc9dd85d500ae19347c9821b170f0b3c7584b098be217bc2258b0896474f047c54b09a1e21e92574c6db27752b8606b812093ab4b340e748f7966a23d447b8b2d20ee4cc4906440da3da2c8c2068b08938b2c3c57789d506ce2d3a063c44f1efe1c1c0638ae9158d25864bd896f081e25824aecac712c207144e24917922e2ddc83b9331170e3e12063cb231612108457040c3818e257406180c912f1031e49a8a27018e28221d1c3a313530f047ac493996ee01dc5c6492b95fa01dc5824561a5b644cc65c90c323ce4cc47c28561125649c22b0d1e726623e148998561127207144d44b87970e11ec5b252eb8216355a3bdc77b15014b6e52689af17154b264d78a4ca5572dcc5c1847b16c1266e4cd8077131915860dd8560925724ac0dc92c9255625f2964c077023a25da49cc939133211ec49b492b93a201dc4eb4561837e249c08e8560924f24ac03b8926a41b48345a152c3823a26ca960c3bd1eb12ebe16182c705922eba84ac6d32636425414049af80ee04744c681bf166926a64d589af08f626a295acb3513d301dc5a54939927207144d549e393a206e44bb45618ac2479c9988f8513ba278c23d89e8a55715848f393311f0a2cbc59b847b16894aa620989328fef4c6c3fb52a385c63dfa94fd0670add1e3e36d878ea53b195c98b529b96a204745175271a4e22892549ca930db202b494e52999fba096a91dc2271c3d2e765ce881ea40f174436b9207280d45868b089f0896f12dc812458b8ba248ec2c551a79df217547c94ae9885210bc57446ff8dfe14e406391a69c9334ec14d8e48a3e74d448f98a4ea52f499408f528583d63f625d7cf93175e36ca4adc0c501b214aa1e7c95b079d49ee36580510d2e0b6444ac1ff112a1c021b1c363112525368e6896106060bfc4a64d97818e365a423c2a3108d1c0e34b87029093088442443d38f060f4a92ec66324c1242e333890a95570e4c5554c03805e300a603c4f1180d2e962228ba4a4b3018496148f98cd223e2292c5f30a49491638787090e2a031432f47e1880e1f8280ac62520290f4e21283d2957708749db470795761c1a920c1dd27e948ee39e8bbc8327064c26f8c9e835306a41d84c6f81f631ba4adc40d082a256a91ac75f27054556225871aa0b315944d04db981f636e2552c55d20b11c7638a855527422a9439743b189b20ec223bccc5265d11d623a847722a91c6e38e871aa45f120c283522ba83a))) (q (q (ReplayFast.packedGroup 6 0x12488386931aae041c0e785cf0d0222cc0ec802d08e6129429982ab0a36203443d8f8b09a60e7424e87d50d6a41543e488e3122237bc3dd80511eb2090c7584693843a1eea28dccb11aae041c0638f85021a012401681d5039e1294155880d073a1f543e4891100a21eec1238eb0873b02d404f80a306223be4160839c821b355c658802d018e3e140ea8681039e12947308b1d020e08c40868e611f9619cc7ca88e306761cf480e81a10c2e1d4a155c02d209e1f3428d80b4809f00b4a0f9361009d07560638f85039e075426091fd0e6507567c780c71f0a11cc0e784a51aae32c401681d503b2012434491071166041c15182ab1b661a4c7c384bf1f1608fc331906b1d62018482a92e901520aec36b46939962355c0e780c71f0a3e3c0ea82a3055636cc0838689009222cc88381d9005a11cc25284ef017e1f543e486a10dae087415d891101520134974905488730a0c36b42ab818e3e1434480491aae00b40e784a5283e1f543e49183043a1a820eaccb1005a129473082a9020e08c4324810d8fda413c3e68692818f073c6ab8439021a010420a8f8f0866073c21c84a5021a355c20a8f8f055613247c586670a6600dc23880c708f23be40ea80a30f9e182c3928f9305921b2c347856f1026200443c9047205e48e4357847f0eb608f43a3917688f31a0c36982af0df50aae6ab8f87021e0aac141828724ee3e2c3988561242e02846d942ab89da043c01b8817017e18ec33387d11f16417415587771df1105625284150cda301c1518465106a205c3e780fb110a3e1c0518db308f23be207ec0a101f9043621c8d57039e12947308675021a3e3c58e88171f0e13247c588f904661fbc42f88f6902f00dc08784ed226e02fa07ec0fd0ac11f3e01b904908f904367308037094a105460382a9106a20dc44287db017e02f405180a11df236cc23c810d1f0d11e62648cdd1f1649747c9443988f2073c2528d571962041c21c84651f1e1f3c14388b7102e133a3e7cd57039e1294658810708ca3e3c21c8037105a22747c5823f0cce245c3ea9053016a36cc00380a300e23be43e782af242e217c91c8f92922f08fc43c88f7a472239e3928f92913b355c0e784a5196210e4416810708ca1ca47c7482d894a32c408384651f1e00dc23c8f87099e13b405f87d50fa2411c82e847d0c761ddc77c88178d8247ea3bbc0a32416099c75882c1058e1a7c123831d1b65119601b82a309e220b460344399aae041c01b8e61163a08c40f392210fda001c92842db808a0662084c10909da48920e7cd57039e0b6c7c2906521ba010c8fe8e61163a4b5c7c5803511f21fb4827905308ca36cc7c3811921d10b6e0e78d5708721ddc02082db08670a0c97f42db808210cc7c387290e4a3e2c7c988170fa2413c82e880d02160b6c6d98057113a231e08c8096913b08741228b8706210b6e34182db05aa3be418882af043a07ca40bc68f008200dc8298db300ae046404b821d048a3ac4167810b016a483c1884433806e10cc23287d50fa2411c82e88171f16199c255847c902f1c8c1558f930f7b3be4051856e8eef10e46ab8037039e031c3158c371872398458e86750e221fb43f787e9209e217c404905308ca36cc7c381190e521c942b38f8b1f2614741199239021602fc1888bdb08f60b041698ef9133240447bf861707d11c4673081e711f2087410f8f8b1d6219dc34f86c288cb043c21980be8873355c01b81cf1f1e0a8c33684f108723e1c3bb87bd1f1e19b41518037018e18ac2b388171b6603ec82987db094211947c987270e221c647c5884d0609205e020805723b6094c04b47779aae3e3c278866d054600dc15f87770f7b03d405f87bd0fb51dde7c784f10546042c4a944399aae3e3c278866d054600dc0e780c70c56043c2b580bf1f261f5481d9047180e12ac7c58699151a355c7c782a31cc20afc0f38a91043a087c38c92651d61073e3bb8f85087232c43bb8f8520ca39841188b1d08e6073c6ab802d020e30dc61c8f8f057e19243f6904f20a602d46d9809f01463be40cc933103ba011c30b813b239222723bbc7771f0e32c46ab88171f1e22de39487251f161f8c7c948a19aae00b40838e61163a08c433a91e9017d205e7c3802d020e0a8c33684f1017e1f543ed904709424e5c2328f8b0e4e3e4a3bbd037039d146e0038910839f355c6588107018e30dc61c81cf0eee3e1c39487251f163e4c11f8bdb1df21f8c7c290650eaa1a047308b1d0c2e415c47c90bb03421fa40c488090a3642523f1c23f020e2f6c77c86d3005a12bc333923920d621dc43d8eb10fd21f3447c91831cc236cc15792268eef355c08387771f0a41943aa86812262398458e861720ae004c4a88a2d1bf60d64851833a8eef12b49ff41cf9aae32c40168107018e18ac61b8c391f1e0a8c0e78f870ace1ddc7c290651cc20afc11886490fda1fa4827880920a602d41888db3013e028c16091db1df22cac30b889c8eef32c4151802d020e11e4278866d130602fc9e087db1f16128439384651f25073e6ab8f8f0546041c277895113060afc25681ce8e0f17b49bc4561895615822b5c0bf20a249822b0c4ed0cce489226bc66309e24f9221cc755034644c2219c4ef09da3e3ca018f84882b13bc2788f87081f13047c2440d9f2633746d942b78cfa1b0a0e7d0651f09) (ReplayFast.packedGroup 6 0x43606687230179033605e804f019a0a0c8038b1c819b0b4c7c38f93018e13a40668ef91aae043c051810d0add033606680bd009e01049c9410d882a200a066c2d31f0e031c2748e61076a39841698f871f2604346d98103019a484475840cd85a63e1c730810d1b66040c7c9804f0d3e49b41269265019a146c17a822f06e23d62066cf931b660b541698f870a22040c06384e905ba3dfc6ab80a101761f4482787dd10da20340668705083e0c4a086c2d31f0e3e4c06384e9021a3ac410f82cf1aae00d408781f1017d04367c9804f018e13a40868ef91aae00d40bc42d3809e0b4c05e8041086602f447380bd05a61a0c0278041018e355c27f8f85006e140427c84e9186e30e40bc8ef90da60abc0f9821d048a093c7588747059e0fa413f8279013e36cc07d921482f3028c0bc42d3817a031c58e8e611aae13fc7c2803709d2103c7c582d311f1103e05e80c7163a355c27f8f85006e013c27484c90e220b4e53b87ec821b09349eb40bd809e031c2748f8f017a076402082d31f16198c2078f871aae141c151810f08e610647c9810d1d6208a434a9213067636cc77c80570baa06448b344198cc649742b588850006105682780ba821b3e3c12288b10d4636cc93282e11df244f4086440f9f1e0b4c7c58663017a013c06384e91aae0a8c20784151f26106475882290d2a0cec77c8cdd1b66131607d92128833010402d82450aba025a20acf8f018e013c05e82d31aae103c1518f8b09d21b1c347925d10fe221425083ed20ba21b4827880f082a3ac411482cf0a962234381882b0e020c3c18881ff1b663be4287841901ea013405492a301d9105602080c709d2016c122829d012e36cc07a80a10175103e0278415081d1036141904085a702f4546804e853b015c46340bd9f1e031c2748e61053a02f47c382d3076b3e2c1cfcd57021e00d47fe88f886771b2416191590ff50b4e7c780bd1f0e398414e866f009e031c2748d57057e141c0878035098a02fc2b586150faa1f6c7c985092076128426f87990dce087c3648eb1229a3be2086c6c92052029205ecf8f1cc20a7406384e91aae0afc01a810d1d620b4c7c5823311f240f43f686c70d92413c7c98ef9017a027c8a6410d806a0a74337804f018e13a410f88a30fce1fb43f7905d209e1284410810c85a7013c2648e61053a016c936824d14aa08bc7ac836b016e0cea086d05324c2103477c40b782d60a92027c0c709d232c41cf804f05060ed47c381151aae0a1c36980b71f1608fc258810d1b66485c9138f931d620b3c3c9410d805a02843e39182816f32c4086839f009e0a0c1da8f87050e385c75882d3044e01440638d57005a045427484a9059e1fcc3fc83ed10e21f3440380b712220c5404f80a1095a29646d98f8505c640fc1288f5a876b239c0638d5709fe3e143f184f6809f0e7c0868cb1018e13a427e8f87022a355c01680bf0faa1f44827887914a61f2482e880d0a5a1ddc7c5823f09621ad418b8911009e01d41da80511b663d64758882d848622c23dec2c303fd1dde1cf80c7021a32c427e8d57005a13a47c38115017e1f5452987d120ba1c8c296cd5719623e4c2548eb10f7a3e4c6588f87022a0abc4e18db3023e14b428889548ea707fc1618ef889fb031c27484ff1f0a355c0188107017e1f54823939709ef1ca47c5439f821a32c406384e91f1e355c01682a3020e02fc3ea87d10fb6413c43c8a53208e1f2482e84a1101a13f477c84f71f0e141c83a839f1f16198c11f923e873f355c151802d018e13a408380bf0fb612843e887d510f2294c82387c9209e203482e84fd1df213dc7c3907500921d4c7588051044e490c423806f073e1a447ac4753848e1baa27ec2a30d921ddc4848f8a89ef13a415187531f26041c61b8c390e4e3e2c331823f272e41d418883171f0a1ac427b84fd105a3ac49d682cb1b66246c7bf482d85821d6c6d9890305a20ed47bf88ef1eb11d6e35186d90a42175431784c30e411d4e93084a924ba19b43358eb11f163e147ca82470092402a3a3cf5b151d043665880c709d2398401782310e8e355c58e88a1020e3e1405f850309f61f54827903b101a23e47c5810d05a71c8c7c9410d820e2f6c77c8c37187204341888db305820b4c80883e91efd1d1e6588e61046200bc06384e91f1e0a7445187ed209e2e4c6ab46af805e49546014693a0ba15ba31fc66d2681152625f90648a373be45ae9232855708cc16186690d2a151c43a887707da1fa40ff80011f9507561bc85b6839f0b0c34a86b310be1fea086c0ff1529031e6ab81cf094a031c7c281d5021a130402191fd1f0e3e2c15593931df2028c0878693050e486c7c9839d0622202c403887920ba099c31d863f0d650e7616382c31b663ac412288b08557031c7c281d50d02355c73082ab05060a3c81a8ef88557031c7c2810d23fa3e2c3348d57006a073c2608f8703aa152430b80430d0211cc2528c39021e08cc47c91bb0fda1fbc3f48f93209e217c40486cd20a602d42a386b3062236cc04f80a31d621a3416080570a4a3be40ed8c971fee327a086c0c71f0a0754086804927260a1c6ab81cf03aa031c7c28681021a01249c98ef9014632c43498107116607640168473094a0aac7c384bf1f1602d43ea87c9122e01c4332804d1f2a238c82a42ab83aa32c408680c71f0a)) (q (ReplayFast.packedGroup 6 0x31c42b893f91185063e1da82fd15c5026e04a804f0c22224204ac06908be1c54062870f0e121c5c16981d9009e025404d8cb915c6063c54b82bb056e4a8405f82ff062a01049328199094e0e7c24493111d5e08a47c4439f8132006400d939b05010c5608d8cb90baa130c1dd8303873e02fa17cc715018a1c3c3848cc511a60e6215bc09b009e01a4169845f012a32e438b8ae3031e2a5c15d80f50e1e076433e82b70c3e129430b910705f20234932851b09f202fc1128d0b1d5a119475342f9860601a20c7c2f9017d026e027806905a6117c04a871704fa184c8998cc120ca0adc04d873304e6063c1ce83c307a1063e838818f0ba909f618a8ae2812b1c54062870f0e121c5c0ec80951972470c139848f0082022c03d91c70946066483b819f0bb217ac2a881eb231609f22a8c715018a1c2431381d9198a16dc094907a891f1c2438a871706061ccc247811a8a371c5406281d90732187c30b8715018a0ef43a7836921ed123e062862703b2175490b80a90eb6066426191d1107a07ac12e85eb01e633148c043038e4e049204ac7090e2a1c5c0ec85510e6609cc2b5848f0082093c90e82450606184c8998cc10c3e02540f5801904f90c0e1da8ae30606146c6d68daf19b236746d487732041123e38b87150e1209cc2b581d9073a123c1da86132266187c0f588ff0779187e38a80c50e1e1c5c313861e876b0ed44bf448f8e2e1c5438482730ad60e74247461fa48a31c41cc85710c3d188e47f850c8a631c54062870f0e12189c9228cc518e215c48a5448f8c4e25fc298846b091e1a2402488b318421e7c30fd145118515ae06281d9242e469429645518e2a0314384871703b21c9c33e825304a21b04662906504e614b40f8853192fe11ac953898e8a5b03bc87385d48a2314446c982c31b15146e07d82cd1a151446163905a822b04540838d4c88bf0b4c034804f112232e4309913319824194288809b056e1ccc28d852d04e60e74172845e8a5b0bbc1e1839f091e29ba28dc04f112201a416986131982144415b87330aa244cc65c809b20ca188c13986d909ce1c84321864f1392146c2ea828115260e7404f8bb7186a30cc61884d7173d146e4488613265628b215bc699056d1446169804f00d209cc4488613198241948998cb90a22175428d87330aa214b4172845f073a010404a801b1b96066222fc89112fe117c82c8d491efa3dec3d784f116f514b606286d90c2607646f282810e4207a400c864f20aa2fcc8c5451b8baa330483286990e4e094c12887d30c620e742d089990a360b9438c848f12f225dc7c089748a37175436c931b281114469b188908a072ac43a741f183e232a40818c6a89bb09643519352895338546c18e5b1782397a198c3ef0e820cc2249c6d90d463f7a18ac49305fe0c52249c97f060202fa23ec0412501082e2548b38817f0c5453740bb8d2e2252001c0bb000602fa075c0a901d611f424940cd8b5217ec3d140bd8f121e1c63891cb0416081c2264069809e09cc39780bd0a9a03142ac872b05a603341298068819b1bac9fb40698cfa18640ec804f048e0334448862725ce1e8c9ad85b50b5216c466284dd0a1618141f4804903063fdc034844c80e300b403840bd817a1caa27ec447261113ee2d085a309931aa489f40bd85a62a3405e44a996ea1ec45bd40bd85a602f45d38198817b1b0405e80f505a6091c1289065099212a464d44c98e5e14cc05e85650aaa437c1699065048e19f4027827303b20664099846b0d56224497387a30b4633143af874d23ae13243b78b45166e2cfc9b58b2e899313247c88eaf152e0b3c1378ae2895334ec54d8f55254e3a6c01684a926da02fa066c0cd009d02f6169867d017a13de995819887a30f4462c8cad1936329c23584f112ed0f4627b846b091e4a9c1e882dd12960bfc4af44f99a763d4c2328f4e89ef25244bb823b254d0f4674d92a7044e252a002cc59021e001205ec2d3017a013a139c2bb19a62a5a05ec251048e19f436086bb20ca1cbc0ec827303d22a5c6698a9b08d602f41e8874f26221322139c1d904e513266aa82a31f1902f605e93cf1122159c4bf86db0dba0e643d188c50b622b8c171853084e71cbc44d82bb04e6184c8998199033e479c0c28144891f117c7a64273817a4f3c44886db0dc609cc13786dd0c4e0e641a58183156211bc4bf93110216355223ec05f01d511ce3af87a2862b0c5454044199016201c5298415a0ba2232207d1290f450ed64d087b313390e7e1cf8cab04763d421cfc23f047a326a1cec1110c3d0c563d98a7c860b3bcc16482c71b610b4e086804e818f1294247402f805e031a0f8c11501fe36aa086ce5d057e2a5a066c3991121031e088846f03dd02f62b38891279e32fa027c0c709d230dc61c804f017a0b4c7c380cd03e20104341810d1f160c1414181f3043a09141278eb1073a3e1428184fb1aae0a1c08792171b66152c16683ed100e0c547ad82e507d24c021cec6950cce12ac359887510ee0fb4418854b08fa36cc00092170ea50c161698f87021a3e2c0f880cd017a013c06384e91aae043c1828ef9073a028c05d87d1209e4174406879706220874114823d1d623d6402d927511de0dac5fb43058d060104157921703e636cc122830483e32c74730810d1f160b4c7c380c709d20e7a0bcc63b2415) (ReplayFast.packedGroup 6 0x2244236862722ae033410c86430d4a0e643d182dd0bfe180c5e580b108fa010401492f5029e175c86241d586ee075224fc0fb1b05126e6a780fb1b590b4e37a86f105a507c600281f104060b04236889108ee09241228731279e02140ed804f17961b4c16e91cb21fa19fc37a86f30ace2a5c04887051c9111de04286ec85a7076c05e8476851f0a3c8fb84af05a507c60428005009e1c8c39483b503e249b427e8890810b126c0428005009e127c29687310aba22442888697179623fc28d46978d061a5c37d86cf26b5127e24d8475010a00140ed804f1122455c288849f07320b745e581f3001e010410c91530a6b193437d449f8c861a0c10c8bcb0032127a296c69f0e524a5a05dc0bb1795126e0428005009e1a8c392811f24ca0b847418bca851f0a3c62c40f39dee397a042c0f3010a0012198c5350a7e14dc59442d38d523962079c511152e03cc002804f05a6091412691930e621b4c2ae86fb0cfe224419888ff1fb10cc610182dd06620cfa169c04f01e6144454b821d01ea047c8a987290ac6097c8328683206a0c143f182d309361dcc23588db0cce1ad435884af0d1e32ba169c2d31a951446079852b000a076c02786f50de21fe4448449b9eaa34ec5ed8ede85a73e0c5ed8eec822b00c448540f3911a013a042c249023500160428891000a1c5438b811501e62f2c4dd82d285331c9414c83b485a700140278725053202141da40f39122076402780050e4a2324341839901e61c5c042871501de06ac36686c5009e00144488715010a1c5c0ec872511921a0c079846f0d9a331429686f7076a11b459c82d3055f14e42a18b3c81e7013c0028725053203cc4484115809e00143928085022a0ed2079c0850e2e03cc4b1849b0a2103ce157851112c5021644e8891000a1c5438b889500ae02140798bca810b22740428e83009d021644880050e2a1c5c0278723112a021412d8bcb00f603ce2ea80a9107a03ca042c04f113a023c04292ff009e001423788910e2a1c9437b82af08da2ce444282d291432b0455f8ac6913b013c002889b8e4a049244ac04f000a2236392812090db15c43c282730f4913e638f80c503ba13e2139c6270f3e09ca17ec1dd09aa434c17e844e908f04b4194428f991a0a3c63d42d999ee079c6a5429985b20a6241bc0410d411f8e77882891a9d1f3e0c18aa08d530a1477642998d523362002c005009e0a6415788910937127c17cc01127250a664488005009e0a6405483070dea127a14cc2f9043a013c00288910da6077423a84a90e62126c2ae82990dea1fe214cca9705321bea24dc04f000a0774369889108ea12a412d87310f9e1bd437b8cc50f46126c63847cf83ba1b4c23a84a9043a2a5c24f80ad05321b168b386fa895319dc3e742f9809e0be437a8891000a0c1c23a81dd0da61fe2183d3cf0da6077466291e527424ca217cc04f000a224424f80a9060e02fc17c87290241127e52c9147262d0c1e54b80bf060e0ed214cccfd0cfe0a6424f829b09511aa60818d4c8a3f042c41b451d8032454227bc0130651127e6858bc119b1126e35484bd093d0c2628e84e685b3043c07d8daa822b0b64087811519510b6608a8c5881771a0c27b4005809e2f2c34181d911221e44436821d0fc6001486f849b0e6204642ae884706122a5c37d82d905121b1405d449b843a1e4434181d904a61f3c36286f1152e0b64184828901773a1477a80bb19190c266a98d0b1a3a49ec62c40058fc621b4448804f17964f3c1da80050e620c2434181d90dee1bc466284c90f46147c638849b0acd0c260278bcb112221b49e7868303b20ed400284fb06121bbc66287a3264e42ea184ca97076a013c34186fb0caa1f643718cc318be0c24988400584a61ca4002486d9122013c5e5868303b24f3c423886c910b18b429a486d979647ac02748478de21fe66628cff0f450b6616c82890ff120de0888c588ff33a141678ef48a6b2cb429a8b3c8fc714441798ae28993331426447cf998a1f3a3e9c73925e51bb61ce83b4856f0adc31746e98dd218ec37647cfa5ce1e8a05dc05101751f1e3d1938f198911b6448871715c5044e236811280b3016464747978082402a038c05100e11e4e0f690410c8a45b23bbc5ef21d51d6e2f891188227044c9e54747a3a21d1a3a9d07d23a11d1e9708c968e231c6c44847059bde3f4a381c62906791c065b387b316c51ade05187ce878305ac1e0469986d2113a1d5c8c113820eac4eb4697842a084c321800f03e50b666a98d0b05b23472318c6950cd21ac48dc921e8a37084c10a801924fd09ee3d193a104f50cc628d87a700420cc230fd33d043617fc35287a28ad744741de455995922b7c3d88ae48aa3033431393090f52168c98f449f893e159a28dd1471e5a1e9a27cc2e50e35123e4bf89a10f5e268a22fc4f10f9d0fa634a86b087a344945b1439f8e2e224218ac4af08c90bf613890d4800b045400242f985f2087c1148e5a85f338541198eaa85a73bbc1618ea8856f130c2ea427d8dae4fda139c3e91185063e6a580fb1b51043631486b68137435480240958e820caa034ca6b038227e2027c069009e025404d810d04e60adc2ac855d0e2e09f40c78a96856f076430c87330a0e142433e85ff0c02137c0d0843705f109f60ec8715018a1c3c38b86270c32156413e81eb248a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b123f1c9151176031429580d911a9170e205907f0765107e2e191de883b334c15dc2bb02950af62338004851b0af4146814a8837106c5038abd083e2ae220dc41d08362e6220eca21083a285a1b1c39506360ffc1b188188eaf10bc08d454d83461222215c5c523690fa63ab9030860b10ac182908683572e8483b4135826a06aa0d8c54d036108ae11583e883ab019c0ea47c590520cba3b3c7670c9e0e3c1c683d72649040e3e280fb020634fa3e2cda1021e335a3c6c15524561e3236bc6d726f51e6e36b8f288f1b05547f28386810f256c043477b9d46087c11382291caa328c5468f6e8ee701043c046ad8c2a501a043d10b174241dc8c586ad054a4504043809a8d8b1b143b4442f81b6488a07fc42f0dfd01de03b80ff020e337a319c63314091c7e3fb82808e370cfc84483488e23155c91742359cea3dc411a8cca82f716842d9817a898f131c2ec460b8c1645da304c60b0c122dc21fbc64503d60fda382c13f0f8a28347fb463383824cb227bc4f70c650f2e79a83cb1e011bb6376823124751c0665b81071abd1bb6640821f19151b3e10a82130c9e41b2366c77b13f91b169318b968a370cb419f449b8dee15747f9851b171e4dfc375849a8bcf1da405f44b3a1b2179c25946b580823572356d14102351aa62d1875f10d51a5e1c9904a856f110c15b43f78dea47fa16ccd470ee235da15bc60f05b20fda126c2b7049918c6111863084e70b9413943ab843a0eaa084c4ad0211010e02191a285570a14155468da63a2a7a23bd3a508ed188e170862289fb0a8c53d419389fa4ada011c0230325164e1ff85928cb708b4835417d8f1a05f2326cb132801187e32d900c8c27087489a45d3a32239e22e6c2c910250886110891e8b9703a406291108b83464c98b8e5c8b3716d495687a48b2b14fc4ba451d8ac6147488a45798aaa4bf22a8c1cb131514d629e8b328a5b3a7c7274429882610a2154cd29055238ca28ec56314050a4e80282930365127e24f81c90a39127e24f89d889b7258c0748994888f07748a7889e8363136c0d840f9888e03e4062451f8892429228ec1c712fd146e2ae879a8a2b07244da449f839624b21d7c9ef038a26721c4cb4d145e07044bf428f8a8a150c593427b809e0cf20dcc44b21e202720d8c71503622ab49d041b18e2a2fa42bc41ab877a11dc5fa4135877a4e945fa40f98e3e13f205dcc6718ca0d04634404fa3ce32e4027913325c644cc05d404f809e265c3099133225a03e42d2900527ba435a07cc44b1612165431a4085871226fa03bcc6f18c501b665e8c6309e23332027c06d00ee03e4899806d0c2218ac65c804f010a25fa07cccb9225a060c2e986110c2617342cd806d0e9e123c996910d1f6101de65c848e80db44cc8f381ab0c2201dc5a290c3165e275c2e0806d0c260a3c8b58b3e80ef06ac4ec80770356479c3088b390c2633042e5851500da04d407c916b093d04d65a3861304f645ac5a04077a3ce06ac5a981ab168e1d5c07a81b9035604d4308862b16f62c343ab8077225a060c2d285cd03622dc42059087115221f41d7883e837306ac4ec86130356479c988874f03121844861859b037203d459c8b47166228bc036847b090a32ea0d5c1c513e2146c30891e721860ea44f987570355146e4f987af13e1111e223871a85a71ab416945118a22357a28acb3116d61ebc5b34511821e3e6a24fcb4716622d0428a8b3880ef058403b449b8baa0ae204cc05b013112160c18485003e438a242c18321c61474007801d00ae026a23ec03f22fd0ebe1d78b3688ef271c7e9447594da04744fc446d822204040858c50885310ac2148a0880ef2cdc03b8a24886302a416f8efe87ab042c0888c5a873b27e49278a66860f042c0888c56860b1e0c1ea42d385a6492457a424d849a24d2169c43105a50c0e67483411a5d0ba61a08f3a85b3485c8d942d3a496284215bc41f25510a660ae92d301ca06ba149c15d089d0a3e59b8b2f168a09ec07c851484f7183441d407780ee278a126c42b12d906ae4ef89eb211a2792079c155258d02ee05d81c512e502ee4a081bb125902160dd8940809f249c4904005800a021402780f301763a0c0d540bb800a021407988b100c202ec92f8bc9112215441b883028177001404280f3009e0b7c05d40f3800a021402780f3048a06aa079c005010a013c07981ab9796270c37a8891056e0c1a0a7c765090903ce079851f076903ce0028247009e1a0c079808500c222449e7814f0e6215740d586fb0c9a1b3c9ad821a8357076c34183990de20b4c66281ab254a4cba0a7c89b009d03ce042800505be053c002808505d20bb416f81db009e0934125824311224f3c3d4871b0b4616c4340867f0dea134454b91f7051e03cc380876d165d0936042800505da0ba40ed804f049a097c33b872915461c42126c00503b6013c341818f91224f3c1cc414f848a2f2a042c477029e0214002818f24ca498c35186a715c6224418280cd256e0a4c46893cc831f11dc0a78085000a013c126829908ea1cc41da8ae311220c140c788ff1e3e0b4a0c7c04f049a1cc41248245043a016c9a9861f0d1a1a9413d82830dee159c25284c10936063c33386b310ee1fa416c81e7093d0a660428299009d0b76321853483e33f5419e414f800a076c04283b503e20b041ce805b279e) (ReplayFast.packedGroup 6 0xb5c48c8311100e20243ee8871019524666cf8da519ae00246c840cb8196000402990531a111e6e448916315c51b5e10e804f0e4a4cbc22782f3049211dc4488f7724363baa15cc79b0572320a09ac617003e0ae43cd813489bf005400b86170306066c1e281ad02410ae69c286fa8507060c5d080150c52157430c90b7050623f406784df01622ac41f293488507157409282832352141a141c183216e005448c855d024a1bdc5c780d72316013c1418409107a2242141c55d1386256429689670dad052e15c814a804f0a0c01348638506218a4f5c2831c590ade14182b693730a0c4dc4237850608da44ac28311290b7614182dc8c9b0a0c3264087810e052a2e0c2830b811b5e14186d68f370a0c3cd49e5a71a052a1fbc3f70295278e942814a93af467c0a5449b8936052a4ead26f02950bf617e814a8c470a0c31149cb8506481a4e4c28325391c7638e814a938f0a0c52c49c58506384a4e1d1bf02952706141937c937f0a0c79749bb850629e24d7c283207109e6141827893530a0c98b48ab9156052a3bcc2830ef1267e141905e93370a0c84b48ff850623fa4cbc28327b1262e1418f2c93074c8c0a54979a282052a467c283119d25d69c3814a92e70a0c8c6496f945a052a135c26b02951be637c814a92db4d140a5496785064c9a4b0d2570295257e6fb814a92bb0a0c90b495b850647aa4acc28321b52556141918e8fb30a0c3ec450d85061432444c8890295254e141902692a30a0c7e842b38566052a0f4c1e90295252e141906885630ac40a542ad855a052a137c26f029509b6136814a84eb09d40a541ed850607b20f9c28303e51bc6378814a8def1bdc0a546fb85061bea13fc28304fd0afe15f814a83d707ac0a546f58dea052a15ac2b502951026141840884e309c40a542b98772046c12782b88dff005444045e58a721bfc2cb85e491370b2c91647939136388471883391c4510561f68414804f1e4c013430583020c1200bc0171395153600b854c8357005c0d540e1802e0382382c0170e0924e600b91dc8a3b005c28e4447802e111a14cc017053112a600b84a88993005c26442fd802e0bf23e3c0170f8d02f600b80bc89f7005c27d410d802e043204dc017013524c600b9154914f005c453471d802e1c72072c01701c924ae00b90f69253005c8ca4927802e46821ccc0170731115e00b84569157005c455491f802e471248dc017218d246600b93fa922f005c86a4915802e4902244c017091105ce00b8172877f005c1df4913802e32fa35ec0170d79244600b9202921b005c976490b802e471a484c0172631241e00b930289c3005c2704901802e4b9a47ec01725d123de00b8a848323005c0c848f1802e41da069c01701a5135600b84d491d3005c88548e7802e40ca440c0171101233600b8cc48cbf005c63842a9802e4062148c0171fed09f600b865e8053005c0144239919a457414882a8846f0664993827c846b08d4473823704723292473d0991cad0b7616e85e291b72c0c5854397872e0eb457841538e360d2419f812b27360d2419f8fcd02561c6c46d8017002a054c01486550c9e191c2d780230caa191c47386fa8047005c30c802291cf09c415a48db802e005438d8349067e04ac0a98029051a09c472e814a8b57005c2d785ab00be06448098028885310a45658a3091af4a244fc46c5843a1b12460c8c1138229b2462c8c5185d23560878bda91a71d3c63648cb91922f4c6148343181923264648bcf17c1232619a834f1831231e6178be7066a307a462cbe7069e313a45fce73069e3eea084c34f1f6235dc6688fbb1e3a19d40518108913f0a245d648579bb6215c44f489d809e0e8a431c61d0ba6194c1a8834f1f9a218c44e48bb917233cc680833919e922e645c8d45068634aa45cc335069e34da45bcbe705362eea451d0830c3a0cd419b886690af0d441a28856913f0a24328489d9f9a0cb46ee8de100260d3c97f8dc49137226c77483351db5226e1a783431da122560a5840923252236045937f0e52097a442cbb105362f32433cdc510c70a2467048518546346241fc83f190d1f8e3f188511e4a0d147b948518fc60d4419b8f44907f20fc19c8d7105123c5a41fcd3305123b62409c5a9154d1fde70583371e8d1f8e7048de9067237c23cec5e90bee066a396ce3d1ce20ce472646599a5a34f419a8cf88ca741cc841464d8c9a425a325c2a31a09118688f8d20880f3bac7ba82971a8d0f1600b8ba110a24ba217dc2b90295005647d88671196221400a88f1080e052c3ce865d0cb2194c32581c311ae509c17d88e8802b1e743f18885078a10243fb879d1026235c00a8133027e2434230890710c624048d6883e88c307740ec86f70571005644284090fee1e7432e81d9002a192c0ef888d121a072c45e872d235a241c230890111e6218c23d834506b238ea446c617177922163fb81d903be4784642486783921e7241fc1cb117920ee0aa83909027070c3ce47f982a204fc45c917926bd1fde3ce87b312311f8e0e488ca83b71d940ed81df089205741c8479d809e244a295c8671bd6374a07fc01704360064030809a81b31d7407f40c5802e07748a74027a3d61072012c0051efd007e203814a802f03143ce88fd279e24543f1801f002e14aa00fc1cb117d005e0628017004e009400f80d9023a)) (q (ReplayFast.packedGroup 6 0x13c0499253027e059c0b684bd0e9e104446580bf1122234461287690d36086205bc03f016e05ac94a41f7809e07dc0b5824905e6046419e41f7843a005412c913b017a0b4c2288e630cb2042c5ed8ee11c4e0cd476940bd919a02f43d1400d83ee082c1cf8303006a083c00682b105d21fb482784731c0a380c237810b046646aa239c3411daa028c29342e987fa23e4174895e83ef0acc105839f05820ac467d8e291b9e028c739846f0a4e042c0fb439f84160acc1cf8e73041e003437a820b056211cc3a7820f0de2007c986839f032a065c0068b130096082c027813f0e62310c957854088e71c5c3a79129027e4d7423b83bd0b2a34fc77186d71ed10e7e107800d009e0e7c398400d8de2082c1598723001a39cc22085cd043a4e7a006c8270e461bd4105804f001a44a43d1889108e5003639186f104160ac400685cd1ad23c347dc86d782162f6a2e6c723002a013c2e684a91121173602780be812f11049cf400d843a1c8c378820b05620054118822f001a49cc04b84410e9e3dac2d9c13f0785025e01f82a5012e22040688120841f0acc105820f009e22448cc454182420cf2107c2b304161bc416082b1002a1e4438b8c6d115615042d985cd0dae0874430820f0775173667d8e291cda39bc05185cc8daf02242dacd67068634ba044c03502160c44405903b1f9623e404445b38f261cb445c8595014600d408588730621165611782331ecd150638b8015009e12a434f919922ae0eeca1180be8a7f14fc51789b5039215022c2c9ff084e29ba2a0c04f149914fe027842713b206f45a6453d9e06161478945398eca0e42295c01f0a5d0a3e2958e47051e3d2a297c2d308a214467d28e6706863cd21e8c3d11cca0d1471c43d186b20d0479942a79bce37341a18dfc826308fc67341019f4a399c1ac8dfe8097012c1598015009e1bd408087291262007c95c933f0652422442391af02ae0a9c48780e90ace45e4027813107720f42098c3bd04b1040637a804b04160054498801f03064ae4570933f2112427c02788911ad23eec085932c811319cc7d9404b820203a406e86d10566005428886f10dea24c40258089003e18a495c83bd08ee30b4297408981ba038c00a815125722204098817702ea02242e5404b81d2037436880e30c5200542ce85a5257a4ae429783bd02e222042e885d702621d5402585ca8a5f1c4c208930d154d144600a804f0dea24c44484101a17e44141de81b308960acc027810102b722442084101a69e060c0d9844b009e066c44888e3215e0ac485f9105200a06cc22586f1261a056c2da85b30b4a082c00a804f0e9e11dc3f5810d002e3dac6d3809f1fe2040439287290ace0bcc26886d70431126673984739c0a0d0479e43d1912238da147c3591bd9022604483ba8417013c105828f0dee2dd2198c5cb01350a3e14781cb04160a3c21385330dee1442105c28f084e0cc41058533002a0f4423985430932400c8918fed01ce17b430081c912424cec0cd449988e614dc2a18331132911ce19884f3009e14e45c083d1051e109c027904314990f4614784270662082c29982b1009e11cc24c85410a7228dc5ac801f0a5e03a458a83d116ca0bd4882844513b60d9c57b449986620a3c027899d08e7109c2a185370a7e261449b80e9220a0724492428f8662013c1478473251a150c2ca4473851e013c10583310de214cc220847312f614e459e904313d228aa239c54312fd0a3e02783310dee2cd44bb828f0a7a2ccc82181c114490cc62398427066214cc02789f088e70cc40278b4c8883005402787310d7a22443c284728663110429f85370a662b84027871909324bf419881bd235a274a24cca270932288a38ccae1084e0724090812501b628d404689ac888314cc57086f7088228940e489ab235a048451980db0a7628fa220c6f7084e2ce2209c8cd0881082e38c86f70416104c41285371681209659c84138a66109c20985370a7a14464c78ae11485104e5b684270a66150c4ca8ae11489082e00f87170dee013c391820b13e62e02105c533009e25b41058b7716322cd45708413131a14449f0810f104927ce02785330a722d34027842709e627c65708a4c9387013c4fe842714d5251e092894692db013c5208427166924ee49d8999145207045a146338c6622724acce1d1b860d1470849198fd6086a475d38116691f7676e83431e391b8602787dd06861b8471547dd9dae1b863b689b28dab462c4b646b584060bca285c0150ae617e42fe80b111021ad44518a9916260bea279c04f1339139e1b882f289cb1d3c44e8f7889bf04fc5de44d9a11e1a0437d44278386109a259d1292705109e237804f037e267408e8b8a880f3b3c70f83431d310f1600a82b10daa22aa17ec4390a150b5e26c84f30dc212ca086c1430ada23f404d806302190ae63a292ef140905f60be89ba8297199c257865a826b34e467783451aed032e02784771122101a00bc015002e060c900861705062e848de8629034a066c1e285a50b6a05740d684df01962ac41ed8409002a005c30b818303360f140d68ba111fa06948de8283084e48042d285b502ba137c06580b10c522ac42b1826d05fa0ac408d879f054a240439540cb8ac6005447e809f0c2e03d42ff84e709ca04d415c811b054a087436b814b05f6487412988eb08ee) (ReplayFast.packedGroup 6 0x2c0af8919071700541b8839882bf002c04b838b02be0dc400f844e87171bc400f930c82bf0ac400580970206047c5898209002a057c7ea81b3154e0574055821b11fa193c3a5415f8562002c04b81030412043412486f711c6057c00f841a82bf35647cb8cb5009614bc33a802e823f18a431385f50bee49f41fd818b18750436589800b023e04343f58216823f168c2d68262821b1bd43a6805b00c2002c158804f0c9e1cec10a8371021a1c949978a831f8235bc78a807717b5043600582b11b2a11b44a34103802a1a7c455872904121bd437b86f10016043410e822f042a499410b831d08ae003c00c801b00ce057c08f813911c60e2c08183d112c50e2e00a939f077e0f0a09ccc6d116a1d0c545900508a604e41c5410d802a1a7c455857104121bc400582b30b9a04342088207049605e6131813982de0f0a086c6f10b9a1a7c39482090dee002c00a88e3012a092c3a7939f0786499410b8583090e04e400c83be812b168404a8f3c812f082437b86f100160ac415984150a6605e439180970b9a14f4471810d0b43166c19a8d3900963ce22cdcf650096351a086c8271626082437a8015009e44a43a785810b2a095409f83bd024a1c0c19e8aa702ba043405590048b2b1d3c2d982088a7b013c208840707d6104c0b58255059e296c52b81c9136d025e391853304121bc4159821d043e08bc04b8e910a16101a04bc21d012e1bb4a028ea4812f14cc04b450b8882013c44885e307760f0c066869d02de4a420bcc41504121bdc15981791d26343c1a183351d8a3a844718eb700960874a02888a82f3105410486f50dee0ac410f850b021e012c29e82c30622202c403903b20ba05e229eced7068614f2025c10f09da012c0f3450b8562348c161859a882b0ac420a85951a1e142c2cdc5291add105600582b1009e1ca439184151d0e3afc2cd8ec0882b1c8c39482090dee1bc415882b3043e17348cc8fb91e1a238c20a8fa70fce45a22cdc2c915c5165615885951d7a3a243928ec31d8e0b2429445958562087c28585290a5f3ed478a87250146042c90d8fc08a53002c293c04f15c5142e16182cf1e161c94788420f8956199c40b42098412083c853874e8413083c3a782b30016142c394804f11ba1ce437a9129265e224438982090ba21bdc00f861723f20ba434683b72125082600a804f07860ef419e909f1216096c2aa81870412046a285c01f00160acc027850b1122114c20d9372881f103c497450b841e1d3c37a9129003e1bdc0058015213e142c382859b26bd142e107874f213e061c300861700160054027833d024a0484485923d00ae1c54a0785290b423f8a280c04f0c4e224499944a98e4612a2107c015056610a437a86f1119a24ac10744e7889a0ecc1534429809e224414743d186020bfc4bf42a787a20a9a20dc45d0852106a25ec18b187d11ce92a8fca882f23b48d787c506590e7e1cf930487d7104c20b83431dba34e464c83eb1d31105e78e8d771d9e0fac66844139e920d0c7e4440f884e25221efd311113a072c996417982f2487a1e2cb9b078907c61b8837703e10f1660e839f97ca0d0c62643038316114c61f42f59736232a179c13d1102105c48d42f18e722372105c73f2649002e37b800a840f307c5f38343189d025619a8f6a81131404804404ba32e000a006c3df22c9002e00686f5002a002c386873d0e4a1c5c391820b05820acc02788911f6a39cc6b482330111002e005800d05620254025801f211102561b5836905e1012e00680950e7e1d0402582f30f46081a179c00d012a1cfc39e874100960acc02787ab1122040400f82d2840f0f5c22840958016003437a82b1002a22ac4768b7d078a081c1dd400b801a1bd483c800b001a1bd4378820b05620acc00a804f0086224471b88c501a204ac01f872524e600a400f93250e8215c48448aa701560bd41bd82f28087005404a400b801a0c64378820b0566010c394800b016e03442e6823b046239320bdc7a31121034645f8f6a816f1bd483c4043801a1bd437880150086025638b88cd0826455c04a87a280870acc12f804f11222dbc0258584801b1bd437882b3009e003439280b700862a6438982191121010e0bd8043001a1ca415980d1077a05ee02180b7001a012c159911d003e457c997817b051e0ba40aa874f0efe4d7a174c2d326e905ee00680b7008644748af932f0549010e00680b705660ba4389817b051e1c9415892730606010c8fc874e8607046404581f7077505ee39286f50de2012c1588015009e0cf400f811902f607dc1dc42e9816e003439286f50de2005415288cd041d0a96027889084330054466840e841f457c3d141f789ce0bd20bdc11905ea0bcc35a80bd08a1059e01f9295054903469b483c2816f003439487250dea1bc402582b10566005400f80b701a2097c12d8203017a0ef4070c04f027e1d3c448852e81a30acc158804b0de21bd4006801f016e005406880e10a7e04fc09b813d0eae013c3a78633112243242c240e1a2ae0eea068c0b70e52005402780d1067a04fc09b813d209a05ec8c491b102ce159c1cc80e119e1034600a804f0ac6046c9d380d1110214fa0b3c04f0e9e056a05bc1950e521c9400a927303ee02dc0b385630aaa0464152920505ea0bcc285816d110202c42f9912f2189059e05b803f0e52))) (q (q (ReplayFast.packedGroup 6 0xf437a86f70562048c29481d11c1e1b8416782cd1c6238bc0bd8d7e83a3189c0cb81950d560f0c12d8b91009e26cc3b682c305920b1c70e8e1b1afa05ee89492ae8247387c6818e330d2a0b0c085812303f9043602785390219047e15980e5012e00f437a800b002a013c0ae8373003e0e64086c41b1122399a072c0970d5600f4159804f0ed2096405f8e5701c2055446040e1841200541c687670ec222aa04bc6ab007a0824159804f009602f412c80bf012e1d3c72b813f2211025e02782b304121aac02580bd04b2025a05ec3bb077a05ac12d404b843a1da41e0888a807b0acc02586ab023e0434070825b07760acc02586ab021a038412d811f07860d7c07082b300961aac086825b111602f401e86690412013c05f840725aa04fc34a884902164cb466840e1817a047c01e804b0412002c158804f02f605a40b780e101ca084c923821706f20dc43538a8b0a3222443ee841304660b244fa40e581c2047c104817b02de05a401e801500ce0eec1bc821115161d0c45540e1823e08240bd8169021a02f401e800b0566005402783b701c2003c030820d08da22ac1da8c6d21a6135429540e1823e08240bd83b70016086c352816f0d4e1a8c08680bd00961aac37b82b3002a007c09f888123124efc09e813702d205bc54583b7002a013c39887a30ace03840728fe882f702f408f804f03e20ef2086c0bd023e082401f816b0ad2047c104816b007e02f402582b1046604341a181d102f61a540f38d351a321b2c1558833094a43a466a41e78d2a08cc33488f9098a1f9c3f783ed10be0ef4359835f094a20ac8748d9882f73a54740817b1a0d074601e86f5002a013c49581d111223a620e8c6f5007a005449582b103ce346410a92d4821b012c08f820902d602f401e86f50dee0ac400a810d125607440f38d271aee0856161852883cf012c34a8233023e00f4158804f11f21f9c1f683bd11220d7c3ee82c303f9074601e82b3009e2244203410d821a3a3468a8ecd02f7028c0e888f8821b08cc0b5803f0cd204340f3921f1ac6349c82b84a50555043634a87e70fde0fb442f854b0d6612941de90e906be20ac6df40bd82f6012c119811f007a1aac10486f50de20ac41598015009e007c08681250e4a15542b18215061a4b544488399017a112447483bc861b013c05f83c307762eec1e2816f2271085602783eb04b602fa086c215041205ec0258233023e00f435586f50dee0ac400a804f02d604641e187310b6a4704124892b20ae04344488d171aca12ac2a34215841205ec025823301ea047c01e82b1023604840b587250786092418685290622345c3ee841908250756124826282f7012c11980f5007a19a41588035243e07bc3f6904f016a028c23787dc823f00f4025866905620acc45c8793046600d490f80a30fda413c81682b3007a22e4027841102160ed204bc0bf08210256313874f0b021fac589838b077a086c0b48320807b1fac00a88ab0e7600f408f809705e2082437b88e31626012c33486ab0dea1bc400582b10566013c3a78581042a07540e9817b0e4a02544488531099e023c0488a87049243b419e4095812a3c246b28fa70492028c08786af197905ee0bd8fae842b1bf43d188911e123594051921f03a341142b7403d823e025c178804b0cd2074437a800b0562013c23881e70fde217c01e86fd0d1e48e425787eb11ba44a439a87a30f7e22443658c951dba499419a82491dd500f604b81e70fda20d408f82f104121bdc4718b1300961aac37a86f100160acc00a804f0fd644a43a781d50aea16040e9803d022a085425284ab0e4a14c444880950492331a10ac04f0f4622447a48ccf066a09247bb41d58c4e189444887211895074e10b8215077e07540af411f91ba1cd4159804b0d56105412c804f012e02fc3a786f522520bc410486f711c619a415880950e4a4cbc09f811f22123a947b28eeb1eee11c40f386cb03a5047e005838d070e057408f441585e20824159804b0d56165412d816b0dea44a420a874f0fd60efc04b8b1302d60ef47eb86ab0dea0054027801f154e23f405584e3090e249c9978540890f0ef4378800b0562013c44887210e622b6c2db815d06e6106c19e8fa31e02357c07a8bda882b0ef400586290b5e189c1c8811f803e114a086c66910ea21dc1f687e903ce487c7e58d0d1a42000434a87bc82073ad43188d5e812f08cc025c20900160ac415980970206012c10e810d1626047c1e88ce7045e32821e8c7eb24c9047e08f83bf04c5043610e810d07a20d0c7918c15182605e21e8c21d188a1664623823104c633240b683c28097025c081800b0562012c08683d106863c4c6b68f6f082a3ecc3928fbf17b60b240838a5d0492332220ac0970206012c1e883431ada0ac478986f5002a013c0878bdb1f7e24ac4488fc287a3012c04b81030dea0ac400a804f1e8234c476b8673006a028c7e587e720ba15bc79f892b11223d0a086c335069e3d02025c0970206082437b82b111c6043402583351a623cdc76b83d10146079c39287e70d263cfa025cf611a823b940f380a300961f9c7b3905d0e4a15bc7b643d19e7634c40258f3682bf0054032805b04be0efc31e881f0e7222aa086cb13012e040c104800b05620054086811f02be019c032820d11561ce42db83bf8b021d3a0afc0970dea) (ReplayFast.packedGroup 6 0x3602070c8d910be203c234823d24b5034602380d11c8a38fc3b88393082211ac5a840d187262aac023803d1c823914208846b0ede1c9c39684ef0dd2220c43787b4808f0e4c0478aab008e00f463a810b0cde08bc01a846903dd011e1c98046816f02dc1a78335183502de5f1833917a1023e45c810e80cf30ac1a18bd4808f0a6c45c400d9e6a37fc19b8f5e801700f48e7800d007a1bd400582b3002a023c05b801f008e4bbc0709089076e22341cc804f083622443198fa4808f007c05b808f001a011c01e86f50dee002c15882b3002a034410e804f04164c943a0806701ca1c94997841b11223c047d186d71abd019e99287412112065c1058b9b043a013c12c825f070200fc23e80670efa161c87f859f01ea0744392932f083622447808fa317b6357a072d3250e8242241058b9b009e0db41b5825b08fa03948eb806780ce415a072c04f0b3e079a070c01501a30e64027841b1122040205bc00d007a007c05b408f803e023a05bcfd5012f0574423408f801a00f437a800b05620acc00a8399011e025a04ace6702063e72047c04f1122025408f836b0786038404792ef15023e946a18ab2812f013c8448891077638da006c03d012e0da400683ba80cb3a341678f1a801b002c01e83d700ca005437a86f1119a025c4768741265e0da42268847001a193c4d38913035e4ef49bf83bc812f002c01e83d70156011c1598259012d02ae1bd8df2812f00f403291cf002a1bd437888cd0c4e0f5c5cd80470dee002c159804f012e1da405f8e370256065c0ca90891fce43ec997935b01a24abc08b8121081d025e1bd86ce80cb011c159803d00160f5c227836906f6096402787691506114c0c1862906fa2e6c37b80b7012a38dc3a08197154e06bc05592af0da240543984047807a002c0328047012e0f5c34c4097808e005404b88ab00ca1c8c394803d00160ac415280e5024604241de82b10e46002c01e8065002a025c4558047054a1ca40728123003e023a084c36d064a0422091cf9b1f46357c46a8f0081cb087407283b906da0dac1928abb02133f5420d40e5843a0eec070c36b064a023c55d4047807a005404b88ab0e821cf439f857100ca1c8c39483190dee002c15882b3009e0ff44488e3701a22314099812b003e06540cb8aa72112045c070845306fa0dec0d780e501561b442918299237a0dfc01f8143008e26642dc810909ca1824996835a81c300f41598015012e22ac39e8e370016007c844806501c2047e265841b1cce3d7c1a78fa481c30acc01e8015012e22ac39e8e370562002c37b87290e46034437a86f1009e0874360812320ae166c1a7846906ca228204bc065007a1bd400582b30c9e1aec3a6801f012b013c4489325065638dc1e183690202023e852841a80cb1c8c01e86f50de20054466810d0f4617bc3a09342807b1bd43788015012e0194466803d0e461a7c32f87a2807b019415982b1001600f404a86f50de2023c070410f99e60ce468040e1809e08643c9841115c60b247218e53067239ea047c065009e0acc158800b007a025c04a80e104121bd400a86a312560e64589815f03a6216c3a7825f124e1604298813f00cf023c19e4065812e019408f86a30e46013c159803d0e4a002c37887210a1e082437b809500ce238c4488e751a0639cc735810f095600dc333817a80cf013c0ad4065809e0acc005803d012e025410486f50de20874032813100ce0f440ad406798fe08f463c4065843a005434f8beb24be49e418e857100ce019422b8139077e2e7208fc2b30562047c01e804f112238ca08fc03d0566013c08f88911cf9047e01e800b0566013c16485590dae340a070c6270c4a2f348078bdf059215645f34095812e00f400582b10566038404a86290c4e17d42fb927d07f6062c5eb40e1812e00f410482b1056600542b8814917222e545d588ab020e1a8c34f8bdd14e62f6a04ac097001608240bc8249043a0acc37886f70dea00f404a81d505620054027811f11220e646368371115603841de41d5802a013c39187250d4624ac44887211a06466473f8e75021e19940ea824924c907562878e75190200b4258817b1cd646248e9905682f713b41f94095812e00f410486f700160acc02788e3077e0754131824b02f61c9404a84cf1122340c73a8c811cd639cc25884ed16ad05ee10e86f522520bc401e82b10566013c3d18891023f38cc6818c811cfa028c083921a81c305a40b7863c812b025c10486f50de2002c00a88cd012a24aa04bc00b012e1c8c15982b1007a08243788123023e039429387290882508c10e801f009e0bfc180862d12f62c3c09293b3240a038457741238e4617346818e330dae39f208fc21d012e1c8c104803d0dee1bc415882b30246047c68141238e461ca4285411f9c6639f4376810b014615bc8fe88031cd6413c01b80b4812f00f404b82b31c320ac471582c30a5239d2086c8cd2741039672b8e1f1a0638cc73e810b044a2f6a04bc09706be1aac01e820905620acc02780e5021a05ac1db888b017e048a086c01f01ca0f0c10e809706be00f415882b3009e043485688910245043608f82b3012e00f4005810d02f6114a0f3c33d03a32a9c0cb8195002a013c047807b024202ac47e923d0bb2148c2db417b8c4e08240cb819501ca0acc35583c304b62e4410e809706be)) (q (ReplayFast.packedGroup 6 0x4e7409a405b94a21ecc526401d801e007400d875700b603549268ba1197203d41e1810307f622447528da707f2484c2e443fb8c2e25842b6800f003a006c3ab805b01aa2e3c9268cb90c4e1c5c8ab9273065209bc1fd80590f46180c8af819f0afe160400582ad11763a44208846f017e2ce410f8e5109e2392a1fdc5a317e223321fcc9b3023a27f44d2847487e7185c46143ef802a0f6487283990b460d6c3a7403d869e0ce401e43eb990e20fc1458fcf10a10a161428d37066e3512142c351068a34aa116c251133d07b61b5824303d900e614482a3007102ce14d828506b2338a01ccf170072377c3ec864708723c14338804f0ef2270478780b3190e4b7c19c8ed9264a3f341eb8efd1052116c4d99081262102ce21c8f0501c202cc648403988723c143388351068a3b9c76c80e1192202cc4cf81ed1e1e0d7c1b580391d1620bc34a822d07da490a059c21d04a2090c7878e8b095e1a5405986b287d313e43d140e5909603944ae80890e610d9608d846d01bb0374213836487bf090c25342f7874a0ef402792b905ee0cf21e9c8f707210bde3a7813b02860e941e183bd0dc6013c00a924d0eae10bc47e824f171e0bdc10c8891044a1ff4136414982920a141448baa851b23ac512417d87b20f741f1817c83bb07640ee828c87a304440a541a7834e18121e0c24524d50ee6922872a87630f641cc4309a7620c22094c3b1025232ca1d8c789088632cc2d581b284ff191413f43a5827e1d3a018caaf19a23ec40188fc286430c8428d43a38bda17bc3ff838a872f17fc867865e8717197c36f88cd0f450dfe2018400837f06fc0e589fc86f30de41d283a9072a298a1bcc39714da0e6c52f4305950629b453889f9060a299a1b9cf47068a382a1b6cedd1bc60d1478e40dd81ba26021b3c3bb10760f0a1b2c0dd128506de4cb87a6810b06dc0428096816712bc43b887b10621f349cb80b300e10d6e3238cc2865f0ffc4e7419d8bfa060602c829081bb25fc27981a101ba007c0b9897f1282054495e90f882e7109c4bf40dd87fa05cc0ce897101ba06041e9896881bb06744b4894102e625c41b3892d12e205cc85088ad10d20ff41e985df084a067427980150f2205448529105089e0b0407480e301ba22048bc832f132616444c3432f818213cc26d85db131106764b8897f09e606744cc85bb04bf2684965825e833b06749e1897f049b13cc0d0c1c912590676126894109e605cc213897d0b8a421c0de88a9124621f49778697210105ce3c8848e823f1b64395409f813e15b488384390bf217ac4f2409f813e05cc020819d12e610cc070811f06da0a8c5d483511771067604f84a50ae215cc2f5819d0ea2002c156814912de0cbc0d0836506b619b427886b6833b027c0ce41738b3a169c26881730d82267a1b6c11f178a0d44624436597522ee41a28bb286b72f146248345182d06866208bc3068a30420b9c1d90b3a169c26884cd0cfa17ac2fe809f0342002c15687270d724a0a04fc1d90bf617e42b685730b4e17ac2ce8045028a027c268869102e5027e2b9856d008a051425281d9012205ac04687790f2e1eec35080730cc2027c1ad8c411772117c624435b8ada0f7a1a4c10502950cb66ed828910ae0cb46a2433b910a0a1444f432d90ae194419b8d36864f2f945f3860486430d24095833e807b38d45e8803c8633466c6bb42fd800a3e5203fca05113a06f48b0407380fe2202018c4af272e00c403942bf919e0afc17e430d9fb6195c48b43098c32084217fc683008a07ca16cc2d91ada35043b78d6e85b30b643b688de85f31b4c34186fa85e326e419641ed881a07b40099000857f0be44e342b58e520752159cb9b0b6d0ac6386872a85571ec428942998152271a13bc7ad0855098e2ba83a284bf1ebc1f44249a77208520a5c031029508ce326800a83b7076c49341a78e82069a117c9eb0559089664182fa8433266c0054215a3260ad2109c36f22dd020e041807904230a440cf420d802a22ba104c28b0675073e11481ce83e31d7c436402f846200ba0f3c3950b2503de42984b510a62104427884308f6183427a80f70761075672e82be813700540c193e92316026a0e9c41d12ce464a0e8c6f70a0d069e1f7878e822f042c08b8d668317015c062417b97f61c6c193833e82f306441fc415f9bc60cdc76e415b92aa1d3c2048189213d04e669c833719dd00ee25786670d2a00ea098cd29051635ca091c5a315cd047e5da82a3184d044e949874e821f48043a741098516192c2308d1f1a46226c62a40e1849e2712047c19502ba4ae40d7931b15d22a9a01ec08f020611dc01e804715560e4c54c88c90ca642ac369840907b20f9480d81971375023e1c9804701c22a64234803d11922aac00a8409011e194c0cb813702160f643f090a504ee239c440893500ae069a081c3ab1181038607081250726011c070872d18ee013c0898e4681c3011c63b803d072603846c0808f01ee046c63b8393215608ec394825f23e2253a072c3e5131503861c9803d01a202a454c88c915563cac42589a907ca02241848aa681a30e4c329403d8726023c555803d05f6011c555803d1c8239141c980d11c86038471f846902061284407810b01c9040e3638e450cd62a6437384fd09d213bc71d906f0e59039618b8313043a089416a8e1127ae) (ReplayFast.packedGroup 6 0x3fec1f28b1310961b4c10c87c31cd6022487080e51cea03f46c341b78062056c15287fc81c300c40ad8067054a0d02033c3dd081100c620483d9002a013c03382ad0872038427481b713821de45fe8045061a186415f912b05820a7c0b086ad081a2204026807d040a1e6c018429f80ce06dc00a83d9008a0c3429f41b781c20f8c85b40e180ce0ab417c80e10076065c03382ad13820be41f283d9009e06da070c067055a0be41f283d9009e08b40708197036f04c4448862721ca458c1fd40e180ce0ab407082f907ba0f6402781b7112204d403382ad01c20f640db82a5053d06de261856b21c9019e0db806709860a920dbc2a707ba20a40db82a7105214fa153c3d907ba10441de9091036f05d41ce8e7e80cf06dc00f804f1122451c033418f802a013c0c741b7803e0c641ee83d9009e22440db91470c462b8c05e82a68633110400f83e507ba0e7c14782070632233c5534319803e0ef4a1392ef081a0c62220c3d9002a013c1dd88910d7e0e62153c2a7059610121e7c3cf12fd0d0669c8d03068233ba1adc01f0c2e11041de813f0ba2108c97786a906b612ca1dcc0150771110600f8015054a0ef409f85d10846122416984510e020372181c629060510d602286908857100c5a3411f823e1072209c453070e056639e8159267d0eae02783ab1505103e00582f713aa0bec39591630baa4414174440592b210141ac83411d2d10166eb83431ba90e7600f829b25a90cc622683b30a2102de0858cda80e70c344e4403b82b602dc039815b190e00ec67542f38a2a2932164c12f203d069e005915f25b20fe4140412f825e427a03fcb9b034d011e005804f067a03d41e1810300fe011a157c84d063a046a10bd00b25e6003c3278216808f011c7b9406787ba019c15742b385660e42157c3e507ba233c54c88cb154d0a8e6bc8d81068a3612145c2af1669095e3e184d8845f2e3c8898615154a48f20f7c409001507b630c90b70c02062495941e5a5360e220bac74525de10320a0c1550ada04fc30b91f921021744488929102820edc0ba805d0975075e0c187f9156104260f2828081f3104c37440479a8a3ba40238f6280770d441644039887203841b481ed00720a8c0844039887200e462984051a4a35ac6b08c611a220b1401d40af99d602bc01c8fa0815f33ac1458f57068a2142039c3dd045d01961ce8427140227da023c6c9083100f6032800b009e007c0ca80af1122189c17d803d0cf23fe489483e92636140a01ec04f015e01cc0328197032a007c0058015119622ec085846f076a075c023803d1cee03e4212849b235a123459c84f11cd103e60278891002a040c23b890101f1075e02780af00e622ec08583b508de075c72a931125de005c94541d7809e02bc03988bb02160ed4237800b05f622446fc80350cde07bc10e821f1d221a7c9eb840f171e19ec59c84f103ad02be03980650016231c2088679086e1e54894874f23f22a9c17d813b0286007c00a931b015e0cc429f407380ca065c0ca801f0016005402790890f6e082c9928b9b0e8203e4462807325de0bec1fc808f11fa242419e9315215103e6005804f1122189c96c860526360bea039c01f00ca4c943a086471736082c09587b72112065c0ca8015009e0ff44628605075a098498d808f015e03e41798b6f04ae270c85483050392147403989b085e7005423e816d05e50eb600582fa871f04ac1eb92bb0f4904b65c48b4280cb0eb42158e370882189c54c800b003e010c17a915700ca04b49ad82fb07e62e2444e412d888210ac54c804322ae007c005878708be3f9a032c42b1c6e013c2208a990086455c5718765003e0054230878712023f9c00d8021025a497c140838f0f3e01921d6c42b1c6e013c2208a99002a10d43a4804322ae11844808fe7017e006c1d6925f0ef511860279157003e002c9ad87270e120bec9dd812108b7045c1da4043803e002c19583290c8e1954010804308b510d65a8801f085638dc02784411532109c02d8435002a1e144808fe70656006c8ab8efb248e259221ac42b1c6e013c213805b003e110454c800b19da10d419583290caa117e010845b85020bea220c42b054a38da215d02b0e2619e4005804f003e1e54894874f104e140444886170f461c5c46182fa881f31b40338a99002a197c207827c884b185c24485d11fba440a20cc66d09e210563738413a0a2000a207c00b11960bec36e8aa685933d5c01c8f3080cb019416482c31d99103615c84272621101e148819a880b47d46ad828b1a3d1006109911c87f716a40be43f9a02e0bea1bec45308362f5c611834f18790d261be884680df00b403742a1806e19b42024285805a4f2205bc7e305460a143284067816e019c60741d79ec60d0c79041318ffa0a7c0988d7303ae0a846ba8d5712ba26f40ad8cdf1abe10e46bb83fb07f20b446b2894b0c8e19f496e8d6f1a720ce46a380e10486318c9168d16853f0a8c14f82891f1e3c640ad8fc7069201149ce837286930a8c14f8f8f08723eb40ad8fc705123c644a5840d0c8e19f496e8fbd1e8e0ce47ba80e1048633341a48eca83af1ff40988d730d8e0a846ab815b087235dc6b2866b08e20fec10e83f91296191c33e92dd1ade34e434781d706721cdc6a3885d0c82093c3a4882f022a318a1fcc04507f10fee206877907f3)))) (q (q (q (ReplayFast.packedGroup 6 0xa2400582fb1eea01045468f71011e1a8437586431eca002416182c124ca3a92047cf750cc61b2410e82451d4a1a540e78209094a13a4832918680ff33bc1a88d4680e7042c6a3811118c6016612788368097002c00e8fc71e3a35dc0188fb0807b002c00e8e0b19de38046f180318d92042c20c402f86da0a2409a40238baa06d41728896803b008c00f8023055a002c00a801d005e15b430b8031007a189c03983f900961e7c39589010786019c977404b806200bc00e803d00e602b430b819b027e00f4018801d005e15b430b8627009614fa01ac03508e500f6018802f0c2e15b400e804f11220c0c01e804b00fe06140ca805880ff008c156803d009e224400e802f0ada185c01883030096106c733931b156201fc9858f3506863e92025c183214a1c7c1de8019002200840ae8446807b008c00e804f11220c0c018802f0ada4c6c156844f08a60da40c1808f15624c2c2144031805e15b400e8023055a002c01e872b00620fcc31486270b5a0df4025923108261152018c01d0046002c156803d0e56325c056802f0c2e15b402785f500fe00c4448930b082100c6011800b055a00f439585d5005e185c00e931b0ada09cc0d981f1077200c43428043a3f214fa018c02300160ab401e872b0baa00bc97781b30a7d00be00e931b00460ab4005804f0e9e00c44488ae30c4e010c636802f15320bd401e8195032e2a9c39583b90e3e2ba43cf870f0daa11bc00c87f504364c44050402f8062010c027802311221d3c00e82ad001600540398019015200bc05d83bb077a2404882872b09ce427405e40bb805e17ec2f7801d009e008c018889100e602a413a80190e9e189c57182ad0eca371c07180a106e21ea492383b72316069a050c0a11b1a0b3c1658dbf0f3e36da050c2d505a20b34759879f1d9900be00e804f0062224403980a900862b8c3a7931b0142371c0a780e3005e2efc1668bec805f1d3c00a804f004622449ad892b0cc202a46e380e30c4e0ab40058aa707f2118420286190e661a2c1668a9f017600bc15140a180e602a4313931b00460ab41de91052706204c27340738c4e4c6c011800b192e0a043958193019a1b6c1dd83bd154e1e8c12a911c8087013c01188910c4e00741568b9b012a01fc2f780730142008464b81930085028695d89a70f4901ce011801d1736013c4488627012a01fc2f782ad001600f43958c9700420ca495d87a506f609642f340318e9e007401182ad014200c40cb80731c6d00c604a8023055a0f1401888c500fd0256056810880e717bc0cb80730caa1cfc14080210652269c3d28ba300b101ce01182ad065623b420b836f0f4a01ca018c023055a0f1498d809500fe17d4018407fa63601fc38f86050f0a222204ad089264a0da43a080948143008c156874f078a00741478411040e06540cb871f00220084054918b0136255c206833121920edc2c24095897a1812039c41b0201016601182ad08a6106c0808fef26e5014e06a8057158603aa00ec073012a4bbc02c82c100460ab4005804f07860ef410e820306be455c448805301420b942ea8dc925de0ef48ab83c304f6008c136801506ca007448588fd213d028610e872b04aa02846458ecb1c3e345c3248107063d028606e882b07da201c18880a11902041c68140a18ce6028206ecd75199e01440838898814308844158c630fe61fa490f40539f8e35dc73f8ecf00a61e642ea87e71f920fb4415409580e6016401182ad0016013c04a80e106be455c44883c501c63f1c73f866f0142175416f872b1f923b3c110821f19a209542c240a1804635dc1568e7f006a002c7e3866f189e455c6e0917d0142037405a87d52076487c10e90c9043e0f0c0b8808d1d9e15e489c40e3a622109c50240539b8245f476780531131038602c809500e6008c137800b002a0eec1de840d01c2458c48087170f461afc46640e1809e224422882d31f4902560c18095217a44141de40958c52008c137800b002a013c17185d501c60b7c07490a50e560f0c1de86bf0d821aec22b815d0bb2128c15940898e4e1502039c74f0046002c03991630e560b84172805905ee09b41568617054a02240978015024621ac39c836725320f4a044c023055a4cfc20783bc80e7016417b8023055a013c33c882722521d3c1f490791122140403983bd03ae0ba2039c02300b20bdc156867920f214040338255049644a441383e9076e01cc1c8815d0a7d01ce171844506c9019e3a7882707864e7c1dd91f902aa12e4812405980460ab401e805900460ab40058261009e0ff439591630baa0b843b48259150606cc03283051ebe0ea404a405980460ab400582e5007a1caa025c6250b5a189c01182ad0016013c448803d118a231c395849302b100c6627832706b22f1a011c409009600c4033815b002a013c1ec83e307ca065c07086d30cfe086458988910e9e1fac7fc88b7027e16040a1813b02fa0224011807300520164486833c81c306dc025c0670062056c00a804f01c21ff420483d9098643947f5850d0ec61d7c36c827d0cf2012c05e8259017d019e204803107de019a070c0150cfe0ec47fd40678062056c3ce806701c206dc369884b0cfe3fec10c8b1307b20f943e1861901121d340be864f0e720a943898499053603943a781130f7216242d285e317b20ef2072c03102b6) (ReplayFast.packedGroup 6 0x3c047ea80a080cb004c005802f000201946528c63199a0d441a7833901461b246398c811932344c10e810b08d2486416082c5058632dc0558c8a80df382c0398dd880cb004c032806e80e71b2401b9067241501be005807300fe028c0168105016a1f543e887c920ba02f4026c105005e2e6c0358351047605940378903009a01446c78bef1bb201140cb812b05524824053407f80e600bc6a3807f1a2e08ec844811108d20144161835f03f501ce0398d47067234e2039c00b014600b408280b50faa1f443e4905d00e602f675288211ee901ce082823b0672059474c805100dd01960058013005e01cc05e86c900ca351c03f846904760ce40cb8111245234e49a18cdf2112344c1058741121e080c3d293df0836357a05ec013005e3dd41a883391c163d1c844812b1a26082c1bd920904064f7c7cf80a18f4a106a039c0130e8a00bc6fa841121120dec9ef80dc80cb041c016806480ab42e401bc0a30509004e035801317fa04c40358013086a2ff4022801d006e1a24375821d048601546948d731ade345c364866b039e1a54252820909d2415a02ac10b043a000400e8055192a322c66682c3102a208202ac21d003a00b402a8f191f7a3b2c05180510d2a0b0c9b74055805a00740398f1500aa3b1a039c66b005a000400e80651d1e196c252849120ae01c61ad84e906be02f400140658cd6028c05a803d8fb612847f0403780d6004c21a8bfd000200f40328037197a3eac7d68105047e03ac5ed89ed04863ebc4588dba80cb004c0358bfd086a00f4017800118c635cc6b7823f022227b40388cdf048649641dd88b11abe4f7c9848064806f042c009806b17fa10d401e80a3006e02d43e8905d0faa1f248238671008a0004050856f199a3ef47e284af022a08fc03a857500e205840a2853f11de46ba01ec001003a3c6464a8d291e1213c408280f8802701ac1c9802f00020074074800b01ba060c853910f220e00f420b80970c8e3f540d78073134e0da492c801309ee1a4410e80711e3232546948f0901fb0c5478a407180160004075867100e2318c078cd17029635ba038c00b0002028c01b80b50faa1f240508ccd1f7a3b2c257807081d732f475d8d651f5a00b402ac821014615da01ec06b01d20374853910f220e1d1409a810b00160dcc3358745026a00741b6805509e200f41a28f3881d300bc20440dd82ea14fa017c01f00d600bc5fe8130805f00bc00f801d1ba2378a017c0dd0e9e00ba072c001194a0cdc64c40e19eca0cdc79c40cd9ee20cdc7a1402f819a0384099801f003a14b4017808f002606240cd88290c320bc2066c133019a14fa070c133019a14fc00f8133019a032e00e883d10520ef406540dd8c2e04cc3ef40cd803e062400e80cd0e9e15b430b91f909be272c2c5873b2666095c11c40cd803a03340ba8f1d003e0a246bb40cd803e18a4852843b07ae0f6c0eb874f005d02f69b682008173028c016857704d100be00e802e8063000400e8c95052e3332000c031000200746948d4701720104546808f1ade08f40058d730176345c122900b05b22a0205dc6630d9208f416186950ff6128437240b9800200c46a3801d1a060d3c1a683351aee33bc69c812b1fde473c11c801e806302ec00080b90062016441c86eb0c8e35dc09a83c302e2105c2c680e28063000405d8cef1a060d646bb80b9006101ae00e806a817705ac1e180b9803a093c035c52d075900c600a83c30e9e05c42b68cc30c2e3f7484f879d0e720602004c057141d001e00e82fa8003000400e83ad000200742964001803a0104546808f0016000435086eb0c861984003806b01ea02e4364841900aa3eac27581191b76484c0188ebb08d211741e0884d00123e6417581f6817303d40518fbd1f5a158401b8fb7016a04643e8904f1b7a41744069213058e15bc76583131f8a213422e82eb1f3d0286278805480d7001c051804100021a8433086eb2016023c0058a8d00d63ef47e38fad021600dc10780b51f6e1f543e890470142129423f85752659028697a829d1d9636f411480f080d7001c3648041011e000437586a10cc2028c321810b00aa13c47f0887f20ba099c41082c124ca3aea02ac6c9082900c605282c706c1001e020808f0016007478c8007021603e2000c041011e002c546806b003a08741278245001200c478a8c0518123c640008e8e800f0074020808f00163c6427484ef09e23c3490e8f088003198c34a810b08d20c5c405880910f2294c43886b10d660e6c3ba876b219600040038055092e02e442c84ef09e24672047c433026100c604782c30512002c051824f00120874546804f00623ef426286951b7a0334133856f0c763f1405d84e9014213ac08c85210ace1294359887510be0fb440780bc819b200482e8a53100e02f60fe8395061d02ee34a80bb061e10fc405839b10f208aa05dc3a9072a317411540a180162a34274921d0e6500c604782c30512093c0048245043a2a3401888211002201482e8a530942201c187839503fa18e40509074811f0a24005824f0012091410e8a8d1d8e3b2c33186c90062028437384a1101e023a050c6c9052e13a42779065243a12947da81cf1d81023e0858469062d00c65468297043a09140188fab1d76198c41082c31002417443c880704560ea41874031852e00c2004c01d1dd6)) (q (ReplayFast.packedGroup 6 0x974045807d20e2389414892870c3d00d6027810304ba2b6c26385b68067001c54687a326b6413412883ba80630004027842700b500be00e802d9d460b0c774402b8002013c096400d80560034065840880570074003815b01ba00aa006c00702b60074015800d01b900ae7ab82891e610036003800d045a1cac00a8183214a4fa48ed82ef005601143ec8951032e190c3908129081100ae003822d02b60074057803912a5003602780011122001c01d8997000e056c00e83eb000e0e3c4df40078006001c00684090312130c1de810f0812003426183bd003a00b4221802a805b003420484c3077a0074852802b82ea174a009cf6f04463a8a006c00d000f002c003400d803a22540068001009e224431384c3003a08944dc823310c500360068001003a0054027822511221bbc37989290e1e0432006c00d003a15c43c58189044a0cec3e186470002013c0c7889123f20f5c469400d803a089430e800d0026007430e82250002013c33f80d111220f841c74013803a08940a481890676065c847861d002600040278891002a130c8a384a909ba0432009c0010756130c884400d9146473c2e980b306a2219a001c2a50003003400080030222318a006c003001a004c6bb84371aca0e940008c6300d600ac6a3816508d22762015c013001a000c6bb800118c610d41ef80f0800701ac015802f001a004c000801d00063254668803101461b2421b82a11979000e08280e90006003400984a70dd6012a001c0e9001a004c015821d006610dc016801d006a01440398f0909e2119425780031e2a1f5421a87c9246e3baa01ac0e9001a004c015821d006610dc00e803701463a3c784824708ca12bc01a403781d20034009802b043a00cc21b802f0002007401b8e8f01d61b241504037805a03a405a800d002600ac10e8033086e0f7c1238037257e18fc7b240378fae1f9400683a5009e0594234892d039a04740d289b28067007478e8055006e3de48278469101a0c5a015c02f000200ac666402f805e07ba015c00d00260074083806b008a2ff40478f191f8e10dc01b84a71f5a1f543e8821d14a61f2482e802b1d960f7c1238f751f7a05942578074805701441618032801b000400e80e9001600ac026800d199a3c6476580370586089c02887d50fa2294c82e8033908a07fa006c04d0056004c00680e900d6015400e803d0dd600cc083806517de3a3c75d80670146135c763406581d201ac015804d0026003401e86eb0066015400e807300ca302c033403d84a200f4019801d020e01947478ec71d76028c26b4065803a01cc78483d11e2900ce0058001003a32546398c8b00da0b0c01993ee807b09440f480550d0e000400e803d192a31cc6458ccb0d920b0c019866327de073c27480c6807b094400e803d1d8e01cc78a403d820e015400e866300ca3a3c01e803680cb00b40f480010cb612948328071222d013601580e900d6002c0068001003a318c6948d731a2e1b24113804d04a235bc331869507a2073c10488871ac90136074806b0002318c0158d171776004c00680550dd6019c6b283d11add00ae009800d01d201ac02a800b003a090c1dd821725e60d7c1b5837105821cd40158d291ae633bc6af8d390d920f3409383230f820992015c00d00d6090c1dd801301d2015410b82c106e20ddc9a3814f201600ac3758001009a019417681b506c901360058001003a32540268ccc80cb004c00680e900d60154121821705821bac005801d00ca302c78c8f0900ce041c07e4065814601947e2929f006d019605192691006413c01b40558016000400e8f1d19a235dc7e380a3006e1f4482e80a5104215bc6e08ecf105a3f22026c06d27dd00d600e8f15014635ba006c02f081201ac005803500260074026806502721fdc02a810700fe003419b8edd014600dc3e8905d104215bc74c8bff1e91003602a800b003a378c6f6806f0172091c34f83cd2292003203fc23b00161fdc00e807f066e378c4f38d7a80ff007476e89e71b3501960098035009a019433e82c880cb002c000801d1c1a3c746688d771f8e058c051803704761f543e887c920ba240c410856f1b823b3c5ff8fc8809b002c0178001003a01347068f1d19a235dc7e18fc7066e028c01b82411e961f4405d89ed20ba3b3c6e09269121e0b147d2404da60e007409c8065047a0154083804d001a116418b880910e200dc0af404d80aa019400587f7047a007403f83371bc62f1c4f6804d1af501fe02a806500161fdc11e801d1dba307c4f6804d1b35015600080e518e50136032823d00161fdc3318107003a015419b804d1bc5015600e8edd009b1b24026805480cb0334703404d814600b405a87d120ba49a416087d50f92002c27484f109de0194026872a80cb002c000806f04ba1bac070404d842e18bc0f48383070a01340b180e100ea1294868404d9c02381486884b7220d00d60098001003a3de46528eeb01d2002c7ba86c91a8e028c01a80370fa21f6c82e84a1104202942b78ea51b4e3ddc5ff8f710cc61b9201ac00b1eea395c3378713003a3bac6a380a30002329416481050cf208d401a4013805e1024009802f000200740328c951dd634a41a8834f0672378c7198edd0256344c9048165020a11a403f804d0f961f940e681a501b901fe017820b211200741bd83810406) (ReplayFast.packedGroup 6 0x49c5988551024e24145988129147a000c474806a824f2cc402781268253070c598412796c6072c4c48b630386049c51d909b0056054497b8b5b15a60aac5ab411d8392277a088c11d02222d8c0e58988823b047422190a5024f277c0e48b62823b28ec089c1c316c504460048111023a46f4089411d96c604440048b5b023a2dac015882921622d5c2e282ab23c62ad4472886501a221f440c8acc823b0024089c11d147504465b18111038628e2088cb6916c6072c0e48829130e277457c802b213618843ae8b5515a24ff45ad406b83922782028c72900a1019e089806680ab0444197405180d6014425680548247408c4ce411f8156001c0234115800e07d2089c35506a63832033ce7f00ce0d5c6e9411183924482059c4c306fe23fc00280b281c30a2c2a1853480031bc4000401395e6004c4e681c9009e2c1a047c1010249004e001813f027a29943a783bb11b60de40888d4500261bac3dd8f6301463dcc2788afe80270de41dd8e55001a02f4070808f1f9a418436790a9002504463bc81e2821f17bc30180648003000408f410d8002068a084c00105f9041e0008320820b0004108410180020ad207fc001052903f6000817a81f300040e940838002020a078c0010ea503ae000817881d3000411b40e580022c8a013c001004d038e000897481c300040a940dd80021532012c0010049021e000808681a300040d540cd80021c1a065c0010b8102f6000871a817700041fb40b98002275a002c001000902d600087468167000414340af80024742055c0010491029e0008bf6814b00041fa40a380024fda050c0012735025e0008978811f0004135408980021be203fc001057501d600092d080e700049674071800223c2037c001190901b6000907a80d700047c2406780023982032c001033d016e00083f080ab00047c34051800232c2026c0011f29012e000894c808f000410a40438002459a01ec001061100e60008b1c806f1e1491a4035800206640cf85eb282100ce00081dd0e5e1cac35e856680630004978402f80021072015c0010bc1007e00082b6803b000415e928a802f00040ea400d80020cfa005c49f075e2d32004c0010579001e00082da80070664000c003000e000400584330082056c4ad868312ce007400a83990812130c1eb832d125608b412193a109f6446c1de4001800e000400e8015009e22440158183037242b45718009006200d4006872b0e5e19f401c87ff0a920e8c01987a303360ef423b85a3008a475c07f8047005d0036006802b001200c401a804f000222440c181b915c642b4313801f000e005438787090e2a00f407a8017024a158c5d0811b0e4e128c84e8037031e23344958ce5035a13dc2db821d0bb205840039107008e010c1618ec91a2a3ae476284811911011e000846f2621010e00e8f071d1a324c1e88f12806f013c000800d112200ac0c181b9215a00f45d0909d0062001c09287270c8e07ac01b8781017d00f60278001001a224438a802b001200c401a90ad030606e400f8007002a0ed423693bd065231b4495803703d600ee1bc8306806b060c02780011122189c003868722521f4c3a78ab10f46005c292846d076900c6004800d009e0004448802b030606e457190ad0c4e007c003801d002a010454687330e561c3c38a80ff006a00c434391290e9e20e495881d7002e11dc1da8d891b2203ec68d4035812e0ca48028119277900c6003800d005600245468733243a00d400a804f000222448568041030606e4395870f01fe2b8c00f801d18da24ac01b81eb017e0de40178da30eda00c201ac617214e005c09f877d090900c646d93b3164900260278001001a224401590ad030606e400f80070c32260c8878283008a4224018874f013631b401a8a8d00123ffc1dc4035809e00040068891000e007c01590ad221e4224018874f18da00dc022818303720a0c4c1809b277a05140a883b51fea00d48318776806f013c000800d112200ac8568007077609440f583b8806b001c00a904d060e1e8c1bc81eb125500c6000804f00560a0c1da910f0c3222448568711027e0ef423b8485060d00ae0278001001a22440158035067a00ac30b80312286005488981ed171e241c11740358c2e007c00a813f0282457c3549382806300ac30b804f00020034448801f000e00c4546867d00721ffc01a86c304a2091c01d85a30b4a1e8c9c1838d0e4e41e406e8036807700ac0038617006a41948fc800d009e000444880390ffe19f436181e90c4e475c44787d3032a1e8c9588088806b001c2e786c111c100c6015804f00022244399872b22c600c41da90711c4a11b426091f9067900c6015800725424194021402b801a00c402780011122007c003874f01c600ac32181eb0d1219f405f879b22c600d418083b52542126c01d82af1f5208a475c403b953a2ce201ac74f003a011a015c0310056038c3a7804f0002224400381e1003a00541fe8035151a00dc39383a300721f1c01987ff26b62ce42e3838b08ee1804860881c8073001c00a8901174e457a01bc001009e049422d4035800200340c780e30e9e013c4488627003e001c00a87330e561e6c8b183b90e1e1c5449587a10f3e11342b8834906d202ac0178035006e02fc3b986a0806f013c000800d1122458c3958733000e007400a81e922b6))) (q (q (ReplayFast.packedGroup 6 0x440414019811200ca000c08300120002008c1c100150006008800b038222440009147002228bc30780a50886439c38a8ad7257500060048019112200141bf809900020ef48ab80bb03b50006002837f1122006404c88fb0022147c9f39105004e02ec055810f000602e43d1843500022332055c71512564ef419440998776147c1e140358bae01aa00cc073002300244488011215a2d3451781bd00320edc4ec40118012224400a8099012a00441dd83bd024a215406e91ad000614cc0498b4700d604cc01a409980120262020c55d008102665a6809796a2224441e801501022d048a38ae3031217145798a2f00861d640a6842d0192024c04b806b235a037a04bc495035102068a3871d0e2a47542aa84e10362020439782dd0b621c2c25440958e2a475445285550e5e19dc1cb409396722dd43d98b7880d30eec04583bc80232244008915701fe0ef2008c89101fe0f0c1de8255049e130c059804700020a040088021015a01b40014041808201a4023801701c643844e340878caa1bc4158408380122d32040d3a1089a1ea2034c0b101c5001e0ec8619000e0412020c55d024a0764020804312161eec0ec80431216354202ec0e50101015e2ab806a804f00c43a7400d804e000c09f874f001a00fc08f81370316004c00c804f002a01d40939311003a45f40848379068e0ccc0058e7f1e96239c68983251111009e009801900ea013c00a81031a8e042c005801d01a2037a00ec74f26223de2009c10f019a004c0c186291562013c001800d007e005408f809b0316015c48a8137025646bc0138093010e02944484013809e000c006803f0026047c0c581370039004e001800d012a013c0908563240a15540348019007e043c00a80cd023e01740fa87bb0d421cac3cd8643112202fc38b80b5055e2b6c31385eb0c2e42d403c813702da00a42db92910b8624741bc91d90025017608f8095009e04842b180690032000c006803f021e0054066801702021b4c39286f500ba01e4041813702da220401485eb04da0d2c05f878d0d890176392803f02ce026402e861309922a0a04ac04f00e70014233838880d3013c034800508060e22034c12900ca185c021804f000a000c09981210aaa14cc2b1806b0856100c59c803585ae2d0200cc00d01fe0f0a006c00d00320eea019c6f50065006608f80350186000c9ef8829003100d600680350186013c00a8003023e02a403480db01ce220419e4069812a0f0a029c0172652011a01ac00d0186043c0278015000601cc09b813d027e05bc0b4811f015210c40628063012a0b8c17388a7001624ec1ea8069006a014c04b85a907764a443a7893f11221d2455781150dd9025e3d5839105a5014e21882131736344c0294035800602bc0c480f10bd2084c01a40958186000c09b813d023e03140318027012a02bc0c485e9006a100409180f0812b02e418593ba80e70f0c006400f818600542e5811a801b003c0618003023e003400c4027804e0a6400b401984f2025a006c11f001e02bc1f386170e9e006408a800c803302bc30c8617001e047c1f380c3009e000c0998015003200ec052843d27e61e0405f86cd14ca2a040e18a1513f500ee448807480331d3c054931114de1e0403093f3110210f408188911ef1003e00780c3003201841bc933702050066061811f0152003c00a80031102040a007c00f00e6030c00a800300e200ec00c8881015202aa01dc30700160494299804f000604cc00393110e9e328c72a823114d629a405f90cd14d90066183800b002a01cc02780d32515003e183800b0186000c007801b174200ec06a8019014202ac04a806c80330c1c00580c301aa018400c800f00e60054001910312360efc9888ea30ef63d741658a568077030c0308387025a00ec005412d818601841c380f100e6006c007804f002a000c21783b3025a037441183bf26220de47ae412d870e442464e8e9d044e235c0fc411b8eae0cf2061c11b08da002a05bc0f5123a01cc1c380c3076602da094c189030e000c065800705fe07cc13f802e824f00e417f813082470dd41dd40df81be4a2a072c62b03920a32034c1bf00d1014602880e481bf037c0dd82f281bf27bc0e182f2810326ac0e189d0809b158c0354025810201aa005c129001622f4026812312c600944d1897f22662674015898f0556265487a910501be22040014123a84e002a026c04d125a44cc4ce897f02464f0c4cc85bb12e2009412f89a2809b0584005c04f001500964bf89a1009e049c027804d026a00144ce81a1006200941e7899912e225a41b18962824f42b4091404d849a44cc3f88122804b04b43d9862b0392070c0978025125a0ea495c82b9024d0096315812d0f660724496812f12d604d401287cf24024cb43a7804c826b0ffc4b8412f839224b43159427024504b6315812327ce0682093c127126504a60b98940824f24f44a185c50ab5047630c811d0c02010a08ec0b10dee1422058c0430be217f42fb8603016210e40238189135d02c621c8016813f15b404f9062805300a40c8827101610236046806a8227133c0354091812201aa088c53b0aa501ae598804f16c604740898a3b02222c5c852840b00d6147c9f393c3166244cc0048b6716be2b4c1b18afa82272cc4027811282232cc4027811080d701ac0278b6280d7) (ReplayFast.packedGroup 6 0x1c03a8000800f01d40048025000e29440e18b8a800f001c004801101bd001e004800d000e008406f4007801e000c0998009004a002c2998007002e0ffc04692db0c2e070c8668a48802f003c012800b009a14cc0018133002a0024028801703c2015400783a90012070c866802906ba206c434841f004e0172014c2b901bd009603a80248023003c8998003002203e2013c02716e10096004806880274c44479400f8026003c08e81d08047509c01e401f887600f200dccb3007900661ff8b50801f004c00786f70145004e02181870c3202bc07480ca801f003c0118007801e00fc00780390032006c01d8007003e011c054808500c2004a00fc00100ed006e007803b0072001c00d801f05be004a00fc00f0032000401c80768037001c0234019801e0132009c25b0019003e007868109fe031c0868052801f005c003c6890092001c06386eb006600ac00381d900921a2445991070036031c00986eb003201c40018025005201e401f800e8033007c015800708f2441c3448049018e00b445986eb013e076403880af00ca00942fb81830032030a014c029004a0814040402b800e441c3448049018e00b44598634803f1bac015802f003e076402486891166001c883801b018e00c4062802900c200cc02680808063007c061401b803604ec203402b803e001c88386890092031c01680130dd600ac00d802900660104011803f0006003e03680c30306003a015c007220e0764038401f800e441c3448049018e1bac0ec802500e100660008061007a422c48e801900b5001e0038013000642cc01b868900920114003801b0026007c37b802f0316260c308806d00561d6c03f800f801e020a00fc57f0dee1bac01789830c22001c00d801300921a240ec80a100da030c015803d00d6094c03d824500b2082c05b939105ca012a009c0490d120764459801f0dee004c1488407240204dc02280570419004e0ec86eb003e004c344804900c601f4018804480fb015c019807c811b02bc01e404b8002012c04683c7011d016e02d80a6811f36e46af408d9b3603ec69c405b80b60f2c1e483c71db9018e01a85d10089017e3f8803c80332e6c00d806300be0ca400c933481030104089825b005a441a03ec0290081016e02d803d807a2c4203ac07d0c6d00f601e81c5007a00240dd8a1e807b273c01e9133164100f64e7803d03962c4201ed133164200040048015004e023450d803d143a000c09990cd0a66002a01ec08d001244cc00a802714362c840008075010200f450c92f9143902368998b2103862c4203cc0790185022e87a86fe81131e0c2f2408781ea0e9a042c0f501d9020e07a80ee80170494005404d809a002a040c08d001501fe2ae800a80fb1594005407b80f6002a03cc0d5001501d603c800a80130024005407388420d8a037c5bd01ed01ae2fb819c8097000402540698002079202ac0012591014e252848a808b1294248404189a601aa01fc54f00d500ee25f806a807313040354037890601aa019c6c100d500b62e7806a80531274035402781ba002a011c55f00d50086045800a803f441c83281d902fd00661b79364802701f401e40118002004a004c183009e00040328617001242b4001801511d211dc1de8075003900260088008802700e417c81308013060c03286170e9e000c0098045001a470403591bd0012060c03286170c0e013c000809b0182499c5a081111699004e00a804f0002000c0668ba10072004c0ab8293018600fc0144013809e00040238017002a00340018ba1019e4044414806f02563f3448f864f011e46da008c0d7024200440614009802a000c0048125007e034c090801300a620a4027800100d201d2009c00d024a013c127803a80130134001804f002a23a40088009002620a41de803a802700ac5d0810f0306013c032861700061294246801511d201149878013005e462c48b8001004601d4348872a802700049c9805101d60152004c0110306019430b800300561294246804f0002002400b40118306019430b8003007e046404d400988c60142002cb7116922d0c5768b3b0a0a2b12000c0150002004c0048891228e00141bf826f00fd000600088910012451c8ab8011006e006400f827d021e1ffa00fc0091122451c002837f0de1006600080091122451c002801306fe021a009c891001200048a3915700222334087938280032244004914722ae004401b82c10002004c083867f0cf21e6a009c009058219f4341879a802300244488717228e00146da844b013a33b41d08bf90ebe17fc3c3893106fe0062004c0130012007c51780830002224400a800302660044020802716824704049853700d60b5c0de8b89084a2762008c0090022007e0048ae3112200ac41e8021003e191c327865d0caa1e143af8c6d12261e8c000889121da060c313874f16222d445798b4101a24ac418d839b1b2e002a00fc00111220084876801f107a00344f1800915c6000444880150e9a49145888b5115e602f418d839b1e4e47c4123941a80432244000801f030620f40198449005600245718df30652422499f832b16a22bcc01080fd0b1e19541cd8281262200b2019c1df0732190c32380bb22e2021418e8964803f2244019801f06fe0012019c005001201cc1bf80831122130c04b4027812a130c0404011945e)) (q (ReplayFast.packedGroup 4 0x9dc2a18b38800b003c00687910006013c000800701c2001494792670a2e2d0200dc1cb13b1005e0a8818d01150036006801580162762006c00b16a6003c00893c300060004003851f16722bcc9888b510a861d641cd860a8017002c001c04f13de004400b800d000605bc0b6801b07520c1c003400d8022000c00793c3220a013c003813d026e005449c801b00420034043874f26e2045a00dc00f220a04f400a81370b9624e40998017214a102c9e18151009e00040038b7317062dfc56e801b160a42b400f80891719006e007804f16e61834000800701b22e3400d826303cd00868808393002e4f0c027802101e62e140079105027a005409b85cb127204cc060804f00021d240128afd15aa1d6440c80732672224c02f85dd132225145bb40258e9216fc0278001000e45ec8c285970eb2213c5308b008043441409e8015026e172c00b804f239a001a006c0910019005e0278b4b0042009401a9101102202440a38016804b003c9e1804f168623d459a9105000e11ec0018133027a04dc2bd893900de2cf2010c3930006005e00793c3009e2d0c2df8b350c1a23d488280c10002001c099813d026e24e43a4917b167a15f42cb934a8023004400381cb001e013c00092da8023013c034400b8396001a004c1c5000d00060278000800f) (q (ReplayFast.packedGroup 3 0x2d3400381c70001000e0048001800e000c0e5800f0022000c00a93c30c12000400285b9000e00d42a2861b001a4294205800b04ee007c432887d25ca449c579400b801e000c008801527860004002803500162d140098b36800b000c003801b0006001c0e5800f0022001c001800d27861824852840b0042006400f874f0002005c00e83bb000a019c1278422800b003c0088007000600349e18609214a102c01080190046007c88280c10009005e0078011000e000c00693c30c12429420580210032008c00f9105018205441c98177000b005c002402180224f0c3a7804f0006001c08481cb26210066007801907fe) (ReplayFast.packedGroup 0 0x3009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29671 : (runProg 6 (evenMask 217) (s29671,get4 s29671 0) p29671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h62 h70 h78 h88 h90 h96 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s29671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,Z5207,Z960,Z960⟩,⟨(R u26 Z1524 26),Z6438,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2326 109),(R Z7277 u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z177,Z3813,Z177,Z177⟩,⟨Z1094,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1094,Z1094⟩,⟨Z1756,(R Z6792 u128 128),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z7490,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R Z4614 u62 62) u126 126),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u24 Z1207 24),Z5688,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1983,(R Z6944 u70 70),Z1983,Z1983⟩,⟨(R Z2809 u56 56),(R Z7611 u128 128),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4867 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1400,(R (R Z5845 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2197,Z7071,Z2197,Z2197⟩,⟨Z3105,Z7776,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,Z5267,Z992,Z992⟩,⟨Z1583,Z6534,Z1583,Z1583⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7412,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1110 24),(R (R Z5486 u62 62) u126 126),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u107 Z1830 107),Z6843,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2613 113),Z7526,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4734,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1261 26),(R (R Z5745 u62 62) u126 126),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2032,(R Z6964 u70 70),Z2032,Z2032⟩,⟨Z2839,Z7690,Z2839,Z2839⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1420,Z6006,Z1420,Z1420⟩,⟨(R u107 Z2228 107),Z7131,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3255,Z7815,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,Z5287,Z1009,Z1009⟩,⟨Z1613,Z6646,Z1613,Z1613⟩,⟨(R u49 Z2505 49),Z7440,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z4056,Z300,Z300⟩,⟨Z1148,(R Z5543 u96 96),Z1148,Z1148⟩,⟨Z1876,Z6870,Z1876,Z1876⟩,⟨(R u120 Z2673 120),(R Z7556 u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z500,(R (R Z4782 u62 62) u126 126),Z500,Z500⟩,⟨(R u26 Z1315 26),(R (R (R Z5772 u62 62) u96 96) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2062,(R Z6996 u70 70),Z2062,Z2062⟩,⟨(R u113 Z2937 113),Z7725,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4949 u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1464 u96 96) u124 124),Z6182,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u43 Z2246 43),(R Z7172 u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3326,(R Z7847 u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,Z5358,Z1042,Z1042⟩,⟨(R u24 Z1636 24),(R Z6727 u70 70),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨Z2522,(R Z7460 u128 128),Z2522,Z2522⟩⟩,⟨⟨Z342,(R (R Z4364 u62 62) u126 126),Z342,Z342⟩,⟨Z1187,Z5580,Z1187,Z1187⟩,⟨(R u109 Z1930 109),(R Z6902 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z7589,Z2734,Z2734⟩⟩,⟨⟨Z565,Z4821,Z565,Z565⟩,⟨Z1371,(R Z5808 u124 124),Z1371,Z1371⟩,⟨Z2093,(R Z7018 u70 70),Z2093,Z2093⟩,⟨(R u107 Z3041 107),Z7749,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z883,Z5028,Z883,Z883⟩,⟨Z1499,Z6342,Z1499,Z1499⟩,⟨(R u45 Z2307 45),Z7225,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,(R Z5225 u96 96),Z970,Z970⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z6447 u128 128),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 Z2330 45),Z7288,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z181,Z3818,Z181,Z181⟩,⟨(R u24 Z1098 24),(R (R Z5429 u62 62) u126 126),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1775,Z6804,Z1775,Z1775⟩,⟨(R u113 Z2558 113),Z7496,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,(R (R Z4644 u62 62) u126 126),Z366,Z366⟩,⟨(R u24 Z1215 24),Z5701,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z1993 u70 70),(R Z6949 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2815 120),(R Z7617 u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4874 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1408,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1408,Z1408⟩,⟨Z2203,Z7085,Z2203,Z2203⟩,⟨(R u109 Z3147 109),Z7789,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z996 24),(R Z5271 u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1587,Z6562,Z1587,Z1587⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7417,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R Z5500 u124 124),Z1114,Z1114⟩,⟨Z1843,Z6850,Z1843,Z1843⟩,⟨Z2626,Z7533,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z4746,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1301 u90 90),(R Z5754 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2043,(R (R Z6970 u70 70) u128 128),Z2043,Z2043⟩,⟨(R u120 Z2878 120),Z7695,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z750,Z4928,Z750,Z750⟩,⟨(R u26 Z1426 26),(R Z6034 u70 70),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2233 107),Z7138,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3262 u128 128),Z7825,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z5301 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1617,Z6694,Z1617,Z1617⟩,⟨(R u113 Z2509 113),Z7444,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,(R Z4112 u124 124),Z320,Z320⟩,⟨(R u24 Z1152 24),(R (R (R Z5549 u62 62) u96 96) u126 126),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1882,Z6876,Z1882,Z1882⟩,⟨(R u49 Z2688 49),Z7562,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4789 u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u26 Z1319 26),(R Z5778 u96 96),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2074 u56 56),(R Z7001 u70 70),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u26 Z2962 26),(R Z7731 u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u16 Z796 16),Z4997,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1468,Z6296,Z1468,Z1468⟩,⟨(R u43 Z2250 43),Z7192,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3353,(R Z7852 u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨Z1067,(R Z5376 u96 96),Z1067,Z1067⟩,⟨(R u24 (R u16 Z1642 16) 24),Z6737,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u49 Z2526 49),Z7472,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z346,(R (R Z4414 u62 62) u126 126),Z346,Z346⟩,⟨Z1191,Z5658,Z1191,Z1191⟩,⟨Z1943,(R Z6911 u70 70),Z1943,Z1943⟩,⟨(R (R Z2758 u56 56) u62 62),Z7595,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z594,(R (R Z4847 u62 62) u126 126),Z594,Z594⟩,⟨Z1387,(R Z5815 u124 124),Z1387,Z1387⟩,⟨Z2102,(R (R Z7026 u70 70) u128 128),Z2102,Z2102⟩,⟨(R Z3047 u124 124),Z7756,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z921,(R Z5044 u124 124),Z921,Z921⟩,⟨Z1506,Z6350,Z1506,Z1506⟩,⟨(R u109 Z2313 109),Z7244,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z982,(R Z5248 u96 96),Z982,Z982⟩,⟨Z1575,Z6506,Z1575,Z1575⟩,⟨(R u109 Z2357 109),Z7400,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z187,Z3854,Z187,Z187⟩,⟨Z1102,Z5473,Z1102,Z1102⟩,⟨Z1781,Z6814,Z1781,Z1781⟩,⟨(R u49 Z2577 49),Z7512,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R Z4700 u124 124),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R (R Z5715 u62 62) u96 96) u126 126),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2006,(R Z6955 u70 70),Z2006,Z2006⟩,⟨(R u120 Z2819 120),Z7624,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4882,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1412,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1412,Z1412⟩,⟨(R u43 Z2212 43),Z7097,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3211,Z7794,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1001 24),(R Z5276 u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1591,Z6574,Z1591,Z1591⟩,⟨(R Z2482 u128 128),Z7421,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z244 u70 70),Z3976,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1130,Z5521,Z1130,Z1130⟩,⟨Z1856,(R Z6855 u128 128),Z1856,Z1856⟩,⟨(R Z2650 u56 56),(R Z7538 u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z455,Z4769,Z455,Z455⟩,⟨Z1306,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1306,Z1306⟩,⟨Z2048,(R Z6987 u70 70),Z2048,Z2048⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7709,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4932,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1430,(R Z6052 u70 70),Z1430,Z1430⟩,⟨(R u107 Z2238 107),Z7142,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3274,(R Z7832 u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1030,Z1030⟩,⟨(R Z1621 u96 96),(R Z6713 u70 70),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2513 113),Z7449,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z329,Z4232,Z329,Z329⟩,⟨(R u24 Z1156 24),(R Z5556 u124 124),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1887,(R Z6883 u128 128),Z1887,Z1887⟩,⟨(R u113 Z2713 113),Z7578,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4804,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1323 26),(R (R (R (R Z5786 u62 62) u96 96) u124 124) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u120 Z2083 120),(R Z7005 u70 70),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7736,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5013 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1488,Z6308,Z1488,Z1488⟩,⟨(R u107 Z2272 107),Z7200,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3372⟩⟩,⟨⟨⟨Z164,Z3769,Z164,Z164⟩,⟨Z1076,(R Z5381 u96 96),Z1076,Z1076⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6758,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z7477,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z351,(R (R Z4546 u62 62) u126 126),Z351,Z351⟩,⟨(R Z1196 u88 88),(R (R Z5669 u96 96) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1962,(R Z6933 u70 70),Z1962,Z1962⟩,⟨(R u120 Z2764 120),Z7600,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z611,(R (R Z4857 u62 62) u126 126),Z611,Z611⟩,⟨Z1391,(R (R Z5826 u62 62) u126 126),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7032 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3067,(R Z7762 u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5054 u62 62) u124 124) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1513,Z6406,Z1513,Z1513⟩,⟨(R u109 Z2317 109),Z7253,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,Z5260,Z986,Z986⟩,⟨Z1579,Z6526,Z1579,Z1579⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7406,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z191,Z3861,Z191,Z191⟩,⟨(R u24 Z1106 24),(R (R Z5479 u62 62) u126 126),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u107 Z1815 107),(R Z6838 u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z7521 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z386,(R (R (R Z4722 u62 62) u124 124) u126 126),Z386,Z386⟩,⟨Z1254,Z5727,Z1254,Z1254⟩,⟨Z2021,(R Z6960 u70 70),Z2021,Z2021⟩,⟨(R u120 Z2823 120),(R Z7629 u128 128),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4892 u62 62) u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u26 Z1416 26),Z5976,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2224 43),Z7125,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3235,(R Z7802 u128 128),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R Z5282 u124 124),Z1005,Z1005⟩,⟨Z1609,(R Z6600 u128 128),Z1609,Z1609⟩,⟨(R u49 Z2490 49),Z7436,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z270,Z4032,Z270,Z270⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5532 u96 96),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1866,Z6863,Z1866,Z1866⟩,⟨(R u120 Z2660 120),Z7550,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z489,Z4776,Z489,Z489⟩,⟨(R u26 Z1311 26),(R (R (R Z5766 u62 62) u96 96) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2053,(R (R Z6991 u70 70) u128 128),Z2053,Z2053⟩,⟨(R u113 Z2921 113),(R Z7717 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z782 16),Z4940,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z6094 u70 70),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨Z2242,(R Z7151 u128 128),Z2242,Z2242⟩,⟨Z3319,(R Z7841 u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),Z5332,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u24 Z1630 24),(R Z6722 u70 70),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2517 113),Z7454,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,(R (R Z4248 u62 62) u126 126),Z335,Z335⟩,⟨Z1161,Z5572,Z1161,Z1161⟩,⟨(R u45 Z1892 45),(R Z6892 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),Z7584,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4814,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1327 26),Z5797,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u120 Z2089 120),(R Z7011 u70 70),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u43 Z3009 43),(R Z7740 u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5019 u62 62) u96 96) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1494,Z6330,Z1494,Z1494⟩,⟨(R Z2294 u124 124),(R Z7214 u128 128),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3378⟩⟩,⟨⟨⟨Z172,Z3795,Z172,Z172⟩,⟨Z1089,Z5392,Z1089,Z1089⟩,⟨Z1731,Z6783,Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R Z7485 u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4580 u96 96) u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u24 Z1202 24),(R Z5677 u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1972,(R Z6938 u70 70),Z1972,Z1972⟩,⟨Z2779,(R Z7604 u128 128),Z2779,Z2779⟩⟩,⟨⟨Z615,(R Z4861 u96 96),Z615,Z615⟩,⟨Z1395,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1395,Z1395⟩,⟨Z2176,Z7038,Z2176,Z2176⟩,⟨Z3074,(R Z7768 u128 128),Z3074,Z3074⟩⟩,⟨⟨Z941,(R Z5198 u96 96),Z941,Z941⟩,⟨Z1517,Z6422,Z1517,Z1517⟩,⟨(R u109 Z2322 109),Z7263,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,(R (R Z5220 u62 62) u126 126),Z967,Z967⟩,⟨(R u26 Z1530 26),Z6442,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2327 109),Z7278,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z178,Z3814,Z178,Z178⟩,⟨Z1095,(R (R Z5417 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1768,Z6796,Z1768,Z1768⟩,⟨(R u113 Z2555 113),Z7491,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4616 u62 62) u126 126),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1209 24),(R (R Z5696 u62 62) u126 126),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1986,(R (R Z6945 u70 70) u128 128),Z1986,Z1986⟩,⟨(R Z2810 u56 56),Z7613,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4868,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1403,(R Z5854 u124 124),Z1403,Z1403⟩,⟨Z2200,Z7073,Z2200,Z2200⟩,⟨(R u45 Z3121 45),Z7779,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,(R Z5268 u96 96),Z993,Z993⟩,⟨Z1584,Z6540,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7413,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1111 24),Z5489,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1833,Z6846,Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z7529,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4741 u96 96),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1280,Z5746,Z1280,Z1280⟩,⟨Z2035,(R Z6966 u70 70),Z2035,Z2035⟩,⟨(R u120 Z2867 120),Z7692,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4903 u62 62) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1423,Z6008,Z1423,Z1423⟩,⟨(R u107 Z2229 107),Z7132,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3258 u128 128),(R Z7816 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R (R Z5290 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1614,(R Z6672 u128 128),Z1614,Z1614⟩,⟨(R u113 Z2506 113),Z7441,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z4060,Z308,Z308⟩,⟨(R u24 Z1149 24),(R Z5544 u96 96),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1877,Z6871,Z1877,Z1877⟩,⟨(R Z2678 u124 124),Z7558,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z503 78),Z4783,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1316 26),(R Z5774 u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2064,(R Z6997 u70 70),Z2064,Z2064⟩,⟨Z2942,(R Z7726 u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4964 u62 62) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),Z6206,(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2247 43),Z7188,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3328,(R Z7848 u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R Z5360 u124 124),Z1063,Z1063⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (R Z6730 u70 70) u128 128),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u49 Z2523 49),Z7465,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z343,(R Z4384 u96 96),Z343,Z343⟩,⟨Z1188,(R (R (R Z5584 u62 62) u124 124) u126 126),Z1188,Z1188⟩,⟨(R u109 Z1931 109),(R Z6904 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2744,Z7591,Z2744,Z2744⟩⟩,⟨⟨Z579,(R (R Z4824 u62 62) u126 126),Z579,Z579⟩,⟨Z1381,(R (R Z5809 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u120 Z2094 120),(R Z7020 u70 70),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u107 Z3042 107),Z7752,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u26 Z894 26),(R Z5033 u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1500,Z6344,Z1500,Z1500⟩,⟨(R u45 Z2308 45),(R Z7226 u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,Z5230,Z971,Z971⟩,⟨Z1572,(R Z6448 u128 128),Z1572,Z1572⟩,⟨(R u45 Z2331 45),(R Z7289 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z184,Z3823,Z184,Z184⟩,⟨(R u24 Z1099 24),(R (R Z5452 u62 62) u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1778,(R Z6805 u128 128),Z1778,Z1778⟩,⟨Z2574,Z7497,Z2574,Z2574⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R Z4668 u62 62) u126 126),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u24 Z1218 24),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z1994 u70 70),(R Z6950 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2816 120),Z7618,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4875,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1409,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1409,Z1409⟩,⟨Z2204,Z7086,Z2204,Z2204⟩,⟨(R u109 Z3150 109),(R Z7790 u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z998,(R Z5272 u96 96),Z998,Z998⟩,⟨Z1588,Z6564,Z1588,Z1588⟩,⟨Z2435,Z7418,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1115,(R (R Z5501 u62 62) u126 126),Z1115,Z1115⟩,⟨Z1849,Z6851,Z1849,Z1849⟩,⟨Z2628,Z7534,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),(R Z4748 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1302 u90 90),(R Z5755 u96 96),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2044,(R Z6982 u70 70),Z2044,Z2044⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7696 u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z764,Z4929,Z764,Z764⟩,⟨(R u26 Z1427 26),(R Z6042 u70 70),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2234 107),Z7139,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3263,(R Z7826 u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3690,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1024,(R Z5304 u124 124),Z1024,Z1024⟩,⟨Z1618,(R Z6708 u128 128),Z1618,Z1618⟩,⟨(R u113 Z2510 113),Z7446,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z321,(R (R Z4114 u62 62) u126 126),Z321,Z321⟩,⟨(R u24 Z1153 24),(R Z5550 u96 96),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1884,(R Z6877 u128 128),Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R Z7563 u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4791,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1320 26),(R (R Z5780 u96 96) u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2075 u56 56),(R Z7002 u70 70),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7732 u128 128),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4999 u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1471,Z6298,Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z7193,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z1070,(R Z5377 u96 96),Z1070,Z1070⟩,⟨(R u24 Z1643 24),Z6739,(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u49 Z2527 49),(R Z7473 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z348,(R (R Z4416 u62 62) u126 126),Z348,Z348⟩,⟨Z1192,Z5662,Z1192,Z1192⟩,⟨Z1955,(R Z6913 u70 70),Z1955,Z1955⟩,⟨(R Z2759 u62 62),(R Z7596 u128 128),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z605,Z4848,Z605,Z605⟩,⟨Z1388,(R (R Z5816 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7027 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3061,(R Z7758 u128 128),Z3061,Z3061⟩⟩,⟨⟨Z922,(R (R Z5045 u62 62) u126 126),Z922,Z922⟩,⟨Z1507,Z6364,Z1507,Z1507⟩,⟨(R u109 Z2314 109),Z7246,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,Z5253,Z983,Z983⟩,⟨Z1576,Z6514,Z1576,Z1576⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7401,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z188,Z3858,Z188,Z188⟩,⟨Z1103,Z5474,Z1103,Z1103⟩,⟨Z1782,Z6816,Z1782,Z1782⟩,⟨(R u49 Z2578 49),Z7517,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4702 u62 62) u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R u24 Z1225 24) u56 56),(R Z5716 u96 96),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2017,(R Z6956 u70 70),Z2017,Z2017⟩,⟨(R u120 Z2820 120),Z7625,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4886 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1413,Z5903,Z1413,Z1413⟩,⟨(R u43 Z2213 43),Z7098,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3220,(R Z7795 u128 128),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1002 24),Z5277,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1592,Z6582,Z1592,Z1592⟩,⟨(R Z2483 u80 80),(R Z7422 u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z263,Z3984,Z263,Z263⟩,⟨Z1139,(R Z5522 u96 96),Z1139,Z1139⟩,⟨Z1858,Z6857,Z1858,Z1858⟩,⟨(R Z2651 u56 56),Z7544,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z459,Z4773,Z459,Z459⟩,⟨(R u26 Z1308 26),(R Z5761 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2049,(R Z6988 u70 70),Z2049,Z2049⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7710,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4934 u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1431,(R Z6058 u70 70),Z1431,Z1431⟩,⟨(R u107 Z2239 107),(R Z7144 u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3283,Z7835,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,Z5319,Z1031,Z1031⟩,⟨(R Z1622 u96 96),(R Z6717 u70 70),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2514 113),Z7450,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z331,Z4236,Z331,Z331⟩,⟨(R u24 Z1157 24),(R (R Z5557 u62 62) u126 126),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1888,(R Z6887 u70 70),Z1888,Z1888⟩,⟨(R u113 Z2714 113),Z7580,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4805,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1324 26),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2084,(R Z7006 u70 70),Z2084,Z2084⟩,⟨(R (R Z2997 u90 90) u126 126),Z7737,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5014 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1489,Z6310,Z1489,Z1489⟩,⟨(R u107 Z2273 107),(R Z7201 u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3373⟩⟩,⟨⟨⟨Z165,Z3774,Z165,Z165⟩,⟨Z1077,Z5384,Z1077,Z1077⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6763 u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7478 u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z352,(R (R Z4548 u62 62) u126 126),Z352,Z352⟩,⟨(R Z1197 u88 88),(R (R (R Z5670 u62 62) u96 96) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1964,(R Z6935 u70 70),Z1964,Z1964⟩,⟨(R u120 Z2772 120),Z7601,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4858,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1392,(R Z5829 u124 124),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7033 u70 70) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3070,Z7764,Z3070,Z3070⟩⟩,⟨⟨Z932,(R (R Z5056 u62 62) u126 126),Z932,Z932⟩,⟨Z1514,Z6410,Z1514,Z1514⟩,⟨(R u109 Z2319 109),Z7255,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z5262,Z988,Z988⟩,⟨Z1580,Z6528,Z1580,Z1580⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7408,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z192,Z3863,Z192,Z192⟩,⟨(R u24 Z1107 24),Z5481,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u107 Z1818 107),Z6839,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z7522,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z4724 u62 62) u124 124) u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1255 26),Z5733,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2022,(R Z6961 u70 70),Z2022,Z2022⟩,⟨Z2828,Z7630,Z2828,Z2828⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4895 u124 124),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1417 26),Z5978,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2225 43),(R Z7127 u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3236,(R Z7807 u128 128),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1006 24),(R (R Z5283 u62 62) u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1610,Z6612,Z1610,Z1610⟩,⟨(R u49 Z2491 49),Z7437,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4040 u124 124),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5537,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1867,Z6867,Z1867,Z1867⟩,⟨(R u120 Z2661 120),(R Z7551 u128 128),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4778,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1312 26),(R Z5768 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2054,(R Z6992 u70 70),Z2054,Z2054⟩,⟨(R u113 Z2924 113),Z7718,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4942 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R Z6100 u70 70) u128 128),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2243 43),(R Z7157 u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3320,(R Z7842 u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z5335,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u16 Z1631 16),(R Z6723 u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2518 113),Z7456,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z4337,Z336,Z336⟩,⟨Z1164,(R (R Z5575 u62 62) u126 126),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R Z6893 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),Z7586,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4815,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1330 26),(R (R Z5800 u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2090,(R Z7012 u70 70),Z2090,Z2090⟩,⟨(R u43 Z3011 43),Z7745,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5024,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1496,Z6332,Z1496,Z1496⟩,⟨(R u45 Z2299 45),Z7216,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3380⟩⟩,⟨⟨⟨Z173,Z3799,Z173,Z173⟩,⟨Z1090,(R Z5394 u124 124),Z1090,Z1090⟩,⟨Z1742,Z6784,Z1742,Z1742⟩,⟨(R u113 Z2551 113),Z7486,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1203 24),(R (R Z5678 u62 62) u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1975,(R Z6940 u70 70),Z1975,Z1975⟩,⟨(R Z2785 u126 126),Z7607,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4863 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1397,(R (R Z5837 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2177,(R Z7052 u128 128),Z2177,Z2177⟩,⟨Z3075,Z7769,Z3075,Z3075⟩⟩,⟨⟨Z957,Z5202,Z957,Z957⟩,⟨Z1518,Z6426,Z1518,Z1518⟩,⟨(R u109 Z2323 109),(R Z7264 u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z968,Z5223,Z968,Z968⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z6445 u128 128),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 Z2328 109),(R Z7282 u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z179,Z3816,Z179,Z179⟩,⟨(R u24 Z1096 24),Z5423,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1769,Z6800,Z1769,Z1769⟩,⟨(R u113 Z2556 113),Z7492,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z364 16),Z4618,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u24 Z1212 24),(R Z5699 u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1991 u70 70),(R Z6946 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2811 u56 56),Z7614,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4869,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1404,(R (R Z5855 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2201,Z7080,Z2201,Z2201⟩,⟨(R u109 Z3143 109),(R Z7781 u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z994 24),(R Z5269 u96 96),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1585,Z6552,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7414,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1112,(R (R Z5492 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1837,(R Z6847 u128 128),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z7530 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4742,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1293,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1293,Z1293⟩,⟨Z2038,(R Z6967 u70 70),Z2038,Z2038⟩,⟨(R u120 Z2869 120),Z7693,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z724,Z4921,Z724,Z724⟩,⟨(R u26 Z1424 26),Z6010,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2230 107),Z7133,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3260 u128 128),(R Z7817 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1018,(R (R Z5296 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1615,Z6682,Z1615,Z1615⟩,⟨(R u113 Z2507 113),Z7442,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z309,Z4076,Z309,Z309⟩,⟨(R u24 Z1150 24),(R Z5545 u96 96),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1879,Z6872,Z1879,Z1879⟩,⟨Z2681,Z7559,Z2681,Z2681⟩⟩,⟨⟨(R Z509 u90 90),Z4784,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1317 26),(R (R Z5776 u96 96) u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2067,(R Z6999 u70 70),Z2067,Z2067⟩,⟨Z2946,Z7728,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z794 16),Z4974,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1466,Z6218,Z1466,Z1466⟩,⟨(R u43 Z2248 43),Z7189,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3351,(R Z7850 u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,(R (R Z5361 u62 62) u126 126),Z1064,Z1064⟩,⟨(R u24 Z1640 24),Z6731,(R u24 Z1640 24),(R u24 Z1640 24)⟩,⟨(R u49 Z2524 49),Z7466,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z344,Z4386,Z344,Z344⟩,⟨Z1189,(R (R Z5586 u62 62) u126 126),Z1189,Z1189⟩,⟨(R u109 Z1936 109),(R Z6906 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7592,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u16 Z582 16),Z4838,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1382,Z5810,Z1382,Z1382⟩,⟨(R u120 Z2095 120),(R (R Z7021 u70 70) u128 128),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u107 Z3044 107),(R Z7753 u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u26 Z898 26),(R (R Z5034 u62 62) u126 126),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1501,(R Z6346 u128 128),Z1501,Z1501⟩,⟨(R u45 Z2309 45),Z7238,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,Z5234,Z972,Z972⟩,⟨Z1573,Z6494,Z1573,Z1573⟩,⟨(R u45 Z2334 45),(R Z7292 u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z185,Z3825,Z185,Z185⟩,⟨Z1100,(R (R Z5462 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1779,Z6809,Z1779,Z1779⟩,⟨Z2575,Z7499,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4686 u62 62) u126 126),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u24 Z1222 24),(R Z5709 u96 96),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R Z1995 u70 70),(R Z6952 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2817 120),(R Z7622 u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4878,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1410,(R Z5867 u124 124),Z1410,Z1410⟩,⟨Z2205,Z7093,Z2205,Z2205⟩,⟨(R u109 Z3151 109),Z7792,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R (R Z5274 u96 96) u124 124),Z999,Z999⟩,⟨Z1589,(R Z6566 u128 128),Z1589,Z1589⟩,⟨(R u16 Z2455 16),Z7419,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1126,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1126,Z1126⟩,⟨Z1850,Z6852,Z1850,Z1850⟩,⟨Z2648,Z7535,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4749 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1304 u90 90),(R Z5756 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2046,(R Z6984 u70 70),Z2046,Z2046⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7703,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z767,Z4930,Z767,Z767⟩,⟨(R u26 Z1428 26),(R Z6044 u70 70),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2236 107),Z7140,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3270,(R Z7829 u128 128),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z88,Z3694,Z88,Z88⟩,⟨Z1025,(R (R Z5305 u62 62) u126 126),Z1025,Z1025⟩,⟨(R Z1619 u96 96),(R Z6710 u128 128),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2511 113),Z7447,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z324,(R (R Z4116 u62 62) u126 126),Z324,Z324⟩,⟨(R u24 Z1154 24),Z5553,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1885,(R Z6880 u128 128),Z1885,Z1885⟩,⟨(R u113 Z2708 113),Z7564,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4794,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1321 26),(R (R (R Z5781 u62 62) u96 96) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u120 Z2078 120),(R Z7003 u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7733,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z5000 u62 62) u126 126),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1477,Z6300,Z1477,Z1477⟩,⟨(R u107 Z2269 107),Z7194,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3357⟩⟩,⟨⟨⟨Z159,Z3765,Z159,Z159⟩,⟨Z1071,(R (R Z5379 u96 96) u124 124),Z1071,Z1071⟩,⟨(R u16 Z1644 16),Z6742,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2528 49),Z7474,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z349,(R Z4516 u96 96),Z349,Z349⟩,⟨Z1193,(R Z5666 u96 96),Z1193,Z1193⟩,⟨Z1956,(R Z6915 u70 70),Z1956,Z1956⟩,⟨(R (R Z2760 u56 56) u62 62),Z7598,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z606,(R Z4849 u96 96),Z606,Z606⟩,⟨Z1389,(R (R Z5821 u62 62) u126 126),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7029 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3063,Z7760,Z3063,Z3063⟩⟩,⟨⟨Z925,(R Z5048 u124 124),Z925,Z925⟩,⟨Z1509,Z6394,Z1509,Z1509⟩,⟨(R u109 Z2315 109),(R Z7247 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,Z5257,Z984,Z984⟩,⟨Z1577,Z6516,Z1577,Z1577⟩,⟨(R u109 Z2360 109),Z7402,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z189,Z3859,Z189,Z189⟩,⟨Z1104,Z5475,Z1104,Z1104⟩,⟨(R u43 Z1789 43),(R Z6817 u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z7519,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4704 u62 62) u126 126),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R u24 Z1226 24) u56 56),Z5720,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2018,(R Z6957 u70 70),Z2018,Z2018⟩,⟨(R u120 Z2821 120),(R Z7626 u128 128),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4887 u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1414 26),Z5970,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2214 43),Z7102,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3232,(R Z7796 u128 128),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,Z5278,Z1003,Z1003⟩,⟨Z1593,Z6586,Z1593,Z1593⟩,⟨(R (R Z2484 u80 80) u128 128),Z7434,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4012 u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5523,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1859,Z6858,Z1859,Z1859⟩,⟨(R Z2653 u56 56),(R Z7545 u128 128),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4774 u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1309 26),(R Z5763 u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2050,(R Z6989 u70 70),Z2050,Z2050⟩,⟨Z2893,(R Z7711 u128 128),Z2893,Z2893⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4935 u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1432,(R Z6062 u70 70),Z1432,Z1432⟩,⟨(R u107 Z2240 107),Z7147,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3290 u56 56) u62 62),(R Z7836 u128 128),(R (R Z3290 u56 56) u62 62),(R (R Z3290 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3713,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1035,(R (R Z5325 u62 62) u126 126),Z1035,Z1035⟩,⟨(R Z1623 u96 96),(R Z6718 u70 70),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2515 113),Z7451,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z332,(R Z4244 u124 124),Z332,Z332⟩,⟨(R u24 Z1158 24),Z5561,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1889,(R Z6890 u70 70),Z1889,Z1889⟩,⟨(R u113 Z2718 113),Z7582,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4806,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1325 26),(R Z5793 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u120 Z2085 120),(R Z7007 u70 70),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7738,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5016 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1490,Z6312,Z1490,Z1490⟩,⟨(R u107 Z2275 107),Z7204,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3375⟩⟩,⟨⟨⟨Z166,Z3793,Z166,Z166⟩,⟨Z1078,Z5385,Z1078,Z1078⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6779,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7482 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z353,(R Z4570 u96 96),Z353,Z353⟩,⟨(R Z1198 u88 88),(R Z5671 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1965,(R Z6936 u70 70),Z1965,Z1965⟩,⟨(R u120 Z2773 120),Z7602,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4859 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1393,(R (R Z5830 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2155,(R (R Z7035 u70 70) u128 128),Z2155,Z2155⟩,⟨Z3072,(R Z7765 u128 128),Z3072,Z3072⟩⟩,⟨⟨(R Z933 u90 90),Z5194,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1515,Z6414,Z1515,Z1515⟩,⟨(R u109 Z2320 109),(R Z7256 u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R Z5265 u124 124),Z989,Z989⟩,⟨Z1581,(R Z6530 u128 128),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7409,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z193,Z3866,Z193,Z193⟩,⟨(R u24 Z1108 24),Z5483,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u107 Z1819 107),Z6840,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z7523,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4728 u124 124),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1258 26),Z5738,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2026,(R Z6962 u70 70),Z2026,Z2026⟩,⟨Z2831,(R Z7632 u128 128),Z2831,Z2831⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4896 u62 62) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1418,Z5992,Z1418,Z1418⟩,⟨(R u107 Z2226 107),Z7128,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3237,(R Z7811 u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1007 24),Z5284,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1611,Z6624,Z1611,Z1611⟩,⟨(R u49 Z2493 49),Z7438,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4042 u62 62) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1146 u70 70),Z5541,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1870,(R Z6868 u128 128),Z1870,Z1870⟩,⟨(R u120 Z2666 120),Z7552,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u78 Z496 78),Z4779,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1313 26),(R Z5769 u96 96),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2058,(R Z6993 u70 70),Z2058,Z2058⟩,⟨(R u113 Z2928 113),(R Z7722 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z784 16),Z4944,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),Z6118,(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2244 43),(R Z7169 u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3322,(R Z7845 u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),(R (R Z5338 u62 62) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z6725 u70 70),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u113 Z2519 113),Z7457,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z4338,Z340,Z340⟩,⟨Z1185,(R Z5578 u124 124),Z1185,Z1185⟩,⟨(R u109 Z1924 109),(R Z6898 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R Z7587 u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4816 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1333 26),Z5802,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u120 Z2091 120),(R Z7014 u70 70),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u43 Z3018 43),Z7746,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5026 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1497,Z6338,Z1497,Z1497⟩,⟨(R u45 Z2300 45),Z7217,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3382⟩⟩,⟨⟨⟨Z175,Z3800,Z175,Z175⟩,⟨Z1091,(R (R Z5410 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1754,Z6787,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z7487 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z357,(R (R (R Z4584 u62 62) u96 96) u126 126),Z357,Z357⟩,⟨(R u24 Z1204 24),Z5682,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1980,(R Z6941 u70 70),Z1980,Z1980⟩,⟨Z2787,Z7608,Z2787,Z2787⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4865 u96 96) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1398,Z5838,Z1398,Z1398⟩,⟨Z2178,Z7068,Z2178,Z2178⟩,⟨Z3077,Z7772,Z3077,Z3077⟩⟩,⟨⟨Z958,Z5203,Z958,Z958⟩,⟨Z1519,Z6430,Z1519,Z1519⟩,⟨(R u109 Z2324 109),Z7270,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,Z5224,Z969,Z969⟩,⟨(R u78 Z1553 78),(R Z6446 u128 128),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2329,(R Z7286 u128 128),Z2329,Z2329⟩⟩,⟨⟨Z180,Z3817,Z180,Z180⟩,⟨(R u24 Z1097 24),Z5426,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1772,Z6801,Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z7495,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4642 u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1213 24),(R (R Z5700 u62 62) u126 126),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z1992 u70 70),(R Z6948 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2812 u56 56),Z7616,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4873 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1407,Z5856,Z1407,Z1407⟩,⟨Z2202,(R Z7081 u128 128),Z2202,Z2202⟩,⟨(R u109 Z3145 109),(R Z7786 u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z995 24),(R Z5270 u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1586,Z6554,Z1586,Z1586⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7415,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3882,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1113,(R (R Z5497 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1838,Z6849,Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z7532,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4743,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,(R Z5753 u96 96),Z1296,Z1296⟩,⟨Z2041,(R Z6969 u70 70),Z2041,Z2041⟩,⟨(R u120 Z2872 120),Z7694,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4927 u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u26 Z1425 26),Z6012,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2232 107),(R Z7136 u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3261 u128 128),(R Z7822 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1019,Z5298,Z1019,Z1019⟩,⟨Z1616,Z6684,Z1616,Z1616⟩,⟨(R u113 Z2508 113),(R Z7443 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z310,Z4092,Z310,Z310⟩,⟨(R u24 Z1151 24),(R Z5546 u96 96),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1881,(R Z6873 u128 128),Z1881,Z1881⟩,⟨(R u49 Z2682 49),(R Z7560 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z4785,Z512,Z512⟩,⟨(R u26 Z1318 26),(R (R (R Z5777 u62 62) u96 96) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2072 u56 56),(R (R Z7000 u70 70) u128 128),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2949,(R Z7729 u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z795 16),(R Z4992 u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1467,(R Z6232 u128 128),Z1467,Z1467⟩,⟨(R u43 Z2249 43),Z7191,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3352,(R Z7851 u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1065,(R Z5363 u96 96),Z1065,Z1065⟩,⟨(R u16 Z1641 16),Z6733,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2525 49),(R Z7467 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z345,Z4402,Z345,Z345⟩,⟨Z1190,(R Z5653 u96 96),Z1190,Z1190⟩,⟨Z1939,(R Z6907 u70 70),Z1939,Z1939⟩,⟨(R Z2757 u56 56),Z7593,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z593,Z4844,Z593,Z593⟩,⟨Z1383,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1383,Z1383⟩,⟨Z2097,(R Z7025 u70 70),Z2097,Z2097⟩,⟨(R u107 Z3045 107),Z7754,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z906,Z5042,Z906,Z906⟩,⟨Z1503,(R Z6348 u128 128),Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z7240,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z5247,Z980,Z980⟩,⟨Z1574,Z6496,Z1574,Z1574⟩,⟨(R u109 Z2356 109),Z7398,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z186,Z3830,Z186,Z186⟩,⟨Z1101,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1101,Z1101⟩,⟨Z1780,Z6812,Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z7500 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4688 u62 62) u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z5712 u96 96),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1996,(R Z6954 u70 70),Z1996,Z1996⟩,⟨(R u120 Z2818 120),Z7623,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4881 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1411,(R (R Z5868 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2206,(R Z7094 u128 128),Z2206,Z2206⟩,⟨(R Z3153 u126 126),(R Z7793 u128 128),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1000 24),(R (R (R Z5275 u62 62) u96 96) u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1590,(R Z6568 u128 128),Z1590,Z1590⟩,⟨Z2456,Z7420,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z239 65),Z3890,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1128,(R (R Z5508 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1853,Z6853,Z1853,Z1853⟩,⟨(R Z2649 u56 56),Z7537,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4768,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1305 u90 90),(R (R Z5758 u96 96) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2047,(R Z6986 u70 70),Z2047,Z2047⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7704 u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4931,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u26 Z1429 26),(R Z6050 u70 70),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2237 107),Z7141,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3271,(R Z7831 u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,Z5306,Z1029,Z1029⟩,⟨(R Z1620 u96 96),(R Z6712 u128 128),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2512 113),Z7448,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z4120,Z328,Z328⟩,⟨(R u24 Z1155 24),Z5554,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1886,(R Z6882 u128 128),Z1886,Z1886⟩,⟨(R u113 Z2712 113),(R Z7566 u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4796 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1322 26),(R Z5782 u96 96),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u120 Z2081 120),(R Z7004 u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7734,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R (R Z5010 u62 62) u126 126),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1487,Z6306,Z1487,Z1487⟩,⟨(R u107 Z2270 107),Z7196,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3359⟩⟩,⟨⟨⟨Z162,Z3767,Z162,Z162⟩,⟨Z1072,(R (R (R Z5380 u62 62) u96 96) u126 126),Z1072,Z1072⟩,⟨(R u24 (R u16 Z1645 16) 24),(R Z6747 u128 128),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R u49 Z2529 49),Z7476,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z350,Z4536,Z350,Z350⟩,⟨Z1194,(R Z5667 u96 96),Z1194,Z1194⟩,⟨Z1959,(R (R Z6916 u70 70) u128 128),Z1959,Z1959⟩,⟨(R u120 Z2763 120),Z7599,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z607,Z4854,Z607,Z607⟩,⟨Z1390,Z5823,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7030 u70 70) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3065,Z7761,Z3065,Z3065⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z5049 u62 62) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1510,(R Z6400 u128 128),Z1510,Z1510⟩,⟨(R u109 Z2316 109),Z7248,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R Z5258 u96 96),Z985,Z985⟩,⟨Z1578,Z6518,Z1578,Z1578⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7405,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z190,Z3860,Z190,Z190⟩,⟨Z1105,Z5476,Z1105,Z1105⟩,⟨(R u43 Z1793 43),Z6833,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2588 49),Z7520,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4706,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R (R u24 Z1227 24) u56 56),(R (R Z5723 u62 62) u126 126),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2020,(R (R Z6958 u70 70) u128 128),Z2020,Z2020⟩,⟨(R u120 Z2822 120),Z7628,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u78 Z716 78),Z4889,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1415 26),Z5972,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2222 43),Z7118,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3234,Z7798,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z5280,Z1004,Z1004⟩,⟨Z1596,(R Z6598 u128 128),Z1596,Z1596⟩,⟨(R (R Z2485 u80 80) u128 128),Z7435,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),Z4020,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1143 u88 88),Z5527,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1864,(R Z6862 u128 128),Z1864,Z1864⟩,⟨(R Z2654 u56 56),Z7547,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4775,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1310 26),(R (R Z5765 u96 96) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2051,(R Z6990 u70 70),Z2051,Z2051⟩,⟨(R u49 Z2902 49),Z7713,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z776,Z4938,Z776,Z776⟩,⟨Z1447,(R Z6066 u70 70),Z1447,Z1447⟩,⟨(R u107 Z2241 107),Z7150,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,(R Z7839 u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),(R Z5330 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u24 Z1627 24),(R Z6721 u70 70),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2516 113),(R Z7452 u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,(R (R Z4246 u62 62) u126 126),Z334,Z334⟩,⟨Z1160,Z5567,Z1160,Z1160⟩,⟨Z1890,(R Z6891 u70 70),Z1890,Z1890⟩,⟨(R u113 Z2719 113),Z7583,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4811 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1326 26),(R (R Z5794 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u120 Z2087 120),(R (R Z7008 u70 70) u128 128),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u43 Z3005 43),Z7739,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5018 u96 96) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1493,Z6320,Z1493,Z1493⟩,⟨(R u107 Z2277 107),Z7213,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3376⟩⟩,⟨⟨⟨Z167,Z3794,Z167,Z167⟩,⟨Z1082,Z5391,Z1082,Z1082⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6782,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),Z7484,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z354,(R Z4572 u96 96),Z354,Z354⟩,⟨(R Z1199 u88 88),Z5675,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1970,(R Z6937 u70 70),Z1970,Z1970⟩,⟨(R u120 Z2776 120),Z7603,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4860 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1394,Z5831,Z1394,Z1394⟩,⟨Z2175,(R (R Z7036 u70 70) u128 128),Z2175,Z2175⟩,⟨Z3073,(R Z7767 u128 128),Z3073,Z3073⟩⟩,⟨⟨(R Z934 u90 90),Z5197,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1516,Z6418,Z1516,Z1516⟩,⟨(R u109 Z2321 109),Z7259,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z990 24),(R (R Z5266 u62 62) u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1582,(R Z6532 u128 128),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7410 u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨(R u24 Z1109 24),(R Z5485 u124 124),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u107 Z1827 107),Z6842,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),Z7525,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4732 u62 62) u126 126),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1260 26),(R Z5744 u124 124),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2029,(R Z6963 u70 70),Z2029,Z2029⟩,⟨Z2833,Z7688,Z2833,Z2833⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4897,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1419,Z5994,Z1419,Z1419⟩,⟨(R u107 Z2227 107),Z7130,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3252,(R Z7814 u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z5285,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1612,(R Z6628 u128 128),Z1612,Z1612⟩,⟨(R u49 Z2495 49),Z7439,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4044 u62 62) u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5542 u96 96),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1875,Z6869,Z1875,Z1875⟩,⟨(R u120 Z2667 120),Z7554,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4781 u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1314 26),(R (R Z5771 u96 96) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2060,(R Z6995 u70 70),Z2060,Z2060⟩,⟨(R u113 Z2934 113),Z7724,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z785 16),Z4947,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R Z1463 u90 90) u124 124),Z6162,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2245 43),Z7170,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3324,Z7846,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1041 u88 88),(R Z5353 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u24 Z1634 24),(R Z6726 u70 70),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨(R u113 Z2521 113),Z7459,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,(R (R Z4362 u62 62) u126 126),Z341,Z341⟩,⟨Z1186,(R (R Z5579 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u109 Z1925 109),(R (R Z6900 u70 70) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,Z7588,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z558 107),Z4818,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,(R (R Z5805 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u120 Z2092 120),(R (R Z7015 u70 70) u128 128),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3037 107),(R Z7747 u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5027 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1498,Z6340,Z1498,Z1498⟩,⟨(R u45 Z2301 45),Z7223,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3463⟩⟩,⟨⟨⟨Z176,Z3810,Z176,Z176⟩,⟨Z1093,Z5411,Z1093,Z1093⟩,⟨Z1755,Z6788,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z7488 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4588 u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1206 24),(R (R Z5685 u62 62) u126 126),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1981,(R Z6942 u70 70),Z1981,Z1981⟩,⟨Z2807,Z7610,Z2807,Z2807⟩⟩,⟨⟨Z618,(R (R (R Z4866 u62 62) u96 96) u126 126),Z618,Z618⟩,⟨Z1399,(R Z5844 u124 124),Z1399,Z1399⟩,⟨Z2196,Z7069,Z2196,Z2196⟩,⟨Z3078,(R Z7775 u128 128),Z3078,Z3078⟩⟩,⟨⟨Z959,(R (R Z5206 u62 62) u126 126),Z959,Z959⟩,⟨(R u26 Z1520 26),Z6434,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2325 109),(R Z7271 u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29671 ok29671)
