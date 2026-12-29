import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s25101 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17065021599784) (lf 3589) (lf 3589)) (node (lf 8104935117636742) (lf 8949360573836332) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5911824443228325896) (lf 16236615327756) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62509264) (lf 8316454993688626) (lf 62509264) (lf 62509264))) (node (node (lf 27017945737) (lf 6765864145661968) (lf 27017945737) (lf 27017945737)) (node (lf 14645746189) (lf 17483234322508) (lf 14645746189) (lf 14645746189)) (node (lf 124627) (lf 6907839122527252) (lf 124627) (lf 124627)) (lf 201607)) (node (node (lf 9575653213214728) (lf 8948670694709272) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 10844766130423828) (lf 28364529706) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 15285306889370) (lf 27959271480) (lf 15285306889370) (lf 15285306889370)) (lf 198981)) (node (node (lf 79387) (lf 34124382236) (lf 79387) (lf 79387)) (node (lf 99007) (lf 6909074462504968) (lf 99007) (lf 99007)) (node (lf 119401) (lf 12941557522470) (lf 119401) (lf 119401)) (lf 219519))) (node (node (node (lf 6836920372497540) (lf 17480964701228) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14107824677) (lf 17065547186220) (lf 14107824677) (lf 14107824677)) (node (lf 8177645701663880) (lf 7331424906542092) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33353271) (lf 7331431348993084) (lf 33353271) (lf 33353271))) (node (node (lf 53287563) (lf 11564224630800) (lf 53287563) (lf 53287563)) (node (lf 62740135) (lf 29966233608) (lf 62740135) (lf 62740135)) (node (lf 36375) (lf 13076581085204) (lf 36375) (lf 36375)) (lf 211217)) (node (node (lf 14315164080264) (lf 8951419473799192) (lf 14315164080264) (lf 14315164080264)) (node (lf 16929599868054) (lf 29979867184) (lf 16929599868054) (lf 16929599868054)) (node (lf 25473617) (lf 7329778860313636) (lf 25473617) (lf 25473617)) (lf 221519)) (node (node (lf 10069194215795726) (lf 7472302250819614) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 34275683999) (lf 10189285632012) (lf 34275683999) (lf 34275683999)) (node (lf 65393321) (lf 8601364335746086) (lf 65393321) (lf 65393321)) (lf 17068640497680))) (node (node (node (lf 43326085) (lf 26222837824) (lf 43326085) (lf 43326085)) (node (lf 20484320936970) (lf 8951423500331062) (lf 20484320936970) (lf 20484320936970)) (node (lf 14919441935) (lf 6909075267811342) (lf 14919441935) (lf 14919441935)) (lf 6777679273082794040)) (node (node (lf 11839114384516) (lf 13763242659856) (lf 11839114384516) (lf 11839114384516)) (node (lf 8737018385) (lf 15349712975884) (lf 8737018385) (lf 8737018385)) (node (lf 126615) (lf 13491071125540) (lf 126615) (lf 126615)) (lf 217375)) (node (node (lf 28494080644) (lf 17477328719900) (lf 28494080644) (lf 28494080644)) (node (lf 31748649) (lf 6624438387743752) (lf 31748649) (lf 31748649)) (node (lf 100003) (lf 14315683864612) (lf 100003) (lf 100003)) (lf 217441)) (node (node (lf 25812090008) (lf 6767241756432424) (lf 25812090008) (lf 25812090008)) (node (lf 50691232) (lf 13490529011724) (lf 50691232) (lf 50691232)) (node (lf 12814616116631596) (lf 7331291494119466) (lf 12814616116631596) (lf 12814616116631596)) (lf 26222821404))) (node (node (node (lf 5509489161) (lf 34142485580) (lf 5509489161) (lf 5509489161)) (node (lf 14642600491) (lf 14182007217216) (lf 14642600491) (lf 14642600491)) (node (lf 10892384785) (lf 16239310198804) (lf 10892384785) (lf 10892384785)) (lf 61978812)) (node (node (lf 41754247) (lf 13214557419544) (lf 41754247) (lf 41754247)) (node (lf 16016917) (lf 31733923948) (lf 16016917) (lf 16016917)) (node (lf 56988313) (lf 23932724272) (lf 56988313) (lf 56988313)) (lf 201009)) (node (node (lf 9855475836790792) (lf 14594320924700) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 25279681690) (lf 11425699351560) (lf 25279681690) (lf 25279681690)) (node (lf 62245541) (lf 15964957601828) (lf 62245541) (lf 62245541)) (lf 209261)) (node (node (lf 11842341913732) (lf 13216713310248) (lf 11842341913732) (lf 11842341913732)) (node (lf 14595424355460) (lf 8596275604768780) (lf 14595424355460) (lf 14595424355460)) (node (lf 62772943) (lf 31972683824) (lf 62772943) (lf 62772943)) (lf 13426109218846)))) (node (node (node (node (lf 69253) (lf 13424770706476) (lf 69253) (lf 69253)) (node (lf 5513169417) (lf 7472304129867820) (lf 5513169417) (lf 5513169417)) (node (lf 31327621831) (lf 8597237677450252) (lf 31327621831) (lf 31327621831)) (node (lf 64875251) (lf 8600953629495346) (lf 64875251) (lf 64875251))) (node (node (lf 7047339141565572) (lf 13213483677712) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 25412589197) (lf 14596203128910) (lf 25412589197) (lf 25412589197)) (node (lf 6128983214411523140) (lf 19878928404) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 208131)) (node (node (lf 21647138441) (lf 8949357889481752) (lf 21647138441) (lf 21647138441)) (node (lf 8470687271) (lf 14525087119402) (lf 8470687271) (lf 8470687271)) (node (lf 25475613) (lf 13081975487548) (lf 25475613) (lf 25475613)) (lf 209221)) (node (node (lf 41760403) (lf 11566103679006) (lf 41760403) (lf 41760403)) (node (lf 34276212407) (lf 8386818101245960) (lf 34276212407) (lf 34276212407)) (node (lf 6489412817325690920) (lf 6697285060158502) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 13421542128656))) (node (node (node (lf 9703941) (lf 24470405174) (lf 9703941) (lf 9703941)) (node (lf 14105727497) (lf 13218587115574) (lf 14105727497) (lf 14105727497)) (node (lf 61710027) (lf 11703823127566) (lf 61710027) (lf 61710027)) (node (lf 65400503) (lf 8317006091683900) (lf 65400503) (lf 65400503))) (node (node (lf 72205) (lf 11839102539792) (lf 72205) (lf 72205)) (node (lf 50155151) (lf 15344344246284) (lf 50155151) (lf 50155151)) (node (lf 114393) (lf 16787446984724) (lf 114393) (lf 114393)) (lf 213273)) (node (node (lf 7400970914441363) (lf 11566088993820) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 14970393) (lf 15349991373874) (lf 14970393) (lf 14970393)) (node (lf 54887) (lf 6274522567693348) (lf 54887) (lf 54887)) (lf 217429)) (node (node (lf 21650812559) (lf 7472852006637598) (lf 21650812559) (lf 21650812559)) (node (lf 8740698673) (lf 6695219986180108) (lf 8740698673) (lf 8740698673)) (node (lf 29153899) (lf 13079533871146) (lf 29153899) (lf 29153899)) (lf 13421544225816))) (node (node (node (lf 51726981) (lf 17480969944128) (lf 51726981) (lf 51726981)) (node (lf 88747) (lf 13769685110848) (lf 88747) (lf 88747)) (node (lf 6020685853485730830) (lf 8386818906552334) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 33484826856)) (node (node (lf 23122482308) (lf 8950593766330384) (lf 23122482308) (lf 23122482308)) (node (lf 20899323729936) (lf 14522665423892) (lf 20899323729936) (lf 20899323729936)) (node (lf 23374409) (lf 11704633152550) (lf 23374409) (lf 23374409)) (lf 199973)) (node (node (lf 14433815) (lf 17477865592860) (lf 14433815) (lf 14433815)) (node (lf 16257413657) (lf 10188750858248) (lf 16257413657) (lf 16257413657)) (node (lf 27576901) (lf 12254093272100) (lf 27576901) (lf 27576901)) (lf 200035)) (node (node (lf 20003) (lf 7470929203451944) (lf 20003) (lf 20003)) (node (lf 101059) (lf 16376747056140) (lf 101059) (lf 101059)) (node (lf 121579) (lf 8601227433662506) (lf 121579) (lf 121579)) (lf 28496930844))) (node (node (node (lf 4757210232804084740) (lf 17482447125582) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8199099917) (lf 8740318608402496) (lf 8199099917) (lf 8199099917)) (node (lf 13040392777) (lf 6274108103346196) (lf 13040392777) (lf 13040392777)) (lf 33349183)) (node (node (lf 2285640201) (lf 6414433812757528) (lf 2285640201) (lf 2285640201)) (node (lf 30696981) (lf 29973569572) (lf 30696981) (lf 30696981)) (node (lf 47643) (lf 26348652592) (lf 47643) (lf 47643)) (lf 219445)) (node (node (lf 9857679021582344) (lf 26868748316) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 17070621) (lf 11700577260552) (lf 17070621) (lf 17070621)) (node (lf 118375) (lf 7331290688813092) (lf 118375) (lf 118375)) (lf 209263)) (node (node (lf 15691169481860) (lf 8950596987555880) (lf 15691169481860) (lf 15691169481860)) (node (lf 20746823) (lf 11701116228620) (lf 20746823) (lf 20746823)) (node (lf 122599) (lf 14318905096240) (lf 122599) (lf 122599)) (lf 14590448019486)))) (node (node (node (node (lf 99973) (lf 13770112929836) (lf 99973) (lf 99973)) (node (lf 14105727527) (lf 8950597524426796) (lf 14105727527) (lf 14105727527)) (node (lf 31325522569) (lf 16374054809612) (lf 31325522569) (lf 31325522569)) (node (lf 31779413) (lf 15968178829368) (lf 31779413) (lf 31779413))) (node (node (lf 7048439728771716) (lf 17061789054992) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 31859235469) (lf 8953900622737486) (lf 31859235469) (lf 31859235469)) (node (lf 32939281045) (lf 16237689069588) (lf 32939281045) (lf 32939281045)) (lf 201993)) (node (node (lf 28089588361) (lf 7472301445513240) (lf 28089588361) (lf 28089588361)) (node (lf 5588619561984085014) (lf 15971283161130) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 113365) (lf 16243071440956) (lf 113365) (lf 113365)) (lf 216393)) (node (node (lf 79499) (lf 8737565265909790) (lf 79499) (lf 79499)) (node (lf 97975) (lf 8317823746088968) (lf 97975) (lf 97975)) (node (lf 61198025) (lf 15965226037286) (lf 61198025) (lf 61198025)) (lf 13216054804496))) (node (node (node (lf 9710085) (lf 17480967322678) (lf 9710085) (lf 9710085)) (node (lf 31317118601) (lf 8738942876680246) (lf 31317118601) (lf 31317118601)) (node (lf 14651005509) (lf 6274107298039822) (lf 14651005509) (lf 14651005509)) (node (lf 66973367) (lf 8390123615475772) (lf 66973367) (lf 66973367))) (node (node (lf 10346576397) (lf 8949356815739920) (lf 10346576397) (lf 10346576397)) (node (lf 25546017934) (lf 15346491738124) (lf 25546017934) (lf 25546017934)) (node (lf 108231) (lf 8598063384919060) (lf 108231) (lf 108231)) (lf 212253)) (node (node (lf 22295061) (lf 14589757504540) (lf 22295061) (lf 22295061)) (node (lf 16257413687) (lf 29980392504) (lf 16257413687) (lf 16257413687)) (node (lf 124645) (lf 7330053738222628) (lf 124645) (lf 124645)) (lf 214359)) (node (node (lf 7824008820896910) (lf 17475986561054) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17071665) (lf 8595176093132812) (lf 17071665) (lf 17071665)) (node (lf 62248651) (lf 16790399770666) (lf 62248651) (lf 62248651)) (lf 26212341784))) (node (node (node (lf 10231303) (lf 26894712904) (lf 10231303) (lf 10231303)) (node (lf 61692587) (lf 8739493974675520) (lf 61692587) (lf 61692587)) (node (lf 8389164252632262) (lf 21513658388) (lf 8389164252632262) (lf 8389164252632262)) (lf 33484296408)) (node (node (lf 21378702987) (lf 17474107512848) (lf 21378702987) (lf 21378702987)) (node (lf 48064147) (lf 15349715073044) (lf 48064147) (lf 48064147)) (node (lf 31769177) (lf 15965240741926) (lf 31769177) (lf 31769177)) (lf 197927)) (node (node (lf 48050839) (lf 14180660309020) (lf 48050839) (lf 48050839)) (node (lf 49637035) (lf 21510516744) (lf 49637035) (lf 49637035)) (node (lf 30722629) (lf 7330603494040612) (lf 30722629) (lf 30722629)) (lf 202089)) (node (node (lf 85667) (lf 6767928951204904) (lf 85667) (lf 85667)) (node (lf 11428729413) (lf 6274107029604364) (lf 11428729413) (lf 11428729413)) (node (lf 62245549) (lf 16241715602480) (lf 62245549) (lf 62245549)) (lf 33328787484))) (node (node (node (lf 4758337233298133508) (lf 17483252431956) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 6588484109) (lf 26868750408) (lf 6588484109) (lf 6588484109)) (node (lf 54894281) (lf 6907426805663764) (lf 54894281) (lf 54894281)) (lf 34288024766)) (node (node (lf 10876100105) (lf 6415121007530008) (lf 10876100105) (lf 10876100105)) (node (lf 14961173) (lf 14525085546532) (lf 14961173) (lf 14961173)) (node (lf 63003) (lf 32791128112) (lf 63003) (lf 63003)) (lf 209815)) (node (node (lf 21649238665) (lf 25204764) (lf 21649238665) (lf 21649238665)) (node (lf 99005) (lf 14311925768200) (lf 99005) (lf 99005)) (node (lf 27037223) (lf 8597928093448228) (lf 27037223) (lf 27037223)) (lf 213369)) (node (node (lf 10351220159693830) (lf 14591102855208) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 60661447) (lf 8596687921632268) (lf 60661447) (lf 60661447)) (node (lf 66969323) (lf 16243326221360) (lf 66969323) (lf 66969323)) (lf 17068644167710)))) (node (node (node (node (lf 75403) (lf 23128227884) (lf 75403) (lf 75403)) (node (lf 7663276581) (lf 14179322862636) (lf 7663276581) (lf 7663276581)) (node (lf 8177645701663940) (lf 7331287467587596) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65399509) (lf 16243326221368) (lf 65399509) (lf 65399509))) (node (node (lf 11279883) (lf 6063276210278416) (lf 11279883) (lf 11279883)) (node (lf 16243074880652) (lf 17488066179168) (lf 16243074880652) (lf 16243074880652)) (node (lf 8600133718083732) (lf 6697282644239380) (lf 8600133718083732) (lf 8600133718083732)) (lf 199949)) (node (node (lf 7329364009621640) (lf 8950594840072216) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 33201942183) (lf 29977240624) (lf 33201942183) (lf 33201942183)) (node (lf 48671) (lf 6274247689784356) (lf 48671) (lf 48671)) (lf 216397)) (node (node (lf 9998691925767180) (lf 8738252460682270) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 130751) (lf 6624438924614668) (lf 130751) (lf 130751)) (node (lf 61197001) (lf 8175715893671974) (lf 61197001) (lf 61197001)) (lf 14590444349456))) (node (node (node (lf 39129733) (lf 14182435036224) (lf 39129733) (lf 39129733)) (node (lf 15965644998792) (lf 24452831286) (lf 15965644998792) (lf 15965644998792)) (node (lf 5984022775292528652) (lf 12938336296974) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 31779433)) (node (node (lf 4830535840238408708) (lf 7472300371771408) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31993711758) (lf 29967278092) (lf 31993711758) (lf 31993711758)) (node (lf 126687) (lf 22053675044) (lf 126687) (lf 126687)) (lf 220445)) (node (node (lf 20440228996) (lf 12529507520540) (lf 20440228996) (lf 20440228996)) (node (lf 17068585) (lf 31733897272) (lf 17068585) (lf 17068585)) (node (lf 118467) (lf 12254091698212) (lf 118467) (lf 118467)) (lf 207763)) (node (node (lf 25946308249) (lf 17063668138014) (lf 25946308249) (lf 25946308249)) (node (lf 17068593) (lf 12253578421260) (lf 17068593) (lf 17068593)) (node (lf 61707947) (lf 12942094397482) (lf 61707947) (lf 61707947)) (lf 17480959458328))) (node (node (node (lf 43851399) (lf 28505319500) (lf 43851399) (lf 43851399)) (node (lf 88621) (lf 25795008576) (lf 88621) (lf 88621)) (node (lf 8389164117101710) (lf 13078214245396) (lf 8389164117101710) (lf 8389164117101710)) (lf 62241469)) (node (node (lf 41755279) (lf 8951418400057360) (lf 41755279) (lf 41755279)) (node (lf 14968357) (lf 58540080) (lf 14968357) (lf 14968357)) (node (lf 56994505) (lf 13491876431914) (lf 56994505) (lf 56994505)) (lf 197931)) (node (node (lf 48049799) (lf 17479207775260) (lf 48049799) (lf 48049799)) (node (lf 50157211) (lf 11288260397064) (lf 50157211) (lf 50157211)) (node (lf 61196997) (lf 8597240898675748) (lf 61196997) (lf 61196997)) (lf 200045)) (node (node (lf 11817509) (lf 7050091124785192) (lf 11817509) (lf 11817509)) (node (lf 5840189336935760900) (lf 7329638200133644) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 25166254492750) (lf 25517649968) (lf 25166254492750) (lf 25166254492750)) (lf 13423424854046))) (node (node (node (lf 20573393541) (lf 34142485600) (lf 20573393541) (lf 20573393541)) (node (lf 14642600461) (lf 17481623715912) (lf 14642600461) (lf 14642600461)) (node (lf 28105609360) (lf 6696458010512404) (lf 28105609360) (lf 28105609360)) (lf 33342017)) (node (node (lf 10884489741) (lf 6415395885439000) (lf 10884489741) (lf 10884489741)) (node (lf 30702117) (lf 15972892200996) (lf 30702117) (lf 30702117)) (node (lf 113307) (lf 16241729263666) (lf 113307) (lf 113307)) (lf 217409)) (node (node (lf 14864921996436) (lf 17482429013020) (lf 14864921996436) (lf 14864921996436)) (node (lf 8740695583) (lf 8597237140579336) (lf 8740695583) (lf 8740695583)) (node (lf 62770855) (lf 8601226628356132) (lf 62770855) (lf 62770855)) (lf 201607)) (node (node (lf 31052354215) (lf 8953895522463784) (lf 31052354215) (lf 31052354215)) (node (lf 14114132549) (lf 13075507339276) (lf 14114132549) (lf 14114132549)) (node (lf 62771921) (lf 13080607617074) (lf 62771921) (lf 62771921)) (lf 13423427475496))))) (node (node (node (node (node (lf 5637) (lf 17068646789160) (lf 5637) (lf 5637)) (node (lf 86569) (lf 7050091661656108) (lf 86569) (lf 86569)) (node (lf 5912387942937561096) (lf 16786373238796) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 61984976) (lf 8597929972496434) (lf 61984976) (lf 61984976))) (node (node (lf 27022140041) (lf 8947295231422480) (lf 27022140041) (lf 27022140041)) (node (lf 25412589221) (lf 33317503052) (lf 25412589221) (lf 25412589221)) (node (lf 108179) (lf 8315214016566292) (lf 108179) (lf 108179)) (lf 203659)) (node (node (lf 19499129481) (lf 6767926803721240) (lf 19499129481) (lf 19499129481)) (node (lf 93751) (lf 29975142442) (lf 93751) (lf 93751)) (node (lf 113245) (lf 31180509240) (lf 113245) (lf 113245)) (lf 200005)) (node (node (lf 8141339) (lf 17488066179100) (lf 8141339) (lf 8141339)) (node (lf 50691743) (lf 7331286930716680) (lf 50691743) (lf 50691743)) (node (lf 16267907625) (lf 14315952300070) (lf 16267907625) (lf 16267907625)) (lf 205185))) (node (node (node (lf 68101) (lf 13218609922102) (lf 68101) (lf 68101)) (node (lf 14103628297) (lf 17477865619500) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701662856) (lf 8316587332369420) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65400563) (lf 8386962519522364) (lf 65400563) (lf 65400563))) (node (node (lf 44899979) (lf 8737288508952592) (lf 44899979) (lf 44899979)) (node (lf 50157199) (lf 14527762571272) (lf 50157199) (lf 50157199)) (node (lf 60951) (lf 13488899518484) (lf 60951) (lf 60951)) (lf 216337)) (node (node (lf 39660179) (lf 17062862831640) (lf 39660179) (lf 39660179)) (node (lf 16930540702870) (lf 31197024304) (lf 16930540702870) (lf 16930540702870)) (node (lf 12391577405141072) (lf 8174203796737060) (lf 12391577405141072) (lf 12391577405141072)) (lf 211285)) (node (node (lf 10069198377858070) (lf 13215371132958) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 66944671) (lf 6273007517968396) (lf 66944671) (lf 66944671)) (node (lf 61182633) (lf 12254897004586) (lf 61182633) (lf 61182633)) (lf 17476662393872))) (node (node (node (lf 51714693) (lf 17068242825280) (lf 51714693) (lf 51714693)) (node (lf 20492642702882) (lf 17066889363510) (lf 20492642702882) (lf 20492642702882)) (node (lf 6020685853485732934) (lf 7331287736023054) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 33485089513)) (node (node (lf 19364385924) (lf 7472850127589392) (lf 19364385924) (lf 19364385924)) (node (lf 10700453749739536) (lf 16246153205772) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 8670640303869078) (lf 15964972306468) (lf 8670640303869078) (lf 8670640303869078)) (lf 218399)) (node (node (lf 77335) (lf 13217241782300) (lf 77335) (lf 77335)) (node (lf 31748633) (lf 11015016163336) (lf 31748633) (lf 31748633)) (node (lf 8530729332999330) (lf 15964957597732) (lf 8530729332999330) (lf 8530729332999330)) (lf 218465)) (node (node (lf 25812090000) (lf 7048716735240232) (lf 25812090000) (lf 25812090000)) (node (lf 50690208) (lf 14315162738700) (lf 50690208) (lf 50690208)) (node (lf 25028547090476) (lf 8175716430542890) (lf 25028547090476) (lf 25028547090476)) (lf 26894700572))) (node (node (node (lf 9804456457) (lf 14596229081166) (lf 9804456457) (lf 9804456457)) (node (lf 8199099941) (lf 8739906291539008) (lf 8199099941) (lf 8199099941)) (node (lf 13040393801) (lf 16789066016788) (lf 13040393801) (lf 13040393801)) (lf 130687)) (node (node (lf 54345359) (lf 20426274840) (lf 54345359) (lf 54345359)) (node (lf 30702131) (lf 14522669618212) (lf 30702131) (lf 30702131)) (node (lf 65385113) (lf 41971760) (lf 65385113) (lf 65385113)) (lf 203057)) (node (node (lf 9857674860046344) (lf 25795002396) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25548117146) (lf 6626087655197704) (lf 25548117146) (lf 25548117146)) (node (lf 64342725) (lf 16239836557348) (lf 64342725) (lf 64342725)) (lf 197999)) (node (node (lf 15691170269858) (lf 8738940997632040) (lf 15691170269858) (lf 15691170269858)) (node (lf 15694935983236) (lf 6626088192068620) (lf 15694935983236) (lf 15694935983236)) (node (lf 122603) (lf 32779563056) (lf 122603) (lf 122603)) (lf 13770109259806)))) (node (node (node (node (lf 71301) (lf 13217267744812) (lf 71301) (lf 71301)) (node (lf 14103629349) (lf 13217250181164) (lf 14103629349) (lf 14103629349)) (node (lf 31325523593) (lf 12938067865612) (lf 31325523593) (lf 31325523593)) (node (lf 64349875) (lf 8601228507404338) (lf 64349875) (lf 64349875))) (node (node (lf 7048438653193348) (lf 19347290128) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 25412586125) (lf 8951426721556558) (lf 25412586125) (lf 25412586125)) (node (lf 6128138514200037396) (lf 12939141603348) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 209815)) (node (node (lf 28089589385) (lf 7050088977301528) (lf 28089589385) (lf 28089589385)) (node (lf 8470160935) (lf 15349720840234) (lf 8470160935) (lf 8470160935)) (node (lf 24422989) (lf 13494292351036) (lf 24422989) (lf 24422989)) (lf 209223)) (node (node (lf 41760395) (lf 8948396622106654) (lf 41760395) (lf 41760395)) (node (lf 50691743) (lf 7331424369671176) (lf 50691743) (lf 50691743)) (node (lf 12674634408824872) (lf 8386134933005350) (lf 12674634408824872) (lf 12674634408824872)) (lf 13422884311056))) (node (node (node (lf 18092549) (lf 26220216374) (lf 18092549) (lf 18092549)) (node (lf 14107824649) (lf 7261199237939254) (lf 14107824649) (lf 14107824649)) (node (lf 54367883) (lf 21512085518) (lf 54367883) (lf 54367883)) (node (lf 66973427) (lf 8387374836385852) (lf 66973427) (lf 66973427))) (node (node (lf 6047408653) (lf 8737563386861584) (lf 6047408653) (lf 6047408653)) (node (lf 62750375) (lf 11288806443020) (lf 62750375) (lf 62750375)) (node (lf 111303) (lf 6909076073117716) (lf 111303) (lf 111303)) (lf 214297)) (node (node (lf 76309) (lf 13215362726940) (lf 76309) (lf 76309)) (node (lf 31748663) (lf 16247773780018) (lf 31748663) (lf 31748663)) (node (lf 6381115388755739682) (lf 11704337454116) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 218453)) (node (node (lf 25677872783) (lf 13765126950942) (lf 25677872783) (lf 25677872783)) (node (lf 17071677) (lf 6906326220285964) (lf 17071677) (lf 17071677)) (node (lf 28628523) (lf 14316489170986) (lf 28628523) (lf 28628523)) (lf 13216056901656))) (node (node (node (lf 6907426824589445) (lf 26894702664) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 45438603) (lf 7261750335934528) (lf 45438603) (lf 45438603)) (node (lf 32132931275) (lf 11291507836948) (lf 32132931275) (lf 32132931275)) (lf 33484826840)) (node (node (lf 23123270276) (lf 14587878479888) (lf 23123270276) (lf 23123270276)) (node (lf 20899323727888) (lf 29969375252) (lf 20899323727888) (lf 20899323727888)) (node (lf 31765077) (lf 22322110502) (lf 31765077) (lf 31765077)) (lf 202021)) (node (node (lf 40185491) (lf 13218583964700) (lf 40185491) (lf 40185491)) (node (lf 16255308313) (lf 7328538151626760) (lf 16255308313) (lf 16255308313)) (node (lf 30726757) (lf 6626916047021092) (lf 30726757) (lf 30726757)) (lf 207203)) (node (node (lf 22051) (lf 11842323765288) (lf 22051) (lf 22051)) (node (lf 102083) (lf 16789063919628) (lf 102083) (lf 102083)) (node (lf 62248621) (lf 23905461296) (lf 62248621) (lf 62248621)) (lf 28505319452))) (node (node (node (lf 4758337232222555140) (lf 28496937044) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14645746219) (lf 8951424842508352) (lf 14645746219) (lf 14645746219)) (node (lf 10891858449) (lf 11289873106964) (lf 10891858449) (lf 10891858449)) (lf 6885977045520137278)) (node (node (lf 6581132813) (lf 10878103600152) (lf 6581132813) (lf 6581132813)) (node (lf 16020005) (lf 14523743364132) (lf 16020005) (lf 16020005)) (node (lf 63059) (lf 27959271472) (lf 63059) (lf 63059)) (lf 220469)) (node (node (lf 21649239701) (lf 17069305270300) (lf 21649239701) (lf 21649239701)) (node (lf 8740166173) (lf 6626362533106696) (lf 8740166173) (lf 8740166173)) (node (lf 29151847) (lf 8175715625236516) (lf 29151847) (lf 29151847)) (lf 218023)) (node (node (lf 85543) (lf 22573783080) (lf 85543) (lf 85543)) (node (lf 5876288089845695494) (lf 6626363069977612) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 66969295) (lf 15968178829360) (lf 66969295) (lf 66969295)) (lf 14594742986782)))) (node (node (node (node (lf 71303) (lf 26217584684) (lf 71303) (lf 71303)) (node (lf 7661178377) (lf 23110653996) (lf 7661178377) (lf 7661178377)) (node (lf 31329723081) (lf 16786373242892) (lf 31329723081) (lf 31329723081)) (node (lf 65399539) (lf 16243057784888) (lf 65399539) (lf 65399539))) (node (node (lf 71179) (lf 17474107488272) (lf 71179) (lf 71179)) (node (lf 12942525941900) (lf 17070915895380) (lf 12942525941900) (lf 12942525941900)) (node (lf 8600134121530564) (lf 16787446980628) (lf 8600134121530564) (lf 8600134121530564)) (lf 206089)) (node (node (lf 28093784717) (lf 13214565826584) (lf 28093784717) (lf 28093784717)) (node (lf 24608853655) (lf 16246161070122) (lf 24608853655) (lf 24608853655)) (node (lf 49759) (lf 16795511613520) (lf 49759) (lf 49759)) (lf 211277)) (node (node (lf 9996488740972556) (lf 8948671500015646) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 50163359) (lf 8388192490790920) (lf 50163359) (lf 50163359)) (node (lf 61197993) (lf 6697972254930982) (lf 61197993) (lf 61197993)) (lf 13426105548816))) (node (node (node (lf 18098693) (lf 13770118172736) (lf 18098693) (lf 18098693)) (node (lf 31317117577) (lf 8950049110786102) (lf 31317117577) (lf 31317117577)) (node (lf 10891856397) (lf 6625951021549582) (lf 10891856397) (lf 10891856397)) (lf 64868023)) (node (node (lf 4829408839209325572) (lf 7050087903559696) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31993713830) (lf 14522663326732) (lf 31993713830) (lf 31993713830)) (node (lf 126675) (lf 8601224480872468) (lf 126675) (lf 126675)) (lf 215325)) (node (node (lf 22297109) (lf 21231582236) (lf 22297109) (lf 22297109)) (node (lf 7664849433) (lf 29981968440) (lf 7664849433) (lf 7664849433)) (node (lf 117443) (lf 8174478674646052) (lf 117443) (lf 117443)) (lf 221527)) (node (node (lf 7824008820894862) (lf 7473264323501086) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8740172337) (lf 11291505739788) (lf 8740172337) (lf 8740172337)) (node (lf 62248619) (lf 12254898578474) (lf 62248619) (lf 62248619)) (lf 14182424550424))) (node (node (node (lf 18632199) (lf 17069324955720) (lf 18632199) (lf 18632199)) (node (lf 87691) (lf 8950600208781376) (lf 87691) (lf 87691)) (node (lf 7825252091006094) (lf 12253580518420) (lf 7825252091006094) (lf 7825252091006094)) (lf 64346845)) (node (node (lf 38084235) (lf 7473262444452880) (lf 38084235) (lf 38084235)) (node (lf 63794867) (lf 16247765915668) (lf 63794867) (lf 63794867)) (node (lf 25473561) (lf 22858981418) (lf 25473561) (lf 25473561)) (lf 200999)) (node (node (lf 41758355) (lf 14592978742300) (lf 41758355) (lf 41758355)) (node (lf 49637019) (lf 12940772145160) (lf 49637019) (lf 49637019)) (node (lf 26511909) (lf 8175028430464036) (lf 26511909) (lf 26511909)) (lf 207209)) (node (node (lf 87715) (lf 12529513294888) (lf 87715) (lf 87715)) (node (lf 11428727301) (lf 11288799365132) (lf 11428727301) (lf 11428727301)) (node (lf 122479) (lf 16379155080240) (lf 122479) (lf 122479)) (lf 33337176092))) (node (node (node (lf 20573393543) (lf 33328787552) (lf 20573393543) (lf 20573393543)) (node (lf 14642600485) (lf 17481623705672) (lf 14642600485) (lf 14642600485)) (node (lf 28105872017) (lf 8174064210298900) (lf 28105872017) (lf 28105872017)) (lf 17556546632894)) (node (node (lf 10884489743) (lf 6766964731039768) (lf 10884489743) (lf 10884489743)) (node (lf 30700069) (lf 15349719267364) (lf 30700069) (lf 30700069)) (node (lf 6237280849675981850) (lf 23932727346) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 211265)) (node (node (lf 29167530645) (lf 33317492764) (lf 29167530645) (lf 29167530645)) (node (lf 96941) (lf 15961199501320) (lf 96941) (lf 96941)) (node (lf 62771943) (lf 6909215659555876) (lf 62771943) (lf 62771943)) (lf 214393)) (node (node (lf 48059047) (lf 8951421621282856) (lf 48059047) (lf 48059047)) (node (lf 8106588688450694) (lf 12250870472716) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 66969295) (lf 16793084132400) (lf 66969295) (lf 66969295)) (lf 17476666063902)))) (node (node (node (node (lf 99979) (lf 26217594924) (lf 99979) (lf 99979)) (node (lf 6587435529) (lf 8951009841290284) (lf 6587435529) (lf 6587435529)) (node (lf 7614145052117128) (lf 8175712404011020) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64342741) (lf 16793084132408) (lf 64342741) (lf 64342741))) (node (node (lf 37558923) (lf 6766963657297936) (lf 37558923) (lf 37558923)) (node (lf 16243074877580) (lf 15346490689544) (lf 16243074877580) (lf 16243074877580)) (node (lf 45639) (lf 8315763772384276) (lf 45639) (lf 45639)) (lf 203021)) (node (node (lf 14313150027912) (lf 17475181254680) (lf 14313150027912) (lf 14313150027912)) (node (lf 13081309170838) (lf 55341104) (lf 13081309170838) (lf 13081309170838)) (node (lf 114383) (lf 11429459545124) (lf 114383) (lf 114383)) (lf 221517)) (node (node (lf 5119330265992800268) (lf 8949358694788126) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 66944671) (lf 11015017211916) (lf 66944671) (lf 66944671)) (node (lf 61196969) (lf 8316453383075878) (lf 61196969) (lf 61196969)) (lf 14594739316752))) (node (node (node (lf 43324037) (lf 14594341644352) (lf 43324037) (lf 43324037)) (node (lf 31182900360) (lf 17479207786550) (lf 31182900360) (lf 31182900360)) (node (lf 5984586550283113484) (lf 8597237945885710) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 31779385)) (node (node (lf 4830535840239196676) (lf 13213492084752) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 8737020457) (lf 28356669452) (lf 8737020457) (lf 8737020457)) (node (lf 114327) (lf 12254120535076) (lf 114327) (lf 114327)) (lf 210207)) (node (node (lf 14588969297028) (lf 13216704909340) (lf 14588969297028) (lf 14588969297028)) (node (lf 17068569) (lf 11013942417416) (lf 17068569) (lf 17068569)) (node (lf 124651) (lf 22026412068) (lf 124651) (lf 124651)) (lf 211297)) (node (node (lf 25946308241) (lf 17475986571294) (lf 25946308241) (lf 25946308241)) (node (lf 11263474171670576) (lf 21511565324) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 16386972554410) (lf 16240641863722) (lf 16386972554410) (lf 16386972554410)) (lf 26213891100))) (node (node (node (lf 43855495) (lf 51167308) (lf 43855495) (lf 43855495)) (node (lf 6588487205) (lf 17068231530560) (lf 6588487205) (lf 6588487205)) (node (lf 107089) (lf 13490531108884) (lf 107089) (lf 107089)) (lf 64084188)) (node (node (lf 27824824975) (lf 17061789089808) (lf 27824824975) (lf 27824824975)) (node (lf 14968341) (lf 29977296946) (lf 14968341) (lf 14968341)) (node (lf 65385173) (lf 15965777612842) (lf 65385173) (lf 65385173)) (lf 199979)) (node (node (lf 78361) (lf 13769684058140) (lf 78361) (lf 78361)) (node (lf 47011483) (lf 6274106492733448) (lf 47011483) (lf 47011483)) (node (lf 61196965) (lf 12941289091108) (lf 61196965) (lf 61196965)) (lf 203117)) (node (node (lf 5263725831013024772) (lf 13216708067368) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 30791799493) (lf 8174063136557068) (lf 30791799493) (lf 30791799493)) (node (lf 25168269071438) (lf 27938287664) (lf 25168269071438) (lf 25168269071438)) (lf 12528863702046))) (node (node (node (lf 22720877189) (lf 17488075881592) (lf 22720877189) (lf 22720877189)) (node (lf 8199096845) (lf 8953899817431112) (lf 8199096845) (lf 8199096845)) (node (lf 43603) (lf 11702187873300) (lf 43603) (lf 43603)) (lf 31769153)) (node (node (lf 10884489737) (lf 6767239608948760) (lf 10884489737) (lf 10884489737)) (node (lf 30702101) (lf 16246159497252) (lf 30702101) (lf 30702101)) (node (lf 114379) (lf 16791485081650) (lf 114379) (lf 114379)) (lf 219457)) (node (node (lf 14863981684872) (lf 28479367196) (lf 14863981684872) (lf 14863981684872)) (node (lf 17062723127) (lf 12937530994696) (lf 17062723127) (lf 17062723127)) (node (lf 64868007) (lf 11704603792422) (lf 64868007) (lf 64868007)) (lf 213919)) (node (node (lf 48057991) (lf 6767929488075820) (lf 48057991) (lf 48057991)) (node (lf 10890807817) (lf 13487825772556) (lf 10890807817) (lf 10890807817)) (node (lf 62247633) (lf 15966836650034) (lf 62247633) (lf 62247633)) (lf 13426111840296))))) (node (node (node (node (node (lf 5639) (lf 17480963652648) (lf 5639) (lf 5639)) (node (lf 6587436581) (lf 13217244938284) (lf 6587436581) (lf 6587436581)) (node (lf 5912387943877872648) (lf 12250872046604) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 124531) (lf 8598067411450930) (lf 124531) (lf 124531))) (node (node (lf 27022144137) (lf 10877012555792) (lf 27022144137) (lf 27022144137)) (node (lf 23264578189) (lf 34124382284) (lf 23264578189) (lf 23264578189)) (node (lf 109141) (lf 8596688995374100) (lf 109141) (lf 109141)) (lf 206083)) (node (node (lf 21647138445) (lf 12527371054104) (lf 21647138445) (lf 21647138445)) (node (lf 8470687283) (lf 14523744937002) (lf 8470687283) (lf 8470687283)) (node (lf 25475669) (lf 31717382200) (lf 25475669) (lf 25475669)) (lf 202053)) (node (node (lf 7616019) (lf 6063278089326622) (lf 7616019) (lf 7616019)) (node (lf 66945727) (lf 8175711867140104) (lf 66945727) (lf 66945727)) (node (lf 12674634408839208) (lf 15965226033190) (lf 12674634408839208) (lf 12674634408839208)) (lf 13420736819216))) (node (node (node (lf 3412485) (lf 13426115510326) (lf 3412485) (lf 3412485)) (node (lf 7663276553) (lf 8953896059334700) (lf 7663276553) (lf 7663276553)) (node (lf 104011) (lf 7331837223405580) (lf 104011) (lf 104011)) (node (lf 66974455) (lf 7331843665856572) (lf 66974455) (lf 66974455))) (node (node (lf 53302923) (lf 8948394743058448) (lf 53302923) (lf 53302923)) (node (lf 62750379) (lf 15352396292104) (lf 62750379) (lf 62750379)) (node (lf 6165082517612825622) (lf 14313536385044) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 220433)) (node (node (lf 40708755) (lf 17475181264920) (lf 40708755) (lf 40708755)) (node (lf 17068599) (lf 31730751536) (lf 17068599) (lf 17068599)) (node (lf 52837) (lf 8385310030842916) (lf 52837) (lf 52837)) (lf 212309)) (node (node (lf 10069198377858062) (lf 8738939655454750) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 98881) (lf 10189287729164) (lf 98881) (lf 98881)) (node (lf 33481396905) (lf 22831718442) (lf 33481396905) (lf 33481396905)) (lf 17480957361168))) (node (node (node (lf 43330181) (lf 17068653080640) (lf 43330181) (lf 43330181)) (node (lf 10492233063875594) (lf 17479207796790) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 6020121941324106766) (lf 8175712672446478) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 33484559065)) (node (node (lf 11839114384516) (lf 13763247902736) (lf 11839114384516) (lf 11839114384516)) (node (lf 20899323729960) (lf 16247763818508) (lf 20899323729960) (lf 20899323729960)) (node (lf 111193) (lf 16239850215460) (lf 111193) (lf 111193)) (lf 220447)) (node (node (lf 8139287) (lf 23110637596) (lf 8139287) (lf 8139287)) (node (lf 8739115545) (lf 5780425768183816) (lf 8739115545) (lf 8739115545)) (node (lf 28627557) (lf 16239836553252) (lf 28627557) (lf 28627557)) (lf 220075)) (node (node (lf 25812086928) (lf 11842318522408) (lf 25812086928) (lf 25812086928)) (node (lf 35395) (lf 15964430192652) (lf 35395) (lf 35395)) (node (lf 12814616116631596) (lf 8316453919946794) (lf 12814616116631596) (lf 12814616116631596)) (lf 51157020))) (node (node (node (lf 9808650761) (lf 27700019278) (lf 9808650761) (lf 9808650761)) (node (lf 6051088909) (lf 8951012525644864) (lf 6051088909) (lf 6051088909)) (node (lf 10892382737) (lf 5992633124538388) (lf 10892382737) (lf 10892382737)) (lf 33355375)) (node (node (lf 7258857692533894) (lf 17062862796824) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 13388309) (lf 15347303339044) (lf 13388309) (lf 13388309)) (node (lf 47691) (lf 25274906672) (lf 47691) (lf 47691)) (lf 208177)) (node (node (lf 9857679021583380) (lf 17068231524380) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 96829) (lf 7329775102217224) (lf 96829) (lf 96829)) (node (lf 64342693) (lf 16789594468388) (lf 64342693) (lf 64342693)) (lf 201071)) (node (node (lf 8033879178167428) (lf 8950047231737896) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 15696546595972) (lf 11701114131468) (lf 15696546595972) (lf 15696546595972)) (node (lf 66969319) (lf 13081949796400) (lf 66969319) (lf 66969319)) (lf 26213914654)))) (node (node (node (node (lf 75397) (lf 13426112888876) (lf 75397) (lf 75397)) (node (lf 7663276583) (lf 8738941534502956) (lf 7663276583) (lf 7663276583)) (node (lf 31327621829) (lf 13075507343372) (lf 31327621829) (lf 31327621829)) (node (lf 16937804211378) (lf 13081949796408) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 7048439726935172) (lf 14587878455312) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31859235493) (lf 17070110589006) (lf 31859235493) (lf 31859235493)) (node (lf 6128983214411523092) (lf 13488899514388) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 222127)) (node (node (lf 28093784719) (lf 13214560583704) (lf 28093784719) (lf 28093784719)) (node (lf 5588619561984091158) (lf 14526160865322) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 24422941) (lf 14318926078012) (lf 24422941) (lf 24422941)) (lf 213321)) (node (node (lf 81563) (lf 6767240414255134) (lf 81563) (lf 81563)) (node (lf 66945727) (lf 7331836686534664) (lf 66945727) (lf 66945727)) (node (lf 12674634408300584) (lf 12941557526566) (lf 12674634408300584) (lf 12674634408300584)) (lf 13423421184016))) (node (node (node (lf 9705989) (lf 17068650459190) (lf 9705989) (lf 9705989)) (node (lf 22726658697) (lf 7472305472045110) (lf 22726658697) (lf 22726658697)) (node (lf 61707915) (lf 12940773718030) (lf 61707915) (lf 61707915)) (node (lf 64874167) (lf 8317830725410876) (lf 64874167) (lf 64874167))) (node (node (lf 10342375949) (lf 8948669620967440) (lf 10342375949) (lf 10342375949)) (node (lf 62738063) (lf 14521858017292) (lf 62738063) (lf 62738063)) (node (lf 126681) (lf 8316450967156756) (lf 126681) (lf 126681)) (lf 220441)) (node (node (lf 7614997) (lf 13765120637980) (lf 7614997) (lf 7614997)) (node (lf 8739122729) (lf 16795918985266) (lf 8739122729) (lf 8739122729)) (node (lf 118501) (lf 6626366291203108) (lf 118501) (lf 118501)) (lf 221525)) (node (node (lf 7821947101064334) (lf 8950595645378590) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8740696625) (lf 8313701114325004) (lf 8740696625) (lf 8740696625)) (node (lf 29152811) (lf 15965762904106) (lf 29152811) (lf 29152811)) (lf 13426107645976))) (node (node (node (lf 3936775) (lf 14183106911304) (lf 3936775) (lf 3936775)) (node (lf 61692587) (lf 7472856570040384) (lf 61692587) (lf 61692587)) (node (lf 28105873039) (lf 11428946791444) (lf 28105873039) (lf 28105873039)) (lf 17144231350488)) (node (node (lf 73231) (lf 19352557584) (lf 73231) (lf 73231)) (node (lf 10700453749739536) (lf 15348372890644) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 23374361) (lf 22322114598) (lf 23374361) (lf 23374361)) (lf 207141)) (node (node (lf 41759383) (lf 13768341875740) (lf 41759383) (lf 41759383)) (node (lf 50166451) (lf 11703821554696) (lf 50166451) (lf 50166451)) (node (lf 28625477) (lf 6697284791723044) (lf 28625477) (lf 28625477)) (lf 199017)) (node (node (lf 26147) (lf 8737566608087080) (lf 26147) (lf 26147)) (node (lf 104131) (lf 5992632050796556) (lf 104131) (lf 104131)) (node (lf 121573) (lf 12943168136240) (lf 121573) (lf 121573)) (lf 42778652))) (node (node (node (lf 4758337233296296964) (lf 28505325652) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14641550861) (lf 17068231540800) (lf 14641550861) (lf 14641550861)) (node (lf 13040392721) (lf 6625951826855956) (lf 13040392721) (lf 13040392721)) (lf 34290130142)) (node (node (lf 10876100109) (lf 8947708622027800) (lf 10876100109) (lf 10876100109)) (node (lf 16019989) (lf 28362960932) (lf 16019989) (lf 16019989)) (node (lf 42523) (lf 31180509232) (lf 42523) (lf 42523)) (lf 210231)) (node (node (lf 20574972553) (lf 17481623703580) (lf 20574972553) (lf 20574972553)) (node (lf 16013853) (lf 7330049980126216) (lf 16013853) (lf 16013853)) (node (lf 27577895) (lf 8316453114640420) (lf 27577895) (lf 27577895)) (lf 203659)) (node (node (lf 10347921624810502) (lf 17477328738344) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 54366919) (lf 6696731814679564) (lf 54366919) (lf 54366919)) (node (lf 130799) (lf 16243057784880) (lf 130799) (lf 130799)) (lf 21918957598)))) (node (node (node (node (lf 75399) (lf 14591657289772) (lf 75399) (lf 75399)) (node (lf 14107824679) (lf 17065547175980) (lf 14107824679) (lf 14107824679)) (node (lf 31327621769) (lf 6697968765270028) (lf 31327621769) (lf 31327621769)) (node (lf 64349909) (lf 16380497262648) (lf 64349909) (lf 64349909))) (node (node (lf 3938827) (lf 6766276462525456) (lf 3938827) (lf 3938827)) (node (lf 16243074880676) (lf 17483234328660) (lf 16243074880676) (lf 16243074880676)) (node (lf 7755433910044820) (lf 12251945788436) (lf 7755433910044820) (lf 7755433910044820)) (lf 208137)) (node (node (lf 28093784713) (lf 8738938850148376) (lf 28093784713) (lf 28093784713)) (node (lf 33199842983) (lf 16247771682858) (lf 33199842983) (lf 33199842983)) (node (lf 48719) (lf 16799269709932) (lf 48719) (lf 48719)) (lf 212301)) (node (node (lf 9998687764228108) (lf 6767927609027614) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 66944695) (lf 8599298724896776) (lf 66944695) (lf 66944695)) (node (lf 33481412265) (lf 6909078489036838) (lf 33481412265) (lf 33481412265)) (lf 13770105589776))) (node (node (node (lf 18106885) (lf 25812572224) (lf 18106885) (lf 18106885)) (node (lf 22726396040) (lf 13768348176438) (lf 22726396040) (lf 22726396040)) (node (lf 14651005453) (lf 6626088460504078) (lf 14651005453) (lf 14651005453)) (lf 8953906156129462)) (node (node (lf 4830535838627795972) (lf 13213486841872) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31988468878) (lf 15347297047564) (lf 31988468878) (lf 31988468878)) (node (lf 108183) (lf 11429486808100) (lf 108183) (lf 108183)) (lf 217373)) (node (node (lf 28628560531) (lf 17475986537500) (lf 28628560531) (lf 28628560531)) (node (lf 16255315497) (lf 31197024312) (lf 16255315497) (lf 16255315497)) (node (lf 120551) (lf 8315216164049956) (lf 120551) (lf 120551)) (lf 210267)) (node (node (lf 7824008685366414) (lf 14589760677918) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17070649) (lf 11703822603276) (lf 17070649) (lf 17070649)) (node (lf 62772939) (lf 8315766725174314) (lf 62772939) (lf 62772939)) (lf 26212352024))) (node (node (node (lf 43848327) (lf 17481641819208) (lf 43848327) (lf 43848327)) (node (lf 120491) (lf 14182002497600) (lf 120491) (lf 120491)) (node (lf 8389164252632206) (lf 21513662484) (lf 8389164252632206) (lf 8389164252632206)) (lf 64346813)) (node (node (lf 21378702983) (lf 14587881629712) (lf 21378702983) (lf 21378702983)) (node (lf 16654588003474) (lf 29973626916) (lf 16654588003474) (lf 16654588003474)) (node (lf 31765065) (lf 22858985514) (lf 31765065) (lf 31765065)) (lf 202023)) (node (node (lf 41758343) (lf 24452819996) (lf 41758343) (lf 41758343)) (node (lf 49632923) (lf 14315161690120) (lf 49632923) (lf 49632923)) (node (lf 62247653) (lf 8315765919867940) (lf 62247653) (lf 62247653)) (lf 209257)) (node (node (lf 91811) (lf 12529518537768) (lf 91811) (lf 91811)) (node (lf 5840188786643076100) (lf 6625950753114124) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 17074804303) (lf 16791473513520) (lf 17074804303) (lf 17074804303)) (lf 34134096924))) (node (node (node (lf 22720877191) (lf 33337176160) (lf 22720877191) (lf 22720877191)) (node (lf 8200149517) (lf 14595397822536) (lf 8200149517) (lf 8200149517)) (node (lf 54894225) (lf 8314801699702804) (lf 54894225) (lf 54894225)) (lf 33354337)) (node (node (lf 6581131785) (lf 11565293129752) (lf 6581131785) (lf 6581131785)) (node (lf 30700053) (lf 15349987703844) (lf 30700053) (lf 30700053)) (node (lf 114397) (lf 12943194355762) (lf 114397) (lf 114397)) (lf 213313)) (node (node (lf 11015690987656) (lf 34124371996) (lf 11015690987656) (lf 11015690987656)) (node (lf 50690733) (lf 6626912288924680) (lf 50690733) (lf 50690733)) (node (lf 64869095) (lf 8316590553594916) (lf 64869095) (lf 64869095)) (lf 215971)) (node (node (lf 44387975) (lf 17065010315304) (lf 44387975) (lf 44387975)) (node (lf 102985) (lf 18805186572) (lf 102985) (lf 102985)) (node (lf 62773993) (lf 16799258171440) (lf 62773993) (lf 62773993)) (lf 17480961031198)))) (node (node (node (node (lf 83603) (lf 17068647837740) (lf 83603) (lf 83603)) (node (lf 14105727525) (lf 14591639726124) (lf 14105727525) (lf 14105727525)) (node (lf 8177095005538440) (lf 8316449893414924) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17075377129684) (lf 16799258171448) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 40704651) (lf 11564219387920) (lf 40704651) (lf 40704651)) (node (lf 50157223) (lf 14522662278152) (lf 50157223) (lf 50157223)) (node (lf 45591) (lf 8597238751192084) (lf 45591) (lf 45591)) (lf 206093)) (node (node (lf 14315164081292) (lf 8951007156935704) (lf 14315164081292) (lf 14315164081292)) (node (lf 16930540709030) (lf 58486832) (lf 16930540709030) (lf 16930540709030)) (node (lf 130783) (lf 6626091413294116) (lf 130783) (lf 130783)) (lf 210255)) (node (node (lf 9998691925764108) (lf 7050089782607902) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 50163359) (lf 5780426305054732) (lf 50163359) (lf 50163359)) (node (lf 33481411241) (lf 8386822127777830) (lf 33481411241) (lf 33481411241)) (lf 21915287568))) (node (node (node (lf 51712645) (lf 14594751899712) (lf 51712645) (lf 51712645)) (node (lf 31182899336) (lf 8951011183467574) (lf 31182899336) (lf 31182899336)) (node (lf 5984586550283110412) (lf 12938336301070) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 16271069753)) (node (node (lf 23257750155) (lf 8738937776406544) (lf 23257750155) (lf 23257750155)) (node (lf 6588486161) (lf 29967282188) (lf 6588486161) (lf 6588486161)) (node (lf 126663) (lf 22053679140) (lf 126663) (lf 126663)) (lf 213279)) (node (node (lf 28494080658) (lf 22568521756) (lf 28494080658) (lf 28494080658)) (node (lf 31752761) (lf 6624300948789256) (lf 31752761) (lf 31752761)) (node (lf 120483) (lf 12941289087012) (lf 120483) (lf 120483)) (lf 213345)) (node (node (lf 25946305169) (lf 8953894180286494) (lf 25946305169) (lf 25946305169)) (node (lf 50691260) (lf 12940773193740) (lf 50691260) (lf 50691260)) (node (lf 121453) (lf 16790399774762) (lf 121453) (lf 121453)) (lf 26217568284))) (node (node (node (lf 52252295) (lf 33337176140) (lf 52252295) (lf 52252295)) (node (lf 8200149547) (lf 17480549963840) (lf 8200149547) (lf 8200149547)) (node (lf 10892384841) (lf 14315164835860) (lf 10892384841) (lf 10892384841)) (lf 64084156)) (node (node (lf 54338191) (lf 17474107523088) (lf 54338191) (lf 54338191)) (node (lf 30700083) (lf 58540088) (lf 30700083) (lf 30700083)) (node (lf 56994457) (lf 16240655521834) (lf 56994457) (lf 56994457)) (lf 203051)) (node (node (lf 7656975881) (lf 25789759516) (lf 7656975881) (lf 7656975881)) (node (lf 25550742682) (lf 6625950216243208) (lf 25550742682) (lf 25550742682)) (node (lf 64346853) (lf 13078728568868) (lf 64346853) (lf 64346853)) (lf 204141)) (node (node (lf 23264053893) (lf 7261197358891048) (lf 23264053893) (lf 23264053893)) (node (lf 28641168005) (lf 8314800625960972) (lf 28641168005) (lf 28641168005)) (node (lf 25168269069390) (lf 31165804592) (lf 25168269069390) (lf 25168269069390)) (lf 13424767036446))) (node (node (node (lf 27017941637) (lf 17488084270200) (lf 27017941637) (lf 27017941637)) (node (lf 14645746213) (lf 28479367244) (lf 14645746213) (lf 14645746213)) (node (lf 109267) (lf 6274520420209684) (lf 109267) (lf 109267)) (lf 51571114048)) (node (node (lf 9575649051678728) (lf 7470927055968280) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 30689813) (lf 16247770109988) (lf 30689813) (lf 30689813)) (node (lf 108235) (lf 25274906680) (lf 108235) (lf 108235)) (lf 220481)) (node (node (lf 14864921996424) (lf 17483234322460) (lf 14864921996424) (lf 14864921996424)) (node (lf 17062723103) (lf 14311925772296) (lf 17062723103) (lf 17062723103)) (node (lf 60657319) (lf 6626366559638566) (lf 60657319) (lf 60657319)) (lf 210303)) (node (node (lf 60649127) (lf 12530055408684) (lf 60649127) (lf 60649127)) (node (lf 14112033289) (lf 14312462639116) (lf 14112033289) (lf 14112033289)) (node (lf 62511336) (lf 16241715605554) (lf 62511336) (lf 62511336)) (lf 22591356968))))) (node (node (node (node (node (lf 4650039322884967428) (lf 12530072972332) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7661178405) (lf 7261197895761964) (lf 7661178405) (lf 7661178405)) (node (lf 5912387943877871624) (lf 8315762698642444) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 30729779) (lf 8599304362041394) (lf 30729779) (lf 30729779))) (node (node (lf 5921439234722948) (lf 11564209944592) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31855040165) (lf 17488066179148) (lf 31855040165) (lf 31855040165)) (node (lf 15725791765) (lf 12251944214548) (lf 15725791765) (lf 15725791765)) (lf 207763)) (node (node (lf 28089589389) (lf 8738251655375896) (lf 28089589389) (lf 28089589389)) (node (lf 7664854567) (lf 28364533802) (lf 7664854567) (lf 7664854567)) (node (lf 25475661) (lf 32791128120) (lf 25475661) (lf 25475661)) (lf 206149)) (node (node (lf 7616011) (lf 6766965536346142) (lf 7616011) (lf 7616011)) (node (lf 50691767) (lf 8316449356544008) (lf 50691767) (lf 50691767)) (node (lf 12673603213496360) (lf 16377544466470) (lf 12673603213496360) (lf 12673603213496360)) (lf 26210220048))) (node (node (node (lf 5509637) (lf 14182432414774) (lf 5509637) (lf 5509637)) (node (lf 14107828777) (lf 7050093003833398) (lf 14107828777) (lf 14107828777)) (node (lf 20748875) (lf 8601223407130636) (lf 20748875) (lf 20748875)) (node (lf 65400551) (lf 8176268602279996) (lf 65400551) (lf 65400551))) (node (node (lf 7118946179815563) (lf 6767238535206928) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 62740111) (lf 14519710525452) (lf 62740111) (lf 62740111)) (node (lf 111315) (lf 16237689073684) (lf 111315) (lf 111315)) (lf 211225)) (node (node (lf 47000211) (lf 8953893374980120) (lf 47000211) (lf 47000211)) (node (lf 14970409) (lf 31733897264) (lf 14970409) (lf 14970409)) (node (lf 54885) (lf 11704335356964) (lf 54885) (lf 54885)) (lf 214357)) (node (node (lf 10069198377856014) (lf 8950045889560606) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8740698681) (lf 6624851241478156) (lf 8740698681) (lf 8740698681)) (node (lf 8741766846058664) (lf 12942094393386) (lf 8741766846058664) (lf 8741766846058664)) (lf 26212317208))) (node (node (node (lf 51718789) (lf 17480559688768) (lf 51718789) (lf 51718789)) (node (lf 10492233063875594) (lf 8953897401511990) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 6020685853485732878) (lf 8316450161850382) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 17144231350488)) (node (node (lf 23123270282) (lf 8739487532224528) (lf 23123270282) (lf 23123270282)) (node (lf 20897309151248) (lf 15346493835284) (lf 20897309151248) (lf 20897309151248)) (node (lf 25473621) (lf 16789606033444) (lf 25473621) (lf 25473621)) (lf 198949)) (node (node (lf 14430743) (lf 17065547159580) (lf 14430743) (lf 14430743)) (node (lf 16257413673) (lf 10188748761096) (lf 16257413673) (lf 16257413673)) (node (lf 30724709) (lf 16789594464292) (lf 30724709) (lf 30724709)) (lf 221537)) (node (node (lf 18979) (lf 7259822969346088) (lf 18979) (lf 18979)) (node (lf 36419) (lf 16239308101644) (lf 36419) (lf 36419)) (node (lf 25028545517612) (lf 8316591358901290) (lf 25028545517612) (lf 25028545517612)) (lf 27700010012))) (node (node (node (lf 9808654857) (lf 17070130262094) (lf 9808654857) (lf 9808654857)) (node (lf 14641550885) (lf 14594324080704) (lf 14641550885) (lf 14641550885)) (node (lf 13040393745) (lf 11289871009812) (lf 13040393745) (lf 13040393745)) (lf 33355327)) (node (node (lf 74257) (lf 17475181230104) (lf 74257) (lf 74257)) (node (lf 30696997) (lf 28362956836) (lf 30696997) (lf 30696997)) (node (lf 63069) (lf 25543343152) (lf 63069) (lf 63069)) (lf 212277)) (node (node (lf 9857679021583368) (lf 17480549957660) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 17070637) (lf 8174200038640648) (lf 17070637) (lf 17070637)) (node (lf 60132005) (lf 6909078220601380) (lf 60132005) (lf 60132005)) (lf 205711)) (node (node (lf 15690632610948) (lf 13766469128232) (lf 15690632610948) (lf 15690632610948)) (node (lf 101959) (lf 6274519346467852) (lf 101959) (lf 101959)) (node (lf 62770895) (lf 13494268229680) (lf 62770895) (lf 62770895)) (lf 14182426123294)))) (node (node (node (node (lf 83589) (lf 13767023562796) (lf 83589) (lf 83589)) (node (lf 6587436553) (lf 8950047768608812) (lf 6587436553) (lf 6587436553)) (node (lf 28104297097) (lf 16236615331852) (lf 28104297097) (lf 28104297097)) (node (lf 125557) (lf 13494268229688) (lf 125557) (lf 125557))) (node (node (lf 7048439728771718) (lf 19352533008) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31855037069) (lf 17482429022286) (lf 31855037069) (lf 31855037069)) (node (lf 32941386389) (lf 15962810114068) (lf 32941386389) (lf 32941386389)) (lf 198921)) (node (node (lf 21647137417) (lf 7261195211407384) (lf 21647137417) (lf 21647137417)) (node (lf 5588619149531696150) (lf 15352405205034) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 24418845) (lf 15968193531964) (lf 24418845) (lf 24418845)) (lf 214345)) (node (node (lf 79507) (lf 11840981587998) (lf 79507) (lf 79507)) (node (lf 34276212383) (lf 8177086256685064) (lf 34276212383) (lf 34276212383)) (node (lf 65393383) (lf 14315952304166) (lf 65393383) (lf 65393383)) (lf 13424763366416))) (node (node (node (lf 18094597) (lf 17479217511478) (lf 18094597) (lf 18094597)) (node (lf 31317118629) (lf 13218592358454) (lf 31317118629) (lf 31317118629)) (node (lf 16108059722890) (lf 14315163262990) (lf 16108059722890) (lf 16108059722890)) (node (lf 66973415) (lf 8319479992864828) (lf 66973415) (lf 66973415))) (node (node (lf 10346570253) (lf 6767925729979408) (lf 10346570253) (lf 10346570253)) (node (lf 62750351) (lf 11288809588748) (lf 62750351) (lf 62750351)) (node (lf 111255) (lf 8597925945964564) (lf 111255) (lf 111255)) (lf 211229)) (node (node (lf 11416121877) (lf 21226339356) (lf 11416121877) (lf 11416121877)) (node (lf 8739122713) (lf 28369779768) (lf 8739122713) (lf 8739122713)) (node (lf 120549) (lf 6696735035905060) (lf 120549) (lf 120549)) (lf 210263)) (node (node (lf 7824008820896918) (lf 21231605790) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17071673) (lf 8384069859026956) (lf 17071673) (lf 17071673)) (node (lf 62773995) (lf 16240641859626) (lf 62773995) (lf 62773995)) (lf 13770107686936))) (node (node (node (lf 10228231) (lf 14595423774792) (lf 10228231) (lf 10228231)) (node (lf 45438603) (lf 13769690353728) (lf 45438603) (lf 45438603)) (node (lf 32132931215) (lf 11703824700436) (lf 32132931215) (lf 32132931215)) (lf 33484820696)) (node (node (lf 10611335695) (lf 17061789079568) (lf 10611335695) (lf 10611335695)) (node (lf 91699) (lf 29969379348) (lf 91699) (lf 91699)) (node (lf 25473609) (lf 12941583743014) (lf 25473609) (lf 25473609)) (lf 208165)) (node (node (lf 40185479) (lf 24447577116) (lf 40185479) (lf 40185479)) (node (lf 50166443) (lf 21510512648) (lf 50166443) (lf 50166443)) (node (lf 28625445) (lf 6908391025828900) (lf 28625445) (lf 28625445)) (lf 201065)) (node (node (lf 84643) (lf 8948672842192936) (lf 84643) (lf 84643)) (node (lf 100933) (lf 11288797267980) (lf 100933) (lf 100933)) (node (lf 121517) (lf 13080607614000) (lf 121517) (lf 121517)) (lf 51167260))) (node (node (node (lf 4758337233298133510) (lf 17070935568468) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8200149541) (lf 8953898743689280) (lf 8200149541) (lf 8200149541)) (node (lf 13040390673) (lf 6696320571557908) (lf 13040390673) (lf 13040390673)) (lf 34290121918)) (node (node (lf 6581132809) (lf 6063277284020248) (lf 6581132809) (lf 6581132809)) (node (lf 30702137) (lf 29973573668) (lf 30702137) (lf 30702137)) (node (lf 38427) (lf 31717382192) (lf 38427) (lf 38427)) (lf 214327)) (node (node (lf 21649239689) (lf 28476217372) (lf 21649239689) (lf 21649239689)) (node (lf 50690733) (lf 12937530990600) (lf 50690733) (lf 50690733)) (node (lf 29150759) (lf 8386821859342372) (lf 29150759) (lf 29150759)) (lf 211321)) (node (node (lf 10351222039006754) (lf 14178785991720) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 60658375) (lf 8315212942824460) (lf 60658375) (lf 60658375)) (node (lf 122575) (lf 16380497262640) (lf 122575) (lf 122575)) (lf 26213924894)))) (node (node (node (node (lf 99975) (lf 14594746656812) (lf 99975) (lf 99975)) (node (lf 14103629321) (lf 17477865609260) (lf 14103629321) (lf 14103629321)) (node (lf 31329718921) (lf 6909074999375884) (lf 31329718921) (lf 31329718921)) (node (lf 65399525) (lf 16792815695928) (lf 65399525) (lf 65399525))) (node (node (lf 11278859) (lf 8947707548285968) (lf 11278859) (lf 11278859)) (node (lf 16241060825228) (lf 8953901428043860) (lf 16241060825228) (lf 16241060825228)) (node (lf 8600134121530516) (lf 6626913899537428) (lf 8600134121530516) (lf 8600134121530516)) (lf 198925)) (node (node (lf 11014615144584) (lf 8950045084254232) (lf 11014615144584) (lf 11014615144584)) (node (lf 25683644055) (lf 16795916888106) (lf 25683644055) (lf 25683644055)) (node (lf 65119) (lf 11429457447972) (lf 65119) (lf 65119)) (lf 215373)) (node (node (lf 9998691925767188) (lf 12528176360478) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 97951) (lf 11014211902476) (lf 97951) (lf 97951)) (node (lf 65393381) (lf 7331290957248550) (lf 65393381) (lf 65393381)) (lf 26210244624))) (node (node (node (lf 37032581) (lf 26222827584) (lf 37032581) (lf 37032581)) (node (lf 31182900388) (lf 8950598866604086) (lf 31182900388) (lf 31182900388)) (node (lf 14649952781) (lf 6626363338413070) (lf 14649952781) (lf 14649952781)) (lf 127609)) (node (node (lf 4830535840239196682) (lf 7261194137665552) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 31993713806) (lf 28356665356) (lf 31993713806) (lf 31993713806)) (node (lf 114375) (lf 11704364717092) (lf 114375) (lf 114375)) (lf 218397)) (node (node (lf 28628560517) (lf 11842310131740) (lf 28628560517) (lf 28628560517)) (node (lf 16255315481) (lf 31730751544) (lf 16255315481) (lf 16255315481)) (node (lf 124647) (lf 8596691142857764) (lf 124647) (lf 124647)) (lf 212315)) (node (node (lf 21650813585) (lf 8951420279105566) (lf 21650813585) (lf 21650813585)) (node (lf 17070641) (lf 21511561228) (lf 17070641) (lf 17070641)) (node (lf 62772907) (lf 8597241703982122) (lf 62772907) (lf 62772907)) (lf 17068642594840))) (node (node (node (lf 52236935) (lf 27700010060) (lf 52236935) (lf 52236935)) (node (lf 61691531) (lf 14594320930880) (lf 61691531) (lf 61691531)) (node (lf 8389164252630158) (lf 12940775290900) (lf 8389164252630158) (lf 8389164252630158)) (lf 64338621)) (node (node (lf 38084231) (lf 8740312165951504) (lf 38084231) (lf 38084231)) (node (lf 16020019) (lf 28364587050) (lf 16020019) (lf 16020019)) (node (lf 31765017) (lf 12942120613930) (lf 31765017) (lf 31765017)) (lf 208167)) (node (node (lf 48053911) (lf 17066889341980) (lf 48053911) (lf 48053911)) (node (lf 50161323) (lf 5851894024521736) (lf 50161323) (lf 50161323)) (node (lf 64344805) (lf 8386134664569892) (lf 64344805) (lf 64344805)) (lf 199021)) (node (node (lf 84517) (lf 8738253802859560) (lf 84517) (lf 84517)) (node (lf 5840189336398889988) (lf 6696319497816076) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 25168269071462) (lf 25248690224) (lf 25168269071462) (lf 25168269071462)) (lf 34142485532))) (node (node (node (lf 27017941639) (lf 34134096992) (lf 27017941639) (lf 27017941639)) (node (lf 14645748269) (lf 17069305282632) (lf 14645748269) (lf 14645748269)) (node (lf 54891153) (lf 8596276678510612) (lf 54891153) (lf 54891153)) (lf 33354305)) (node (node (lf 10876099081) (lf 8737289582694424) (lf 10876099081) (lf 10876099081)) (node (lf 16009749) (lf 15352403632164) (lf 16009749) (lf 16009749)) (node (lf 113355) (lf 14317583900722) (lf 113355) (lf 113355)) (lf 215361)) (node (node (lf 7610840062175368) (lf 17070110579740) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 97855) (lf 7330599735944200) (lf 97855) (lf 97855)) (node (lf 61197991) (lf 8599302482993188) (lf 61197991) (lf 61197991)) (lf 199555)) (node (node (lf 60641959) (lf 17477328748584) (lf 60641959) (lf 60641959)) (node (lf 10890808901) (lf 12938067861516) (lf 10890808901) (lf 10890808901)) (node (lf 62773969) (lf 12943168139314) (lf 62773969) (lf 62773969)) (lf 11842341328936)))) (node (node (node (node (lf 99987) (lf 17477875334188) (lf 99987) (lf 99987)) (node (lf 7661177353) (lf 8951422158153772) (lf 7661177353) (lf 7661177353)) (node (lf 8177644761352328) (lf 8386818638116876) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31780407) (lf 6909218880781372) (lf 31780407) (lf 31780407))) (node (node (lf 44898955) (lf 7259544870211600) (lf 44898955) (lf 44898955)) (node (lf 44912271) (lf 29966229512) (lf 44912271) (lf 44912271)) (node (lf 42567) (lf 12939141607444) (lf 42567) (lf 42567)) (lf 208141)) (node (node (lf 14315164081288) (lf 14588955371544) (lf 14315164081288) (lf 14315164081288)) (node (lf 16930540709014) (lf 28369254448) (lf 16930540709014) (lf 16930540709014)) (node (lf 114335) (lf 6696460157996068) (lf 114335) (lf 114335)) (lf 216399)) (node (node (lf 81439) (lf 13215365890078) (lf 81439) (lf 81439)) (node (lf 66944695) (lf 5991532539160588) (lf 66944695) (lf 66944695)) (node (lf 65393353) (lf 8598065800838182) (lf 65393353) (lf 65393353)) (lf 26210254864))) (node (node (node (lf 39131781) (lf 25812582464) (lf 39131781) (lf 39131781)) (node (lf 87595) (lf 14592981903414) (lf 87595) (lf 87595)) (node (lf 106063) (lf 6697969033705486) (lf 106063) (lf 106063)) (lf 31773241)) (node (node (lf 23257750149) (lf 8950044010512400) (lf 23257750149) (lf 23257750149)) (node (lf 8737020433) (lf 14525079255052) (lf 8737020433) (lf 8737020433)) (node (lf 102039) (lf 12941315307556) (lf 102039) (lf 102039)) (lf 215327)) (node (node (lf 28493292676) (lf 22573764636) (lf 28493292676) (lf 28493292676)) (node (lf 14963225) (lf 7327988395808776) (lf 14963225) (lf 14963225)) (node (lf 124611) (lf 13078728564772) (lf 124611) (lf 124611)) (lf 215393)) (node (node (lf 21650550928) (lf 6415398032922664) (lf 21650550928) (lf 21650550928)) (node (lf 25953925280) (lf 13078212148236) (lf 25953925280) (lf 25953925280)) (node (lf 25028547102764) (lf 6909079025907754) (lf 25028547102764) (lf 25028547102764)) (lf 25812566044))) (node (node (node (lf 70153) (lf 34134096972) (lf 70153) (lf 70153)) (node (lf 6588487181) (lf 7473268886903872) (lf 6588487181) (lf 6588487181)) (node (lf 13040393805) (lf 15964432289812) (lf 13040393805) (lf 13040393805)) (lf 64075964)) (node (node (lf 41754251) (lf 8953892301238288) (lf 41754251) (lf 41754251)) (node (lf 16016933) (lf 29980442686) (lf 16016933) (lf 16016933)) (node (lf 65385161) (lf 16790411339818) (lf 65385161) (lf 65385161)) (lf 198961)) (node (node (lf 7656974857) (lf 14182002491420) (lf 7656974857) (lf 7656974857)) (node (lf 25550738586) (lf 8174062599686152) (lf 25550738586) (lf 25550738586)) (node (lf 62245573) (lf 14315683868708) (lf 62245573) (lf 62245573)) (lf 207213)) (node (node (lf 30781297317) (lf 7472303592996904) (lf 30781297317) (lf 30781297317)) (node (lf 15696547384002) (lf 8385169370662924) (lf 15696547384002) (lf 15696547384002)) (node (lf 66969323) (lf 31703724080) (lf 66969323) (lf 66969323)) (lf 13216058474526))) (node (node (node (lf 22722978441) (lf 5921439209238544) (lf 22722978441) (lf 22722978441)) (node (lf 14641547789) (lf 17070915889228) (lf 14641547789) (lf 14641547789)) (node (lf 108227) (lf 11702189970452) (lf 108227) (lf 108227)) (lf 199555)) (node (node (lf 9575653213215756) (lf 11840176281624) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 10844766130430996) (lf 16795915315236) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 104091) (lf 25543343160) (lf 104091) (lf 104091)) (lf 222127)) (node (node (lf 14864921995400) (lf 33317503004) (lf 14864921995400) (lf 14864921995400)) (node (lf 17062194719) (lf 6697968228399112) (lf 17062194719) (lf 17062194719)) (node (lf 8671741968485542) (lf 22294847526) (lf 8671741968485542) (lf 8671741968485542)) (lf 211867)) (node (node (lf 31052353159) (lf 8738254339730476) (lf 31052353159) (lf 31052353159)) (node (lf 5912387943877872708) (lf 15961736372236) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62511312) (lf 16791473516594) (lf 62511312) (lf 62511312)) (lf 26216546344))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c8cefe39d4d6f27197210c5ce8a35b832d068c3160688359749c99a23d9d25756ce86755ce8a37d538f4e3926d754cc52732c9be2cf8c9d3becefe3be538f30c939228688f628b8c1e4e5898e4e382664e2891a3928ef639e8a4622d88d24e18b3e301538f0998c2e3098a1a23d8a2e3078fee3fc898e2468e4a3bd8e7a29188b62e4971e4e28b1e22f938e7328c01753c4aa2a15d4b1c982ae7225d472cf8c015a5c72a5a55d4305680c659d5d3f3928e1b3bd8e1974ec2662465d37099832d393ceea3935d334e78cf24e55d2724682ca73bce4a3bd8d5173acc4a28e870a3375cc33928ef635e5c6f2468e4e3ba8d660cb572b2b98cd95c9cc4a28e8b1e2a18bbe33657230a882f15c7cc2630b8a855c6cef6358571735d8efe37956fb0c18ba25bbc32e5b8cd763bf8d5d5b6c29a72256cb26d8c95368c9a629143b701a83b5347c0d63688eee3474afb2be8af626156973188cdd02ec3a22be80b9365c07e0644d073658eda3ad8b7d148c522341458726f8c95121c586065c486364418f0638016065554727182f53b0c1321224d0701f8d053a8dc720644e0f39c8e0d382c3be3634dbb093807e09c4db72ba8a8536cc78a24387ad059c12a0758165248c08e248827d02ec0ba1004c93324895a3284cff33f8db1356cdc634eceda3a843230c8831e0104d333bc8d3133fccfe36f8589346cab67464d1736e8daa7384d0f0758585341c19232c9c71340dd2a1654ad30e79c6d1f2cd1a35647b31e487c91adc0ba26146072df858a127c4863ac448f0e7808214583c1121cef237044832b283ff0e783c505cc17212043d33458ec10efceee36841730e5839a5b696ee05c96fa0f483be141970617685de5a5972a305849e12886ae1ad83fd0f4d6fa0e696ee0e596da0e79cea5a5808a0f48aca5ca86a2177970505cc3965b6839e12181722b0850e0f144870e696ee0e596da0e784b218183c105cc1721ec848e5ca44835b8839e121848212c83c60f08ac2020972213c967d120c4860e784822b083c60f3851a02297062b49695120c48605c972a1ec848e5b697222a59c923ab8cfe36c84812e2c39e0248ace0f3491f21b8b891ecc1725ca839e0f0808a5c99695123c50624741735c8839e2b283c60f380460208092022967e5c6969605c8b5612341735c88a9a21b878a2e08eb63af8d063438e0a34e87b2099817204b848f74996d9121d6e210184865bb96fa16b85b616e954612397065a5972a5b684b20ee8516146848259f972236c8db62d58cfe3408dbe3ab8da65c5858a2e0864a2928a8a0f7971e11796c936acd0636a448f0e785b616e969612397295c5c86e7309719551c39e16b85b616e97065a5972a141848f0228aca0f444875b8839e123969602295460f48ac22b297225ca971612184c213b9cee5b64487101858a36f8cfe36c84865b686a2247c91e5c144872d584855c5c48e5a5839e02295460f48aca5ca96e224797061a697161d696f9551d5465be554b2d88a01551d5465b6848236c8cfe36f84b210196e274c97061a6954974cc4b210196e21d98589120c4b212096e1552d7161d68589551c48e5a585065c183be1ab86b612784a25528c165515d2f1629d2b3688eee36f554b5c183fe551d72a247c5de5be43ff0e79c6a093808a551954a0ac879a280891e09f42b32a180420ff8a860108c660ac8645123c48e73a96d9749c5065c18ad317696f9181c08259f96e213a9ced123cad2181848e34b972a5c9c5ea5be4d2f0e78aca30583d200685a92b4cad2123c48e5be4483120848659f8b561479721123c4b21769706145851a59f972204b8b561238db233f8dbe10196e21dc85892b4d6fa17a8ad25ca448304b84be1204ad310196e20e78aca30583d20068022011808202485aa59f971a04b84be1208db236d8cfe3408da62b483e65b24ad31e283de2928ad22b78d2e2a1972621b8b5e5c85d233699d1f3bc8db5746c39e0f45d171e480922b387c5744c39e2ad83c5743ceee36c5d0b2578645741ce7234e5d03288892d73fcd3673eceda3825cf70e780922b383c973cceda3655ceb73a96f973bc6a25c15ceb17685b65c186a25bb4d2f34b8e0205c82661ec5ce721b94b5738c39602883e1737cefe35d5cdb2af8cb5735cc1630e5cd31a386621a491e1733c09e2b683e1732cbce2a14e233b58e215afc42210296bd731ca3672648470c5804120ec8462558839730c7922488ac61f24b6b2da8a0172fc9c20bd5cbb27082f972dce7a2c6cef63924b172c68a4a2c55cb328689160ca9caf3938eea3595cab284832a2919ca73588ef639e5ca32138871727c4921b986bd726c7da22b5c9735d8efe35342ff27182f90bac2fe25782e9724cb562df5c8f0a983120da4ba328c830671f4b972e58ba22a15c8b0c6835d721c97a2569c83042883d71fc6f271e520f48386761949461483d22a192920d71ec2920d15c7728388da21c5c7304e81422805c6f02283d171ac24e16a5c670e383b5) (ReplayFast.packedGroup 6 0x1f9898574eca6a1d19d3a2848a2619c8cf21cb9d6e4809402269825a0a382ca77e8d563248eea2cf8e7e5088da2234942d740c8fa7405d3b0a687460c68a3e33c872e75b96da0da98220db819a45681c650d942e6f9c8ce2848a262139b9e3508d463bf8ed638e8e8222289362915ba723d89960998c2228689196e7c15a23081fd6c5c2aa29a8a3e6c594426e78cee74c94456e7c7366d0ccee5115b1728f9b1633d8cf274c94496c5c73633d9a4b33c944929aca6a68fc7367644a6b505941e29a87260ab9df27528726772836e4538cea50689c631481c650388ce6c38c9529ad41e5058a121b287464fd864e1cb8a6a47d89a6096828e7748d5233a8ef65068d62392832e2769df274e8ca325789823254a6b28f96da0db914e0c6829a0da81c650388ce4fd81be0708cea5069b0e27190164068a6a3289a3e6c49a4a16a9c6a00689060609b3e2889b165029412334815a099975d6cfca024df885d6c5ca22502941205682665d45b133138b1e3235b0f2848a2630c941223d898e74e9cb62915a3f1b184aa14f9dda77f83c668f8cd26e986166c35a3f6f99a7e1739b9d328ca3e0c6836a07081be071914e405901a2f4854e2f1971e1b19a4a16a9c6a2a1801a2e6818232d8a22502941205682665d04a6b2718a3e0c6829a0da81c207193f6405901a1d19a3e1a88ca2159840229a8c4e2bb9dda3234ca327190164068bd22f1971e6928a862cb8ca1692c9023119df568fc64e1b184aa14f854e7769dfe0f19e0268f8cd26c59a4a1739b4168fdb126cf85ce68f5e031029aba33486166ab5dff2cb8b9a2fe5df72618c8e2cf87e5776ccaa5c78b1e2fe5d3b3078c3274e941129bccea50742ab0aa8a6e4c7931a1cc9d6e337ccf64c847b71ed892529bc73628e8a6e3379df1774c25a0b24a6f1cd8a3a0c686be0a6836a1538ce10aaddd229b944a4c99df60aa99cf1c987570ab9df10aad41e1d1944677d92021a2831a28494020a39dfa1cb86be12a9df225789820aa9dda1d5835240f8cba3238b1e2fa840215c475767387566725ddb0aa8982257903e4108746160915a06c9dda32385722c7840177ecc1e30c943e749c25a7495df71d1941e6088a3e50b872e5b6836e456818e05697ee1d597f1608ca3e160915a0db872e5b64a6f774982229b8cf24c75de732e9de63255d0330c9d0129bc72e29b9df633c944177dc31a77886bd29bc31a1cb86be1ae874633c93fa51086f677d84aa77c8a6e0e2915216099cd29bc2a60aa81b240d83aa29b5df74fe86f61d1865a28f96da0db91521609bb177cc31a77bca3e722836a06c838977ac99a76a5ddf6cd886a5f1582377487464c6941a6089dee777867e47d5ddf0c686be28f829a0da9dea3149ddd77addea1d15def1d1872677ac64e4fd5de72e68b9276658230c6872e1af9822778cc5277282ae777c53e19158230c686be1ae87465058a3e2848a2e4fd982247d828e26984aa777838a453836203081c60b3940e35588ce3ba8e7e3685ddf28f81b2723836a0aa90164068a6f77685721008a6e16a5ddb260895e2f4971e32e8bea32358230c686be28f829a5b6836a0db914e502818e056981a334854e6085dd3774941e33d9445774ccee7745dd72389cc5774ccea5055dcf097832d772ca3e0ab831a0da5dc709a8041770cc2a2a1463b0998a1a3089c6d18dc636260863976fc28a7495d4b28f9d4976ec10272e5db303c80e6010539f23d87a2244539b01b8189376cefe3764be32f89395397cefe39789494e5cc563178a85337c982337538326e892d37ecdfe37e4e3f3b58e3d1d1d3821d1939a4e58cea4e79daf28e870a74c5dab09782c91c7c71e764ca3e74ccbda33853834e587464e68cf64e0539328f873672253871c886ba1af85a675351df23a88ad44ccc5232547471d193953fbcb2e4df8a851d1cfee32491324779d322cf93861d186e232f538b25082c54dfcb9232d47472698a221d193914c2ca3e76a526f0c4804144cd26e76b930a0c18fee2718c96314937e4e2939e1bf8c9274c8a2e71e8d763bf8e7676c837a4e591322849d9276dc99e2378a4576cd38a4e78a2e49b9dae4c283063fb89c63258c524df86fe71e8d763bf8d5e2609d320bc82564e58a120cb86ca1e15daf3fb89c63259d320dc89722609dab1c19c89362cdfe3625d334e0938a74c5da73ba8ddd768ce7e767ceea3555d9b3138c462a15d972f588a1764cb3e4e157235c88d75763c07e09c80320644c1b2408c19762c1b62295d8723e892d1d9d9fe1d999cd760c8fa2494e873a28e854e2cfee3128c9626289c626d89be4e25d7f0b29d7b0cb9d775c68d51759c3060a296ee0d1572772582c94e2d3964e4938647787472898a0a23d926e4e2825e23487a22459cb6368412328e8746337411f0478012048538f2cb97253fccc4a28e9d653fbd38e4e78c4a28e8fee3fc9d673098c2e7595d730979c6f23d9c6d75bcc4a75aca3a3375d673369d632ef8bca2a15d5f27182f1)) (q (ReplayFast.packedGroup 6 0x38754335768c91509ca865c78c4632351f32e691f1361cd86755877535ccdfe35c51f32e48a85290cbde290502f40b9a4a510502f33d9b41337ca3a3374e8b286899271b4e3b3148c9d35ddd3245348470a68a3e06c823e0d680e603c83122114d6328f87da2399d89290ca3e0719c99245c8f624549d70568331262d71a37a46971f488090f1c2d235042ab0aa83061d183c62758d6229091fe1a2828a3a28d763bf8d4e3578e3a262899a50e88fa30c942628786953a2c30628c8ba20d193fa1be8ede5114e3b76a82ca50e8ddf0958d5726d9d01290c7460aa83c62758d6233c8d56262898e2698e8a4808ede2904d5733c86d219c8a120c18d563b792020a2825a75f4d5733c86d22848d5626d8dde096826647e4ddf28c96fa50091f238e9d65358c2aa27583c637789c60c18a321b494326f08c3240b943a24e8a1a0cb96fa35893fa3bd8ede35e94461be83456f0c9c650c86d26f091324fe5bc35be8a1e509502f3078c3250e900f2869c6d377c3c6403898e0aa89d62678ddd40ac9c63254ddf2718cf23a28a423148ede508943e30c8b3e3264a4333c8a423774e8b33c86d228496fa0958e89290ca12290500f0f189c60aa89d64038c523b78a120c186d233c8c963078c3250f90130999c6d403c9c63554f033128c95355ca121b48d5633c8dde5be82560998e8b740875650f4ddf40390125008a3a3129d6e3368c8e29a8bea1a68cb9355ca1233c8a4330c86d229096fa099943e40b902a3fc4a4340390123fc9401275c2aa0f187462758e5650749d75058a120c18a320cf8dde27586fe4fd8a420e091f60a289a60969dd23538d523558efe3bd8eea35d8d6239f83420ca8da2066815207688b608e914d377c67e19391f629093f5275d4160c18a3227593f629091f60a289a60d19c967744a4331489c63258c9e72e9b0d275d4160c18a320a49c7a35d8efe35389d647d89a677449d70c194162848a3271e8d763bf8d5e310829235f8eea377861a6f08d863a28f023988e76405901a2718a4229189d674e8bd22f1971e70d5bc317485c60cb49d728c941629188b6271833e74e8ba62f79bc2335940e0e189d6231894a50187ce2cf81022104a43284898e29094126c388fa1a55d3b22d8c0272ecb3e72e5bc322d8bde157940e23188ce501914e040823d0f1c3c66f0944233b87565114d0b0038e723425bc36f09d3a1d5944974eccf20f15bc333d83c55b6c28a0b2538323e8a224e0569705482351d5c7321d555db2fa8cb924bd15a056942d1a5ca2232f892e1b282560cb43c70aa833e50586960e083c60e1515328c86fe71e4edf28e96950f1d41a29b87460aa941a45489a2284830628c8a3a5a59b164fd8d7619a8c3e3bf8ede3578e4639d8a4622d9bc2501810227083c63208b02210897a337cbda33643c71d1941a4fd866a40582aa0c18c1e32f8cb61b28b9a0cb83c609585fa33795da24b9411454ca120c18a3227a89ee288940a504915250188ee5b68e763bf8d7629b9b175a58e4a4fd4697505941a1a59b1574cd40a063815a23697856c5c2aa764914e2688a120c18a6e28c96964fd8e4a35d8efe39d8a464e3c8da5024e4b28c9c7a38ec6ee1d54697505941a0aa9d92268830628c874638e91f60a286967748d4e3bf8d760d186ee33a9d325074e3b4e3941a0aa9d9239289a2284830628c87465018b0674e91f66c588b623a8a46503940a39d8e7a39f87d22138efe3bd8eea38e8d62387888a20287fe06680be1e787a250488fa26e892a08b8256054832974ec9a2284830628c828a1a59dd23538d563bf8eea35d8e7e0d18da21bb8cea231941e5038bd63385b175069d921d19d3a19a8cea6c593f5764ca3a29b5d3b6809cbb5019bc323494096c5d6965074e4b50682aa1d189ea27b8a225048e4a47d940a2848306454938e5014e4b2688696392538f23b938d608c2a272e4cdf23d826633756db2688a4633a88be507940e597c7da7654e4b288941223d940a284830628c828a0979dd23548d563bd8eea3588e4a39f832a2458866368538f2708102090823e04d8192021807e20d897e0bb51532688a322c188d21e88a4639d8e7e3bf8eea35d8e1e1ff87ce25087d20d0940e06688ea2294e571cc9d6d352ce8a3954cdf3088919249cdfe35242d33bf8e390b0c2d224e82c10aac2aa4c789264c6915275b8cdd454c2aa4c7931a1cc8cdf33c932529acc4a3fc8c8e306938d249ccde4c6475728e9d310aac2aa6c58a6a1d18672608915247f825a1cb87561cb9d6e51193fa1bd965e6509df225782a609e827230c8a220238925454d82229a831a28f86ca0a6872e5b6836a0db9151273c9e2273832d50cc2560999d0250e51531d191521609d6e511829a19c943231486461569bb23349bc150cdd6e5118746454858206686724fe86f61dd8df23b58d4607194326e79425608c74629a867274e87260ab9df21c99d6e31482ae772864602c89c628f874633c8c9e41098222cf8b1e58d81c6) (ReplayFast.packedGroup 6 0x2d1824208f883a021885704d819108cc23222d8da2505940a23488be501940e0418b46239883a26c885609080861ec8abe301485708c941650288d250188b636881062d1883a22f940e0e08d6206d885608d80860644f070a283060d04ce739d9cde0d0480b38c8e51200ca161e89bc224547431e7892908cc80247d941608c9d7239d82d23c18286250828e0a293f64c68cea5078742318836606681b6503880a3394f0772a91f6505823275c8e7e76789a61a182c908cd1f650589a608c880236890164069caa75c8e7e7678f0602f80ea03d82160b182860a2931a068926e0d64f075059caa5a594125068da23c18c3228891dd3c1cc323c15697368941a47d89a675c8e7a2c69286284891a30789161e7969650187a2502480b2e9889108cd1f668082321a1941908cc8026808232504880a62e89b62888c327609a26023827216e824e67b480b47d9a021a1825608c941235594190aecac61f1423350591f62699e1208c9a022828a4639e8b1a7594233505941a08c9e1228291f6269880236896aa291810639e8e7e5018b1a3879d9e24682c630789422024233784941628291f62699a0220080be0ae8a4639d9cde4a182324c6865275293f508cc3063b48342054819a08c5e1309891f5121c4867195e0f1f49e0b2138889781c9de2225a032009a01780c2a60945dfb73c9c65388cb7a32e4d0b287825e77a87a23884a573428a55774cb1a6e9480347d8802506868677e941228888fa47d92865058dde39d82d20e09dd2250828e4fd8a3e0c69dca280819a06d884a222940d774d1f64a194163778e7e767880250689ae7745dff2ac87c577ed1f64a194163778e7a2c688026e9941976ddcee0b15dab0f98571762c13e0645d7377c8a0e5025d6731d891974cc0922b39d19733cbd6336538b75f8cd9221c84e2214ddf2849df1200d4164a1938a20091f62699df20e08e7e7679caa0b181b23775cab47d825a4a148032009415477c9b63249d827618b3a72e4f072d28c91377d1f60a39dca4fd48034a188023c18dde47d89a62849df239f9d9e0e0821a77293f60a391dd3c1d1f650589a63c1594b25e8c9d3c1c80247d8dde02f89b63688f060ae828e4fd8c526529caa30c8a227608c9a2ac9cbb02387c53c1d28620091f64e29df23778e7e76782ca47d8f060e05cb32889d8172ac9b62d2884225e8c32326538b2849415477c2ca3c1c6524fd8eff06c9dc9200d28647d94122668a1a200822a3bf4e2373b8915200d1de4a191f6504825e286899a368940a3c1810650187a22458e523968e221f2938a20056bf0f98635202ddaa20251df4a191f65048a1a26680be3bfd1de50291f6504825e286899a3688e7a2c689162468efe1e88c1e501969726f8b4a597c83e25e8c993c1d28647d825e286899a3688f062458b1a39e91df2919415404c19a5a54f071e787a25018b4a20e4eff50491f61e782622454ef71f68831368c2aa4a146671998da13bcc07201e892902bc0ae2614eef28a9d893bac9ba72e4ee7286901128cca327594edb2869d713b5c8f672c4ed32899ca93b3c5f674c4ec7238965d3b0ca364774eb32899db50edcaa60ed4eab0e48ec13a5c41e5af4dff10b9ccd0d2ca320d243db0e483d90f8c3920f843df0e483dd122c39612247ab1e287a91ebc78a1eb488b28a8889246c8f6246491323d89110d0ca320d0434f28c834d335ca2e335489328a8891221ca2a221488f28a888d375cdfe3754d233b68d21398cef23984e073bc8e05364cef23644e933bc8eb138cced638c4d473b58d45344ceea3444e2b3ba8ee5385cef63854de33bd8e29373cef637349e73bf89e51f5cde21f54e733788ed139bcde23aa4e133788e11349ce723494e6b3b38f05399ceee3b14a573a58a55398ce9229549e739a89e5385ce6e279494b3998949344ce6225247d738587d5003cd120035df70a4834728c834577cc9a6291ca262915c7f28c9c7d1edca221ed4c5f28e8c5d38ec9c638e4a432388a41735caca73543cf0e783cd1efc7921ef425324182510f2c39e0f243c30e783c1100c3a2100493323e893124ac8fa24a485f1e6885d1f0c7921f047c71e487c5229ca3622947e71e587e522aca3622a48a328d88a122bca3622b48b328d88b1336ca3a3364ce328e8ce116ac3aa16a5c6b0ea9c690bfc2a20bf436728f83650d6ca3e0d65c8b28f9c890d7ca3e0d7436328f8361339ca3a3395dcb1c99dc9776cc563065c8f28f9c8d76acb023244fef3258c926c48c463fb436b28f8369765c6ee5765d931f78985762c3422778889239c7da2398841368c28e0b3c9a628982ce7688da15cac06e04347b723e8c361ed4c5f317972975fcc3630a9d61755c2ae2615d3b2e493952bacaea2d35d3317a85fa6ad5d03312812172ec2f20be826a76c41a328f81a1726c8162615c971c982ae18f5c7b3078c91386c7d272888023868e2971bc2a20bd5bc374f87fd6d0d3924c65a4b0a69391576ca320a28345387ceea))) (q (q (ReplayFast.packedGroup 6 0x31f8c726ff5f337cc97a212d97e518ec99618e5f3313284be69c5f2f5f39b461389a517cacac20ff5f2701f827d7c8c01e00893950ceca1e05883350c9c32627483397c7ca222e68c3632d5f1b22389cb2728a45799cb467995f1704d81857c4c13e061489f23c8c062278bf97c3c08a24c538b022809224a461f330938a32f439b0e4839a1875e837a08e7929bcd7a0568a1e29b5f0b26b82c97c0dd827c09d857c1dd86760824e7c0c08e09c5eff27c86bd7bec49214a5ef723b8b4621048af22b88aa25f89fe0da5ef32d8885d7bbc07e02189294e2d4124e241af06981ae01040eb03d80ea0105e7b0209e79368cda277a4be375a8be23385eeb2388bd63004e2f1e887d22828e2d7b9c31a0d85ee327c9c9d7b7c95e25f883d7b6c4e66975eb329d8c3920ec10620e59eb67a9eb217285c265f59eb62999ea17b9975367cd9e1ea5e030c49e017b5c49214c5ed32638a1235e9cde5c68b1a39d832a24588662915e5b2638a1a236815a2918ed239e89de3788b1a21d9e5a2465ecf2c380d67b2cd263a95dfb1668a9e77e8dc57b1c06e0615ec32e78cc17afc1b20d85ebb0569735405cbda2fe4e2f728901638b8e1e31c87fd749ca1a0a39d257adcb9e32e480b28587a22025eb362b85be6254d4b2468d4a17f5eaf60184ca6d8483b2d188ee20e5eab2e785357a7de9e7ab9eaa6d384f65f25eaf12d84e213797d57aac4c613297ed7a7de9e69e979e1349a4d7a7de9e5e684ea6965ea712d84e61379b897a8c4c61339bd97a7c4be12e97a97a6c4b613897e17a5c08a7a4caca7465dbf2829dbd7a2c9a27a257272e78529576c28a5c995d97a3c08e1ec5e8b26589ae48f48272858919204c82620489857a1ca0a2465e833788875795caae7955e7f2e7818979ecac21479d1979dc1b60d65e730a382c979bc7a22455e6b1c084921af4d4b3528dd1747dd1e3705e671f688e221058230429821790c25a7905e635c683311c2cba62fe42831c28ce109ec2820068279455ccea4555e5f26f8b3e20c5d977658779279c9e63575e5b3078e21730c3467308919795caaa32e5e5307188b1793c6e2792c70e1de5e470989e4319482c978cc8da50ad42e33a94294a3d28e33a929175fc79a2805b431c087796c5cc161ae541f2828a45506c7a271243f70fd8041505c082746540f0f9846d502caba2d78a8547dc19e47d888d4fdcb4a327538f06781f94c6c19e0d051fb4c691fa26994394c6c99a26391fd367ce1236752877619d8232d826e78f4c3f30f8656320501b0c1915121ec3060d147e71f98985202c9122028879405ca16728880a2444e4b3579cde0b48d774e3834108fdcde0d2423308c9016406941635d8e4a288928678c941a33a941e28e93f6095823e75f8cda26094123309b426928d5e4c69cde0c19b1508fc23235d901a4058e4a4a182aa5059e325068cea50793f609b8a2226e8cb6760941278f8cda2fb823d4fdca2226e9d8675f94063364e4b35d941608c90164068a224a18a1278c941a33a941e50282565039d7e3368ce25048c6233093f61b287364c6830674e96e2392540f08c940a0b88d7609b92860aa8a2226e8cb67608b9a78f8ad22d18479502d416406901608c8d764a19e325068cea50789a22848a2226e892a7618ac675f8cda33894124e58c6233093f61a787362dd931a2148306502940e39288be5c85e3f2e687c578cca2230c9e316d0d28628486ca74e9b4178ec7da2285e370688ee974ec3060cb54132e69d39501c9820bc4d7735d94065059412282898e50288d21e88a4639e8b1a24582664a15e332718fed221c7d22215e2f2719e2b2d08c9d788c36a070c1be07080415c8d7222915e1f03f82e9774cc4a3365b0f1698c19612c15a612514f255897e0bd4b3b2ce8a8535dd4165048a0a26392860aa8b467749e1e0959b0e506940a08f88b623b8a46453818e39e815a5e28b1a2468c7a5dd423f4a1823e35d5e1f08c810a0ba5dd34a182aa2d1823204294165048a0a2639b0e5069e1e788940a78a914e2368a467748e7978acb4623b883a11e808e789cace1ec5e2308c810a72f5e1f270897e0a6884223b83856c3cb4608c810a2708c92732897a6c388b62105e1b2368a453a0ce3e3a05cab72a891974fc91672acb1a39e8a454e3c94222251f72778341477c0aa11b4a6f5c6832908cd4164e39caa47d928608c914e5058dde39e8de25c68a6e5048a2228489a6502815a3b4833a27786ca21d8b7a3304da37688ddd29bd4164a191de08c9e1e368941a4a191f63778e7e7679e1a4fd8ede29b4da34a191f60978a1208c91de3688b4274f8e7e3779e1f22d8d75786c28e19b9de94e3c2324e3914d785c0861f15e1304d818976dcb423245d7376d8919759ce3235a5d3f47d899a3939c7a2465bc338f8d81689c07e0605a0373b82c167bcc1e76158bb3a48e9d5aac31a0da569700c8271203c80e49bdd3e24451df08c8389398d3963364d631f48889239cb0a3988e9d08fc106) (ReplayFast.packedGroup 6 0x1004c6b29c8a7e31a9af1207c81e206847a789c09278947c31f087be745807a2ac84795abd6ae1ef60b302283cd82bc08a82460ab2aa8479829dbae1709b95828c95a257864177fc81a77f609f2b083cd7dcdf7265398ea16c9935826c95228060972ae8abe24c54eb26589aa53a60932b09d19823cba615c418b04f8189822caca0f34b332f58b317bac49215b4b330ed9eea2148b3239851df4778479731c8e273147131c48779742c95a74251df47781110fdc5720fd856d7a3cabe7a35eb302a8115129ca5e7ac42b312a84a60ac5f3f256895e5855bc3213819e0d09bc22225af31e588fe26154076bc940613984b66e454076fa84ce6d848277cf882549bd8062439741094c2960944fbb253896a0bc4fb725694053e5d75a5ce84e65d04f930ea83a219047ff21088362ac87b1038cf923e58041037d26e1ff4003037800203842ef3ed8fba01040ef0a780ee0bb60871cb9ee5722c72e7225cc72f79cc57e4dd6a2f8895a7365ea33188c5616a43670ab873a0d95e6f2859e6d79ac4227e449d728789d5790c28e7904803264880172aca0a72a564717a964574ec4b67a85b5b1b79e691f5ca1274e478f1e387d51d9ca3a1d94ec704f9b590edca3a3b1438f0e383b574fc98e2829d3d4c2c29a4c247b726c87b54c2c3724c260830c6835981fc36e0a682fa0689db11d9c8fe1e589c631289851d4c7661d38752671607b709981621b9c1d818c1623cb56e764e995216c98ed5b3c8ee8184e9737496e63a59a4610d96cd81dc7921e589c220f60732d084751bac6ea1e146b31ac8a0181be06a6dd84e66d2606b12d84ce6ef5c8327087921e58b467205cc32869cc1813cc6281360671e48256096892a26e8f5942bc8b6797909b42b88be234909942bd0ae23190957a0ca0e22f884e7a0941d818c7921e581022708835817e05e33d8cf243e605f422a05b33a9091815d7ea60784c25f456e737496e66a184126c25e5f1e48796797605327188fe1e58c52813c2a2261604b098825a3e55cc30998306730603f1b4a03d811c7927db6043058832580fc26628696f91cfc73e75b477f1b887021df603b41b87a241e603743090aa1e890e13bdc8e23bd56432e98b022fe56170f987221914b3b2ca8b393b6c99a3b655e759095e658584de57255e712e95e5590d64257484c65816033792954180bc08680acabe1ec6027235949d808cbd22f18a85807d4d65338cea5345f8f1558475593d5d259384ce5814dff0289f8d0e4c39237f601b02a810d579c4b6579601733c90d17d6c0827d660134938cf2491562b2ad80820f255c325d8a3e2549fee0bc55bf1d295bd56cd5aa57084e656c558b58a956a133958958ac4ca13f9629803d56257284da57e600b58e84f259c5583802957256084de558600b80295d213a95e5802c4e213d9641801ccf24fa4e2f26a8e2d577cab65775feb0b88381577c46601d83c9550c4627fa412f12f812d54fcaf210055375509536574843e54f5537112843254d554358e95de10d9541800c82a0455fff14e87797feccea4ba5ff7448912633a911d7fcd2c64b28cea4b35fef0e1821e0bd44972bb84010fdc4960fd5feb2bb9fe702a84017f8cb561225ec327a9ec17f6c09a03555bf7f695bd7f7c99e5265fdb28f83857f5d27e33c92817f4d1364508cf24525fcf0279fbd04cc1321225fcb2b58b0d7f1c0a27ef5fc302883e17efcade0f85fbb0288ada0f85fb72928a521815fb30c18a120ca5faf39d941f263941d7eaccf24c45fa74f093ba22f93b559acb0e39bce6e36b513f44f88be44e55f357c966a58e843a5775fa32718c9d591c5da1789ae157cd5f2591844257455f310c844e57c5f970149c6504bc12e7e55f9f0169c657e6c81e7455f972d6858e74784897e4c0a22b69f8f1639d2a0f85f8b2928a522e05f873848d2964adf8664a85ee6a45f8717085be6355ebf1c59ebd7e0c7d223188897afc3767af5f7f30585a97dec06e0819f157ddc5e216d9a717dcdf7217885b66aa5f736b185ca6fe5f6f26d8a2230c9d814e3c8c24e3480b26488097dac9ba03c826e0bb5f675fb9a7a13f9bd9208c07a2ac88221f15b5b1429a6702081915b0c50e7ca56af2af8ac632e4e2f2348e2d374cdd210e842211496ad374cdd211184165b04dd337496b15ffd7fe6e19ad612d9bd55ffd7fe12e84de69957ff6a184c66d657b75ed9ad660d84e26f557b77d997fe13797b57d9c4f613a9a857d8c4161089a797d7c03600881917d6cac20f25cab2639ca97d5cc7e6055f532498e8d080c15a0805f4f0979e59798de6235e5f4b07581f25c883417c8cb5e2b09f227465cdb2888c367369d817d1cd527d0d71a0c95f3f3968dd61805af369b9af21309a8d7ced7c26bc84f26a34dd310b9a2d0c5c5fe0c58dd17cddf367ce9ba212d9aa97cec4c21339a717cddb6a6d184e66945c1371c9eee060593b704993a6ac85ea634593b17985e264e5c136ff992a17e9a916fddf367048c766fd5f37)) (q (ReplayFast.packedGroup 6 0x6ca0850a5c2967575d970c19d9587cc9be21060b32b2a0b1870cade2d6a1c13aac3be7439ce22948ea987bc3e239b8b09866c84e8668889876cb9e87661eb234941d879c68a0979a030339a01878d396337616f07482c504ec13a061615f16c9c15830c3aa0e986c5813ca3a81340af0a780ad693c4da6935ea70e883a615a48972da88962175a131d89a1174ec8862678a0e85b5a5b6969ea674e9b4d696da7a6b684c269660b7266828a0c1826686795da1779cc178eca2232f5d3740696e246c5ccf10f842668e4ecf8308ece82d45c717185de6fbc5f26a45a971719021692da4a16e85e66a55a4b6ad85ce6fb480f23587a22034bc32f09e3946cca1a74d51af0db9a4946ac6d228496f9469c04e2a387fa24387ae8578b11465cc5218f51731b6a0e5312cc4a45c91871b89b41446cd6e0bf807209f4f371c687793ccc31a8784c4b44691aa3cd8f3233c8cf646c91ae3128cda7338ff22e991a6161919622f9186267888685bce82291540f0f9940e85b8475446d1aa2849119878c72e72761df0a3866e0b261db1b98cc1361c64a3619df5848c96a25382f53bccef284861072aa8c911d4c2ae77b474f84187521d399f9875c58a3718daa7f14d173458ea9825e09624c9d8626c9e1504ccb5604c61d321887f61ea61cf54894ca33d951d809e02645d61cb52788ca53061c714395dd655d9ca102999d043c026005810d018e1c6018806a65561c763680666b361c30f8800a1224a331be8a3179cc65e79c61bf28388da77c61bb2f78bfd86dc29a0bea07e085a1b30c48359680da0275c4d770b49cde0c18d7506ac29e0db81aa0d647df1f7883d03bc01200a827e03b5f6722f9ca97d4df5207f59836609f657e1ca921fe80027e187a9860c076770cab60f35c2f24188fa09f5c072889f1e7708cb56ffca920e487aa3818da56b8dba60998e5a35c832513ec4fa86050234089ab270185d66ff50234089ae216c9c2d408c5ae16f9ac9407cc525854ac7256897a4078b3e3bd88e22108c921ecc07a2b18c321ec501f256901e408a1b208c9e062e48bc22fe8c86779c6e27795e073138c462a1971e78161b333c942205acbd6774412b21b812a05a61af69d9ac21089a357d9d97265e844e66158d763585d26b244fb13e9f6613784e260e5f6713e980213d9f6513ec4fa13f84e65fb618386ba1825e785027d9618313ba18186bda8a5ee84ea6b65983660843a10c9a05660d9da11099c52bed98e625890e66047e72be87e586ac74a19e920d869cc4218861a38088bf9867c25a28c5ed71b99ed5866c3c66e7424b0928271865c97e0d660c364f995217c98d57c6c25e5765e870978a313e4c2a23148f9147dc64a1dd4e3f2cf8e39360c2d273791f5224cd827c68e3e24d88910c7c98e7a142530c7825179bc8ee8305b0f3169b0d53ac9a253a5d732649e6d03bc9c203b5b3f75f9b3d704c8fa70452872889285203c9922034d0b2668d09652c99a75c4e1b22e8e19362c956652488f0678d8a223434f233834d864c65276f618f0989ca9862cb3e32461872339521860c4f25ea617f2ad8ad185ec3ee11d46471a6864585dc5a218f6173241890216a616f01d9e91326cc522d09f3e32646670338665781cb2e324434f0b49cde067834e0d2894278153871a1865648145a71c883fa4e14563020a0d90acc7220f981ae11a863611d85621698ab60ac5d7f23f9d7d85ac2e211d61672339495858c90230e42531688251160c57e16087450fec3fa15c615f3818e9d47dc19e47d615b077987947dd1f625088911ccc7322f849cb3609cde38f8e762728889855c8ce2838a4639d9cde0b48d75786ca0e7864d77213819e35d5f1b3609cde38f8e767c661530898c051f8c7e23b05dbf0989dbd853c7da83f614b1f889850cec6da0ce61471b286e60ce8231850c6ca1f55ddb7769d6184fc25e246613b1b6823184dc01e00e827184cdd8624c89b274546831a18682479612f4f08cea4f2612b022827d849c7a242d4e7313f99dd36bce7236b612324a82ba7615eeb1c89ee9847c08a0f04ecb3a48ec9846c2921bc834d025c9c209b8095845c4ee21d61130c1825a576610f30a9b0d842c41e7f3474f1d3875a67261071d49a11840c6d683960ff06e8bde3b04e4302c8401362ce42362834183edd765b660c325e895a2d1a0c183dc8ee21047ef1fb8e5d83cc8d252660ef2dea05613684f26d260eb2628331839ca1e0588331838c0fe11a49131e8891222147bb7bb8185025c7ba3bc9eee4e28095221c8ba221423f08f8de582fc8ee3014e4b067884e3928331403c49214b49972658c220c182661b4900d782c8be782491382f8911837c65645749132658a162445dab1c89da9799c10a79960db1428189835cabe1ef4d3736a8d35834cb722175ca32309ca1833dc4a21b9831832cc6233660c71be86f25224d1f0e4809e34760c3041884182fce3e39460bb020a08982ddc2e17b9ac964ad92a6ad9bee172993d6bccafa) (ReplayFast.packedGroup 6 0x1b8969a78c91550f0c75640b82323a985fe0f09156170c6e25a643c31d58ea650a875640b82321b8875640b82321e18ea61e0875640b823217f837239b83c234983060568c4240682921bf8d7a35f971a7699fb227585c217686191e0cea6283875640b823217f944a268903238493220dc8a461e08e6d4c8c75640b878608c50331d5902e7928231349de4a3494ea7461875640d903217f823240b8ea64a2de2e2d09e062e48bc62fe52033059c6947fd9a2110996947ecc4e2c78c9d2b1cc4e3118ac5381ce066ed9b1e1029abd381ce066a0841a6904e0710384326c14ac7301940a300492f2b19cc91e0c7564c983060a485fe39d8e7a737971a0d186ee6d087821b2837a24b83310b1dd760b14dd7753856d17fc756461823240b8e0647e920247f943a4a282aa0979db6307a13e09e8e5a19d86d262a8dd6749838217f93fa1678c52725520346182321d58cf24808e0650f902e4a482aa0979db62d08c1e72a88b609e86761b4993e32a8c05381c75640b9f6e1e48e0633c903e5a74e071d5902e7db879240c969d0f0c7563819321092ca2223e9f6e30c8d5632496ca1e48ab2023a13625c8c4e311824a0f08a85455d156456585345688de508569f28889b630c8fed5a6c37a1e1566b75d9de9576c27224a54036c8843a6bf53ff73396c54b7c37a1e043430d08e7624e8a454a3c7765c58ba1386c7a238651a70c1899a7c64ea70aa92893a7c9a67904e9b30c9e3939bd28e4a24e1334993f9203ca162034e0f7ca848232e4e074c98cea4c7423f08f877536cca1a7a14d2b2878e49349d3fe33a9401222c30657643c70f18889346c776756941d187ca221874b137689e712c3ca0e29143c35528cb5013c09a1fe80d67b28b15000d9a6000804e0f04acf0218ea11fccab278540a32b6842a028404f0138002130890e674404f00084c26699972013800213099da00084da2dea23a1ebc4b2614404f00084da13084b201387fa1fc976e5a799d6088818d189c9ba76043c31309971019c5ea663404f013800213684c2669806665c848e5db406700099a60f0804601584062a684da13084b265c969e7a4845a01999e266599c631e8ada39b9ce10f0c00213684c266984b20f08ada65c976e66580821169e9267199e217a85ba50598a26708a620939c6a189827e09c89ba0be43c31018a9a00084da13099a612c83c265c976e01980825a79e9267199e231e91a62c487ae62843c310183c20009ce22b38ea6349840600084c2669997266592de11681ce7f6969d2b3c4062a68b0d0f0ca9a59a406712c99725db985601da249013c00213084d6672400366a99a665b8b7a12c80027c399be0f0808a17a989d000d9a665b8ace66c8a9a00087ea1018b7a12ca23e88e80827a499be5058ab666d8c7a2c58e9e3818066627804e5a6810689040670198db12b3d9a665b890f12c9d311ebce9e381804d000d9a665b8b7a12ca23e88e80820f084b2669996e2dea23e88e80827a499be2a58e9a5a684060008ad22ad8ace66d99b21fe804e3838ea62438b15013c0561fe87ae242827e00c8d95000d9a665b8e9a5a6989e0009d1666c4003013840612c99a665b8b7a88fa23a0208d1a3848d2a66a82be00087fa66d98532ad9415346c04e12c99a665b8b7a88fa23a0209e9266f8a9636c87fa34699b53a6d9a665b8b7a12c807657799b62a2a23e88e9e9266fa1ee101845a66499aa2b68c7a2c28e9a0ef9fc2614a24b0819e1187bc4b201d83c1669c4e613399a5036cada028c0a287b4003036800202681ce78498517c3c4b22b294165e4e23e88e578b2b6a1ed5e1c07a78f576b462916633c919139bce6e2c4567731d8c7359d815605792e5243cc7a66a409312ca24289192de893976a2b0a24a2b4809201d8c7212f989e66c969a07a8caa66f890e7c38c4959dd19e058912131ce2464b7a24e8908c7232a979531ce2464b7976a893a24a01d9676024978212ca2422b08ad25cd890e7ca84068948c4a07d97862fb8bf65e4978a2b58c7246962533079f0f32c9f0d5dae2525da84b65d9625313884be65b624f89384ea12f99ad893d77a12e9769892c4b2824a2414b7e24689099a65db84d26728cb25db84ca65c84d26728caa12c8ac22b498a282499e27c38092674890e312815605792dd891c4b2063624312ca23e063a23988fe23e13c84da669623f66e84be677623b5db978e130976988dccf654256170a896153bccef20bd600780193f14fdc9be31493f5888e22275c5f0f0249f0d0d9c1b20d962330e283860a696a988bc13679f4a6b2718a6988ac25e24562272888d5630c9f6e32d808e78f4f0330c89b63c0622339182d2221621f0c68a0184fca1a84f621b0568d76350938d885c026061432b286825e0ca62132d2a1f1883c9be3c05e5b05683261b29e59728ca1e0569ca1882c72e5aa62072888a01880dcde21e435f0c6829a0db835d820c29a0dba081392c30605688c239261ff2638ee587ec4f25c361f7)))) (q (q (q (ReplayFast.packedGroup 6 0xce88fe27288ce1e4879635f906e2839f6e41e8f82263815a2918e7a3a38de22499ca280e906626f8b3e20f80be07e819a1cba2328214d7f0ce87927db89ca74088fe233879633c8fce4308fae5078e7a3a38de22499ca280d89be2cf883e02f820215f8f3241048e72a488e5339c9be20f4ccb1008565272c8fe3cb8a0e22f89ca332831a4c287063c29df239e8b1a1e48a7e00f9f6e1b88c4a1aea04a16a9d727548f29332cf2e23f88be1e48cca7378e765079f6e3124ccb3cb89ca73a8f4a3c49e4e3c7901a3c349cb23f8f262728f1222f87927db8c4a5078e7639e9cde5c68f0e0c18ba28408f1e3c687227b8a1d9272dd023d28cf23c9489333c8fc1223cb4271e46eb0979e710cec88e0ce8e6e3f890a623f833a22390ba1d590ea1ba837a81746eb43e899e1f487ea2138a2a2c38e7639f9cde0b49f82221819a2e986ea41682923108cca45446eb0088a722999daa7ba90062d383ca660433b23f888e3db90ea22490ba22f8fa63778e7a5c6a1f63f88306283825a0cb833a1b4903a1ba9089224cf6e42e88fe22390ea22f8fa63778e7673788920dd8fe21b89d95224d0ba23f888e43a88be0e0831a4228f6e43a8fa63bf81b21cb905a0da828e197895e36895da437488f2248fe20c689ca0668f421cb836a257a08643a888e3db95da3e9838a42e90de1b89f4d272c8923f88f422238f6e43a88fe233972e3cc8fa642e8a2240e8dde0569be64378e7a0979e825c684ee0c948933d0888e3db90ea23f88ce067828a3e983063398ddd223c8fe00d802e69081ca3f88f4243a88ce0678fa60c183422e98d7e0e1889243a83422e9828243e888e42e489324e89420a489ca416834a8328cd243e43432848306233819e2248d820d04d7f3e98f42008803635f90b9690d0ea690875643e5a434c28cf24224d7f0618d7d429d6ce429567f3cf8f6a008802e04488f242880c659f59db00880360618f3e3e788fe00b837e0728d7e3f759d733a90a9674ccea3eb59bf33a90c166dccea3d259b333a8fdd66adb826d584de69859a733b90f1668ccee33d90f1665c36e0a69db926cc9b2576c792008803e28895d9664e126436596f0db836564ecb9e0c058d768fa05d427d04e42756e75b9993a16e85ce635596b39d8b0d627df6e09f58572e78bf950ad42a69f9a5e12f97ad614c9723255723408942e6fb9a4950bd0221779a49434c10a2d2a075433d72221e50cb17899e541cc79241c50c74318f9e2868f8d431ca1228280e142bd0822319fae41e4d7f0678d7d41cdf6e3f547670a687652c3c8be2c34db333c8f9e36c8f8d413c8ee7974fcf1e49f6e4384f8f1e49f6e43640e31e4802200f803600b9f6e0384f670c19d7a5b648ff3e3942e41c88fe3d9879243289a633c8cf628490d24339f6e42b90c677c825e39f9d9e79c8ede41348ff432942e41c87923e3985243388fe4138cf243487667db829a431a03e3f348ff61490ce271942e41c88fe1e5a04e805585350b8cf641c57d326e89295cbca3e0c69d7d50bd42e4339dae4348cea43256e764e96e616d85ca6b2542f50b9e4e41356cb119a18150bd0ca50b9cea434542f81196ca3d990ae50b8e767378f8e406930a3f356cb431898e098828e19482ca7678e7e42b942d50dc3067b4901929bc30629b887950bd0c650790c950ad42a13884ca6d4542b5fc84b65f654235e997d2133981d502df522914bbb27c8cc12edcbb62948bb94c9c4fe69d532383e8325468c16205591a14c6c22606352931518779469c1f2166515b5fa97a612d97d1455c24a09e503f2d08bf940cc65209698a940bc37687d4edb2d08c053a9c40e6ee4e6f0a6836e7224e17230a2190d6c29a06c8359344ce0a7e54ccb2768d1124fc67609896d9223ca1e0c18a2e21388c26f0931a223893e35e8cca3854e133149e2936cca1a09786fa28c876a4694d7f056972d2d8d38a7a4492f0e8839e11b48332869dcd1f9ca1e05683067989c7d1ecd1a61da8db11adc6b61f940df26487a222e87d203745ff1979d25170c3063b643c30239dfd0c0c75617f83c22718302170904240f9de60c088320f09db60aa430320c83c23a987563078c320c085c2456943e0999caa61488ce237892e50d45c31ec8ea50c0cea61d58b620c085c24104b633a98756170903d0c0c3c217f89c60c091fa5c743030f08c3230788323a987560c088522d8823233c943e50d942e0999f652d8c30227b8b62349c6e233049d70c187d65b883450c0cea617083c230c8c1e20c8ea61d5943e099831e2c68e7a0c08cae50b88320f08ea617f87565a682aa78b9e6e87a94210c0c7563a9883230783c230c943e27582660c78e5a35c898e3498a020c08b9233086ca3b94d271d58ea620c85fe0f089c6241a07e4c987d61b28b9233049d7099831e2c68e7a2638a1228d943629188be50b45c333c823217085fd20ccea61d592921ecccf246182311e0c9c67328b3e25e8c9220c87b221043c30f0875640b82323a985fe) (ReplayFast.packedGroup 6 0x816419f0bb82ce0cf80e223f83761a583060d2870676b834242d8f3e676819e2308d760808d4272081fe15e8ffd0d0c3062688a121a28a4639d99b60d0a1560d38cd24304707420906e3c989a285543770dd86973e09dae6748f9d0ddc37642d906e76b99bd0ddc4b27d783061e4802229981620dd96ce20e88ee26c9e8a0f2869622f8b0e5ec8e7a5c6a0e613797f91a5c02200f827612c9f5e42090da3da86e2097837b5d3974213797390ddc37622f88ba428437705884b27d783061e4837676b869628894ea1c1871e43699923b59782097837a3da471f0588e2e33a90e11c1d9d642846971b88162287884e3308b7a21d8e3635c91710ddc30642090662688e2e3b4907a288a065080c19e2138a1e0808d763928d42389a1166e7434b055a0610bbc0e21d599a10b3c2ee1a58f6a0b380e231b802229f803e2998f9e0ce90da09d825e0d290820dd872630e8c22658876264943773e78f6a0ce90da09790b626b90568778d525c68f3240d86d6810434b03882ee1a58f6a0b3802200f833a09d8f9e436825e0dd905619b831a1b8972e28190b626b88fe8779d263548c1e3789ebe3cf88c20d243770ce90da42d8f9e31b802229f80362999d4a0dd8c3a3cf8186308815a5d84703008802e04480360618f5a41b8f823c99d4241946df26081211afdc321d89bbd1a5c6960b3930a0bb80e266990811a5da3e0b342ef0bb82cd1a2c8ce22f8f2d0d2c8fe213815a38888750ceca225cb42ef0388c6e63580e233a930a1c78fae3dc902e5cb86e24308f4a2889f4e43842cf0388fde66c8fea76b8cf63f0420323088ba3ca411b0c18349038c11a038833a3f7820243c9cea42082ce1ca90563e3a03e3e742cf038833a0809d6e43c42030388202420811a3f7833a008803e3e3890a1b88f9e0bb827e09982ce81490560a486fe42d8a6e5a68f3d0bbcfde3e790c63daa0b63f786fe79390550b3c6e227a95a21b6a1da40d4203038811a3f7833a3e782ce08090550b3c0e20468fde0ce86fa0b38db23da42cf3148722814961659886723ff420380f8f8d046c0e20ce88fe00880362998a3e04682023cf82ce3da876681490f241586f63e790b606188c2056872e3cc984240d88f24348ffe0f283b25eb42cf038811a080874a0ce82b60e28f9e0ad8f3e008803e00d8f8e242825e09d90b60619eb9080c0e2420870608086de1de42030388f9e1c1930a0468f3e008803640d818205582025aa89820388f3e0ce88fe73290a2232967d080c0e20468f3e3e79036055802200d81820ce930a3da870600f8a660808272746825a5d08f965d7857a2fa855a11b8ffd080cf9e73a90f23da802200f827209682ed046c0e2046902e420411b87d833a03890b60db8f6a3e78efe415865e0a38f8e342904e42840e30ce88fe038811a0808a0e22f82ce1a2904e74090aa2678e6e3bf8f724188fae77c825a2c4468b740902e42442cf0ce80e204682020b38cf20c68792008803e39b872e7af8f5a3e09f6e727907a09d82327d7825e05882ef33497510b3ccf223f902e1e49f6e413906622182d242b42030809d0243042030c68cf27af906d072c10272f411b038833a23f802200f803600b904e072811a3f28fc6774899e3fa8b0e39f9d9e08082ee33c9e4e3f042037748fea22487024b78f523a78f75046c8fe0ce80e2413909a0728a2a4619dd20468202419906e424904a1f4899e0a486fe3108b0e39d9cde39789da77d42030ce80e2413909a33c90c242a9062283899e2918e767378ba23eb411b774904e08089a60a2811a0b38cf243090aa2c387d239d9cde0b48eee0669da90b3c28a33c90c242a900a28380ce1a282cd046c28a26982b60088a6600b906641b87d22838b0e39d8e7e73782d23878eee0669daa7ba8ff604683ca03386960b3844e11096b1080d04e0088a66080906641b8f5a267a0520a88b0e4078e7e3fd8e1e0f3953657c80be2c08695080cc52774904e1e48cf23dc9f6e8149e2e80d900a19c9665072d04e42688fe2e981ca3f29d3a3f141cb4138202425899e42681ca33c906e1c092de4318f8a3d88a4639d8e7a737971a1af42032e9904e42688fe2839d3a08087024b78f5e77c8e7639e9cde5c68f861afc25a8509d95080c7927db8ba641382021af82d239d8b0e507899e42746bf2e9904e2218bda33c90a9080d06641e88863a0941d07ec99e22182d265a40e30ce86be03841cb39590c1038c02e00d81ca27288fe1e4879635f88f226f8b3e20f80be038819e41c8fca233802200d81863dd815a5079e823a38b7a24982027b58fb215f91863f040e323380e23f29072283898e3dd8a460568e8e24981f9038c7927db88ce038941e3778e763a38f8a36089262e981fa055985640940e30388e1642c4ddf38588ce5078e763a38d822498ba64e3815e6158f7935fc8ce7978d7e067985e461838535fc79200880363f290723f187a2061984a3dd46bf0ce8d7e0c687061b886be1ae8a7e00f9de216a4d7f)) (q (ReplayFast.packedGroup 6 0x42690cd38bc00239c8e2e677538f01b819139cc00266e4e2f12d9989110ce2e110998a138978d38bd97239c976d133ce2e133532301d95de7a48c912d8ca2274c8b6124cca2224c52df099825a490528713c9b4549bd26e63f9b7a1749b6549bd26e64285b66db526f17a85ba63e51ff16e91eb6d897e213c9b91392ce4a12f84da6484e4b5d084c25d64e373928e352d8cb62760501f76d8caa42744cf40784ce13f9a4d133d79e13397c9433d0ce69f517381b9171465d7c212f9a6d460c032006819145cda561309ac5456d04e13098e9454ccaa38b513344c956245484e659585b259c515358e85b258c5133802913257e84f2574513316c84fe59550fb2d08479438c8da4f650df43790e264485ca6e550e317885b264350df69d9f76633418300c801a06050db83990d37298b0d40dd0365fc50cf6f884ce6d450cb04f8d95431c5ba57550c30b8807209c50bb13c9635415c57a5e7447f11f84b641550b70a8919542ccb1e5c743770dd9a7542bc4f26b150ab12f98c9429c5fa64484b663f50a370d994217e9ab9427cc2630b8b42868509b4269aea12d9b8d426c4c27b650972b29415422dbb270c84e66ae4f5f4228f5e64c508b16c85b663750731179d11416c7a22349d3d415d05217898f61339921414e06a6d2504f64198f613998c9410d8c632a98c140ec68609689ae4c8503761184e65eb442b1248301105c41647f9999105c416681840e6614417105842a65e45ef17b99fa65f85e262b45ef40d997a17b98a940dc5d6176989540bd02e10f844a6a1502f6ee84366b04ff33fca20d409c8da507826639e971a79650230bd82ea0a68385407ce2e6a29b5e13298011adc6b6190500b83a877518ec30618e5007401900a69784da5eb500b13f84ce5f650076119aea1329b8d3ffd42213684fe6954feb71c8d953f2cfca3fa9baa16c9a8d3fac5e616e9a713f8d7e616e98053f2dbc669d85ce6e542af0ab873a7884fc71b4826646c8fb372b9d711eaca9a01787a919bc66e4799cd247b466f3ec93a219b93c53ecc65e73493ad3e1d4925388cf25394c1b3098c19347c04a347451b2b0851a2b44f7b13081de04c9d1e1634f77357893a8804f733e490513dbc2660969221231c0165a5466723186653dac2624b04f631a1826230899512accab22ab9d813d7c5e26a64f531a19f093d2c01a0454f432848eb13cfc08a7704f2f7e883813cac5267a783013c7c52a696830110bd6de10b9bd53c6c9c644c4f131cb9e210d5c35608683853c3c77249d4ecf2a6891f2d4891d2a9c4227ee450714183012a3c15214b496b2b58a8e1138c7a2c243df106860e2b783dd09dcece571896a5b28ece571890223e8966253827658b8aca3278c3909dc96a56b827656485ea583496b5838f0e3b395c63c4959225a956602085167a485ea58b496b3b395c623e9e26580953a07a896a5888ece5718f0e3c495920af844a5868aa621b962617a8caa58b496b54e8ece5718f1256482be253896a0bd96021128f1a3c7845e5598f0e3b395c67448b8a146961a589886e47a4f1f3c38f1e16d96093c7c902241896625a864616a4f1b3b395c62ad8f0e02085167464f0f3b395c623e890684a96123c3960d3c4c8fa241a1293c3c5da564407b01ea0293c2e1ce54388be54c4b131fe8b113b3cece5834eef02681de035452f14b83013b3c5d617885e6584959258b8ed23b395653b4c07e70b4ecf1b98caa0c084fe589427723e890601c82e209d4ea7253a0993a3cdae2ec4e831fd886644e8b464604e5f12e9839135c4b21308ad25cf44d31348e5e5f284d65fb4e5f14084da6d344d36009b5e1349bd9392e0ee81584be6dd4e3783b9bbd38bce2e13884f212f9a6938bce265ee84b65f74e2713084e65e64e2313884f257d4e17745a0b27604ddf179a15d360cd8252e4db7177869a5b94db3264939d367c8d623491b5360e23654345df3b385de59198da179995d35fcd7e692902135fda965c845df3b3964617585de63b46970e386967144d772d69fce7488489316cc5a36d4d4349b97f52f0d15a2f09a7612f9a552f0c4e21329b492daca1a82d4b130159bfd2a9c0567e1470701a8705037ca160374a6f266a22928aca9a874476f1db9a1104cc4c204c4a0f266a13d281c8522f049db1479f59052c14a83445a77a985a50fddea60fd49cb1b8a14526cc9ba4a1481f20787c1249c9a65b648ff0419ef5232cc5a843468319e8681224c08a09c48873138aee7e8487728490cd20fc292275453701b9e1113ec4fa14d83011cac06e04f8222060471f1d885891c1caa6367838d1a5ca9e719468b1a98b69110c4e613c97650dddac613c97a50d2c3760d2a1ae106842a6a143770dd940210c84426c2437768d9a2e1139a450d2c40a1058ea50bbd74a5d885ba5d142cf2a79f95080c5ca432419f1629d2a0f740e306782ee03882021b8834a0b390350d2c0e20bb819e0809dae0d08cea41043431b882cf2e78bba6d642034208756) (ReplayFast.packedGroup 6 0xc045ff17f882763ba03e48445ff47685fe4cd47a747693164d8a1e64d6439b1bd86fa4cb400f0e6800d1e3c15a0c2478b2b5878a239461b19286724ea430f0c681ce0c343af54e879a79480e10e6c39a0eb43ff05891990ebc31a0c3c74a1cb8f32241a0c203894024a28a5e2e484aa0aa83fe0c3818e1d790050e6c90a0db81b250788450d4d0d20c9430f500928a2978b9212a83fe0638ec10c2cfb20c942c33078ee5003c756368800e33c831a1d2875248286f66158266242827a1cb9941003c7563688cf20c6874a1d4800d029d7421d89751003c75636886d2266825e0d4800e19d80a63078a0e2098e5a0eb8d720c9815205893fa1b99ea9029c99a0978a1a64893fa05883263599d9e39382c22459d7202f879e51a8b3e26f965d003c99a0978a2e28688f617f828e1ba865e31086f63428a6e3538d521f2894a1e28aa21e98dda3be971a186a1a60e6832e2738c0e0298ae20c3830a335800e2958baa1e34353242827a097874a51c86760a386ea31086f63538d523768efa5c699321cba1a627398b20f58cd60d4a08d368cda2492826648d905a4099232441a18a3079caa22f88ae48e4da30c6874a1d486d2657826651d905a368946e40991628628c1e86388be22b9479368c28e1ba865e29b8da235488667d0547751d874a17f8c1e3289931657c31a1d28752657593f1b9993d657c26652285fe1ba8c1e3548b1a5429d7286294f1511d44615d93ed1adc29a28f89c60dba07e1ad831279d595348d8fc648c4d6f4dda03e5224d1f1fe8d1d241c1c65f748470a689c6757917286d88451adc29a2718c5235b911a665890609386b51d4c73a1d458ef0c1899a1b498ed5c9c2a231497251bac99a1ba4d0b0a3865e34259330c6872e77b59231b99eb563ecb4682f465b15d8659200ce922df47d31f488ba20058ef24f9d7646c58eb1f494ed29bca1a77a9cee29b56ab1cd8ce12ddc9ee2dd4123048873626096a91b1c7360c686c5637ca92036452b14a8f6e14c585f61799f9635c52a82e853114bc4ce14b585f1dc99c9615c64a48251d3242827a1d2838261291d2099864a62a584b097867662a584715d8775610c6d23ddc30646c8f763b94be72f980e2758465b1968775600e03e48257fb19da1115fdd1861d597f380797f233b94fe54a57f3549952f33c952d5f8c57e36157df0a6a209262c98a0c957db1b583015f2cefe4da48532148b755eec01288557af3cc830127fc1620c046bb27f86b95e6c9ee32f4a7b29e80415e3c1ea671411301b81111c5c7161de578333c92f94dbccf24db576f22c80e15d7cede4be54ff5d78cf253f575f5348cea535575b0968676650574f3cc943d5d1dd9a2614e9f39f9d9e3a7572f75d87d553fd4d633d952d53ec1560c954af09e90314e4d39246194ad4e4d4fe53e46df1b79391540c1565cd54ff53f8cf254054ff53e8cf639594fd5c9e17644646b305286b15c8c6aa5b4c14a2804e174e28e16822a1315b3ca3e85ca21d1d1c40a6c645277a785261d147e32f387e15acc0768274f6f0209dc13dacf6e3da91c15a6d71e32e48ab0db88a922bc1b623a88ad4e8d71e3fb48af1cb88ad478d3a219d864a47853a34e8865247956976509aba1729bf122bcbde22b560f6449bc61749b9547bc68219d867247b5423583a0053ffccf233d90f53b0cffe6dd94221329ac522acbde06d88ea22a8ec227fa19559fd69633a94b6528967e534569752994d652e967f234880959ce12e4f1560f33d8cee4fb55fb4609f25559d566102841258346c327c86c157dddda39844c766a95fa13195f557ed5fa6b4566b5c98301599d65659184e6377565716c85ba7ce50ab5ce90aa63356475e89a7213c9aa958dd6367cd563b7cc9f2d58dd05216d847d58bcbc258b8fc958ccb9a7db9d9a023858678f562f16c85ba465562702096238249e9232e561b089997d585c0120098191584c09e2b69ecd583d6de13196d1013c056013541f1e6941d582cd5a16556031178aee39055fb66a84ba6a055f76e084b66f455f365f99ae12d99c9228c7961e688a203845030898785134c4d20c044ef57c85025fa84ee607450314084ea6ef55f36eb981613c9c25576c7961e680e223a95d92c8cbd22c88c014e3c13e4e355db2f788a1575cc2654e55c75648a8556bc54211b536760a97f213797ad4d4c54a1de4db32e9935207e9365285ca1636c55a32ff8ae630155932888c2a32f55675599afa12d9b01559c4de1319af5507c79650780e154ecbde038a02153acb9e7be515b0c1828a59a832921dc8d221d4e5f4568e5e644515b8298e5f45685da397515b64585ae643504f08d854e2ff4e5f16d9b99134c4d2413915a12f8e5d456d04e6e284ea5f7504f13b84f213097d511fd04e11f915a63354e709ea13670154e323ea205507c8ea2295173007803a09f505345c9051500c9c647e971e78190294f6c02a004827d4ebdb966a484e66fe50534149a754e7c07e02096e5433c9ba2d8509b))) (q (q (ReplayFast.packedGroup 6 0x1af459f029875654c86761b4800e5fd8a221d2831a64c872e3cc875225782a60c094862d89f021bd9c1a32a90890ebca6629f83ad124c6e60c042b303f82b10c5c7961e6976d0bcc29a0db82f1042c6f236140f316e99c1029c0a603c89b62888c323559f6e4df9b121e4808e0428c523c6858678f94e5042cd56095810a0c58f0233c91aa41782a90c5c10a3c082aa33c8fe50aadf6e1e4969d042cc320929db63c0861a0c5a0c61b48c3276d9f6e1e48d560958a224dfa1da32d89b204296322cf85860aa8f390c5df6e1e48fda5a740f3029800e0c58cf21b484921da873e3149e2e3e4859e0c1874a3f380f24f9476b16783161248ede33c86d249092de168d72e216459f1da83171248c521d28f8e4da90d61b483063b7952a1be887a48f9e2e4f880f319c8f1a30794020a889c60e6859e168911a0e19392287831609580f20bd487b1b4a19e211ca1e4e444931248cf2124876a39586d20c1939228494822e88d7a5c6a1020cc830205484151dad3924db8fd23f59dd205a8ff236c44931d2884621e876a50e8b9e64886e612498d521ed0d63e39289211d47e0e0827a211476b1b5936a51f93e21bc8769216c676249484740c923d197c6f24a3458303888ea228430f54e8dd509bc8ba358410b0c08582055898a1dd40a704280a6003865e09b830e33c833a3dc87090c3c65e0c38c4909bc65e211829a355826a0ce826e2094847312865e3cc89065f7819a33c86d21bd943a544857e47d8df23519b9e4e447e730b95d5197c7be197874a0e29d4a33c947d197c65e1efc33a1ef8d55197c74a0e28cf248f865e1bd87e5209c31a1cba0c23c447e71cb99fd1e0df6e1e48d5630c8a224df963240f410b029800e04287821b28e991e0c7823558a3e23e831a2888a022129f6e1e782561f988260569c767598325209c33a74090be1c247e70ce9d023d187091e0c33a74087811efe1361c241c309a826e070410b3129d024e4952a1d2810a5209d4a1ef8389042c8da740810a49087bf24197de5d39516066857e6f9410b2878e9e77c40a7029800e04286eb0ce86e9042ccf2042833e1ef410b1f98cf20c6810a48f47e70ad827a1bd872e5d647bf5f2947d029ca3e0039d021ef80a623e8a2230c8d56092836e06c89b232f8cb6040852208b46eb3559f6e0238a2223e870a00e86ea84d40a74e48e6e49089a619d827a1b492de1f99e725209d4a1c99dca082993e27f80a51f9cd525c68326058993e50f47bf3f3952a1e0d0ee1c2cd5630c8a2223e8a3e0c68cb655296311bac29a0db81a228f831a22a81aa2808a7a217463f0a6836e78d435f3e4a0523ba435b22980e1042c36e0d6400f1b4835e33c835e0038a1a099863e4dc830663b86fa5be91b24918f76521971a3078dea64894425418fc653b865a4fa83e62d1810a11d465b19c984518fc00e099831a1cb8f32510863e39b89065f791b6546819a15f81560c98d6a3519b9e541463f003890a1d292461d4827a52186f65d6435f0038756286874a54c898e09986d20d7937a1f58d665c68e4e39e89162918d823c287a240994f685391bd0d7c75600395321b482662638a1a3cc872e512835e291863e39b890686191bd18fc7560038266242924e09e86765d68762644435f1cb800e1d58e7a39f971a767832605591be0d78efe49386ea52345ff1bd86fa4cc44af1dc9c19053c9c279940ef1f9950d003c14e00385fe33c80ee1be830609986d280f8f7646c8c1e357971a3c699227378dea4fe947221e81623f1893a3b5946a1e78b3e1619c8618698464ea44172e79ed503bc4ae03b8c527328f1a307839a1678cf2286935609986d219c8992352439b0a88c521c8863d03bc0ee12b42ab25e878103bccf210189c6286890a1d28fde3f6839a4cb82661b494022e482aa307865a7e88982259897225e870a26493561e083860bc80ee82c9af2105478304088ee87c470b31086d20998a1a2468ee639189e23be870a335465b2e4932e0e684062cf9356264891a3968dfa196931e1b9849a14a42ab6488c920aa8b3e4d781620c2935512bdfaa242874a78b84ae0e18fb645c8cf23f7928912bddb678b89822718b4203f892e11e82f67a58cf22e78fde427414f17f800e1d5814d0b0c69e1a8863d053c7be3148f1a7328c1e1e08306209898e1b482c23c640f3039821208780f276c832212b885a053482753c82661b48e891e0c7824dd47bf1b48d6e1e0830626389c680f8ee6418905e30794023fb8b9212a8bc62dd4783099936241690264d6912e23b87811ecc0fe71b47a73138c462e5476b2e8971619645ff0038756242874a17f838209e876a3149cca1e986fa1ec8c1e76d99223249d122cb87be2be85e636d90a11ecc6fa61047a7242827a1d283826128cf2475476b47486fa1ec8cf260045ff1da8c5273285fe0c198ee65445ff1da8c5273285fe1e9476b20991d117fc90a1d28b4276d827a0998c1e17f8c523cb98aa1d7876a62c98ae1b9869e4108002) (ReplayFast.packedGroup 4 0xc68906070951a094950623082ae866809663a40ef01082ca65b831a28f800e23e80a61688ede07f404300380a603b804206a85fe2888cf2876948646d93721b483020c197e106ac04203b82ca00389ba0298a3e33c948646d864a28886f6876830270481561cb9819010c0ee00380a60108a2233ca1da521937251083062e88d7a5c6a102541404303b8cc60b2800e26e80a628f829a0c6836e06882f231a81aa7da826a0108ffe43940ef02986020f187564de948e46f86d203b43c718082ca00388fa0298a3e0c686ba54c81ff46f8a22280884a28480a63cc97de241944a0669522055857e233940a07f89360f146bb003861b0c68736830833a7e446030b2800e02986021d5937a52383062e88d7a288a1da5c68302840950d180c9ba28f829a0c6836e46b81a20bc8c6a06a9f6a43d9dc5168c0a61d5953109bc84e09b400f00380a6549875654b42cb029875680485a233c85a20b280a64dc86d20968a322879505168c2ca1d580a654c937a1b4825a16842cb1d580a60b2a011167cbc670142cb1d280a600397f6288a1da0c0831a23e8a3e280859e269825a19d86d264c872e1d4895e0a182a60b29f023548c1e7df971a37386021ae832613f8caa)) (q (ReplayFast.packedGroup 3 0x3b78a22876830205582ca26e8b621b48a1233c937a0c183325c68e7a3d094f660893f206383b25d942f34dc86fa54c41ff56f9c125df411b003874a02980423b78a2287683027c788ca1b480ee0b282a226e88fa1c8811a33ca05e3ff937a46f8306543a10235782d207f952206e81ca0c341ff43689362679e0a53d819a23b8b220c3411b00380a60108ede288a1da0c09f1e23286d203b90e64dc953254e83061be95068408d5e5c69cde37a811a196819a76a93e9072ca36319a14906ac1ca3bc40ef0b2804265b80a603b8cf246d800e288a1da0c0857e43990ea772819a) (ReplayFast.packedGroup 2 0x2cb27b8895094ced214841ff145818d06adc721ee411b54e83fa0c340ef09a8251010c9ba06a400f0b280a61d2800e26e804203b8ede288a1da0c0811a07381560e183320bc872207f433303b874a04681ce0e1800e0298042)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(3,31490589),(16,7755219682797713),(19,2165426927223971337),(24,6909078241572869),(25,8596278273656853),(30,31865277065),(36,22859030573),(37,15146926027397),(40,4229353632452111),(41,33451704861),(43,4439367835569164935),(46,26757124263),(54,4229353627995663),(55,4088545417140809),(56,105667),(58,3500750621911618697),(59,28636426899),(60,12253572395568),(66,2291114748952090),(67,11565311006345),(68,7047339142615686),(70,4367519833258804366),(71,13766483845257),(72,66928270),(74,2473829706062095981060),(75,3908838338076685),(76,20493046666767),(78,20841568900),(82,54105771),(83,27835847321),(89,4829585862192536068),(90,66974415),(92,14315832778760),(96,23124058253),(98,11842739051140),(99,45162637),(101,156453),(103,1839724165220814887),(104,11016496292491),(106,4006951903015018637),(107,6836920374337156),(112,3843903804640930447),(114,8142461599575702),(126,7572182309449),(127,25410478221),(128,23932717589),(140,25814925356),(143,600638190020214928398),(146,65383064),(148,16316361943693),(155,22962928652814),(157,55399466),(158,55652501),(160,66968769),(165,17132664727699),(170,65383074),(171,3501243204868056196),(172,1792636767389073613444),(174,32935873156),(176,16930406487702),(177,10033596720490504),(178,4313266633564828810),(179,10281332988987913),(180,211791),(186,21515020424),(187,8597238757468172),(191,17135753573000),(192,88108),(194,1533938094539286540),(197,62490254),(199,23380216818196),(200,13353362459780),(201,19524392069132),(202,9998206727893516),(206,55936671),(208,98989),(209,19662099985430),(210,31182112809),(211,14537822081400337),(212,896255139508603070476),(213,14388190593679),(214,14320815146638),(215,1177920686343361721344650),(216,13078217176206),(217,24603868817),(218,13078081645710),(221,8314800612334116),(222,3392487346090027020),(227,20075359784997),(228,39487557129),(230,33468277913),(235,26626311327),(237,34279888073),(239,199463),(240,31327619733),(242,15691170269828),(243,30645766788),(244,208749),(246,20210784423430),(247,10351840919839271),(248,20217226874374),(253,2198664035711895280772),(255,5073152697966605),(256,15829951401606),(261,88716),(266,87596),(267,4185964470067024423),(272,16239850231853),(287,8315216174537236),(288,32928518309),(289,923491852253352173572),(290,20492642702858),(291,25411275405),(292,96812),(293,16036109831814),(295,187185),(297,33350342356),(299,6697958698940465),(305,7331291516149805),(307,16240656586797),(308,16243074618508),(309,1078270508649607589013516),(315,16243066171437),(318,31724750988),(320,14388324016781),(321,25412061740),(326,31859231381),(329,6626366855387176),(330,8319548729414824),(331,31720032396),(333,11839114910345),(344,22994559117),(352,62490257),(353,33484826825),(359,8425313651754146),(361,4295462238952436878),(362,32528492178),(368,4087236379032089),(369,23933807165),(375,32798492820),(379,25276006548),(385,1967305861525428264),(390,66955935),(391,17552105896098),(393,16797136160921),(397,25549431974),(398,8326480936477),(399,7507624618439313),(401,8668368123808918),(406,11263474171664937),(407,1173050821126929949),(409,1750639056302920217),(411,4474338759325807144),(416,13216728019513),(418,4313724856513952435),(421,1381111266239533025348100),(428,7826077128425131),(429,2300445528026483864209),(432,29711492266),(433,34272269471),(439,66928799),(442,33476132497),(448,3609753870108008512),(449,2678969353654309),(450,17139789022367),(452,34276210871),(453,50690207),(455,20899189512232),(458,14385500985993),(460,34285388962),(464,15147331823685),(465,3392551656247022117),(467,25550733377),(468,13218743137432),(469,255),(473,17556937981593),(475,13081975489073),(479,98976),(480,17143149449890),(482,1108862198616331407394),(483,1533938094539286545),(489,8777914221419170),(490,11407237199202829),(491,31316056621),(492,7612422758410385),(493,60140233),(495,33476132504),(496,28506688169),(497,30654171780),(498,221977),(500,3665026476184084),(501,9999035523676692),(503,8178677567555720),(504,31058633358),(505,33484562082),(507,1951427411780842859825686),(508,31325260429),(511,3898583485611839620),(512,27021411928108),(514,2093475991198667276),(515,2093335253306581512),(516,4439755275993715350),(519,28509047465),(520,61180553),(521,13352958502020),(524,9998210889430041),(526,27029230225),(527,1749582217047980564),(529,28478580765),(532,16386972556970),(533,23123008132),(535,31461054090),(541,896255068865249950230),(545,33480855193),(546,1587452352362983956),(547,65360501),(548,22185847442),(551,8319482835574927),(552,62496963),(554,27824829073),(555,54345361),(556,16383071587470),(561,39922315),(562,63810231),(575,14870436729489),(577,54345369),(579,51726893),(580,2183831177381321289),(581,11969020535539732),(582,11970670340647444),(583,6561154026616150029),(584,32935062162),(586,15147331848340),(588,32805062804),(591,9857682924387865),(602,12674429056479793),(613,8326482247197),(626,5122744323014931476),(629,1749582213826227220),(630,31853726349),(633,5138402540597580826),(641,31595798217),(645,23380213668425),(650,11407237869474308),(656,54366879),(666,8989152117343385),(667,2995352075776534),(675,16240656537613),(681,20217631886863),(684,16042431721685),(689,4494292636231894178),(691,7826077126056077),(692,30646815381),(698,8742729321386152),(707,24202298039885),(708,7225763712521),(709,24755145314344),(710,213845),(712,60661961),(716,17551302427810),(718,4494115958587740834),(728,29046954149),(730,5849485163033),(733,16386972564138),(738,51728549),(741,8530935482505890),(744,19662508932637),(749,49156775502),(750,61962395),(752,11704359481389),(760,17554119163042),(761,17556010027170),(774,33484826290),(783,13237654558650423),(786,28491950096),(790,4457805617201508002),(791,66966247),(796,17061789063693),(804,65399016),(806,33484271273),(808,65398935),(818,4295532332010000518),(821,13449173917031486),(822,66972910),(823,130806),(824,66968766),(825,8776878598490248),(831,20555726346280),(832,20280848437264),(833,20149464254508),(835,5478632319866641933),(836,10386267629963785),(837,1913118077396995599),(838,896201130673089572912),(839,1893942319187499529),(840,203529),(841,61978817),(842,2784864855931409),(843,16860746438821),(844,201485),(845,151309),(846,203625),(848,4402419562538360844),(853,65383060),(854,185137),(859,2346020685692190097949),(860,221981),(861,2001149307240846345),(863,32798500004),(864,17488083483724),(866,65392839),(868,201509),(869,23124581002),(871,8735636010080841),(874,203559),(875,188199),(877,32799279252),(878,24064895629),(884,11429480550953),(886,211767),(887,8601228505281061),(888,213837),(895,1839195711235432463),(897,14315974336553),(898,151333),(899,25278107813),(900,33476931241),(901,7755433907409061),(902,850138490570293909512),(903,215881),(904,8318033647131149),(905,3068227619003849228),(906,215929),(907,16240656597037),(908,217933),(909,16240650252333),(910,33481125529),(911,33472999065),(912,15829951401615),(914,8313701097821716),(915,215893),(917,130809),(919,25279670320),(920,8988401584932002),(921,199535),(922,204673),(923,41759377),(924,16240655489578),(928,2151642612653684169225),(929,220001),(931,20287171644494),(932,201581),(933,15965241806889),(934,65383100),(936,7826077119486596),(937,29584888986),(938,13689750181400079),(940,24202299085329),(945,44911245),(946,188269),(947,12814753950095373),(948,55388813),(950,33482186921),(951,130743),(955,4758337853920645636),(957,15971963998916),(958,211839),(959,48053905),(960,66974421),(961,19657938711054),(963,6766951976423452),(964,3500504126223623300),(966,33484271257),(967,16243074091068),(970,25277581452),(972,88735),(973,66945724),(975,31316855445),(976,24202294082065),(978,7048439057683078),(980,19257700396052),(983,6697284814273593),(984,16787448310297),(985,850137609374258180628),(986,14594338750485),(987,31316855437),(990,3838469593898505),(993,17481641007176),(996,33468270233),(997,4257178474545162252),(1004,19596479599124),(1005,33193800340),(1006,28361962132),(1010,32795871280),(1016,8597237661982732),(1018,7826077119490701),(1020,17556939572386),(1026,435058354614027574064140),(1027,31720818828),(1028,14313148390925),(1029,66967784),(1030,19670830431773),(1031,17137237578402),(1032,7613039084904584),(1033,6677217950225),(1034,33484826777),(1035,15964957594121),(1037,4258094367735568908),(1038,4261436359717388),(1043,8317828453439624),(1044,16240656543789),(1045,2959290265536307724),(1046,6677217972756),(1052,31317905061),(1061,32928516749),(1062,8316591373581357),(1063,8777776648245922),(1065,5991529455835685),(1066,3068228172919359508),(1067,4257172140139497485),(1068,8777776390046882),(1069,17136699139225),(1070,14514454026765),(1072,21648188553),(1073,7436156620010020),(1074,23130352269),(1075,28633549465),(1079,23933823024),(1080,4581576867613790225),(1086,33464600712),(1094,8775501783052946),(1100,8318860190095405),(1103,3716886976109236240),(1107,26749511816),(1108,4420189185507353133),(1109,65351829),(1110,2994524086612492),(1120,45164173),(1121,193),(1125,2253571004612508670500),(1128,8946743038458381),(1129,5479231485656453133),(1131,34267280017),(1143,4186388964260782212),(1144,6767928974275112),(1146,4403828449258527274),(1147,8738941006021177),(1148,16661983364258),(1149,11263474171670064),(1150,65392344),(1151,2254760166012448692778),(1152,32931145365),(1155,8738942885097529),(1179,16791487719466),(1185,3212551775088563213),(1186,17137232331929),(1188,25953392271),(1218,50675353),(1222,28096676493),(1224,33465387657),(1225,5777734974331405),(1236,32128727211),(1241,3429361667555219980),(1248,32805040788),(1249,6767926818668601),(1250,15147331832453),(1251,23130348169),(1252,55617612),(1253,8989020060222626),(1254,11839114384521),(1255,32795859589),(1256,4493834206994072738),(1259,8315765906236461),(1270,55650951),(1277,33472999081),(1279,1736990112672211292710),(1280,17142607594649),(1281,8601227446249517),(1282,896327513966534466572),(1283,16867458373801),(1284,17556680574114),(1285,30646815373),(1286,1921998826287517700668),(1287,51192462),(1288,17488077161000),(1289,2300843185038520583330),(1290,6696735056362541),(1291,16792832002105),(1292,33484299964),(1293,1173118641306393655828),(1297,4581720495216427569),(1323,7470102414637593),(1336,29852275866),(1337,8319623091531925),(1338,49371812),(1342,9996490889242641),(1343,8953901445333588),(1344,2887520675360417809),(1357,29973614633),(1358,32543459490),(1359,16448426692230),(1360,31320526473),(1361,17131724417160),(1362,8354875116201114),(1369,3392699688736281125),(1376,15349719308333),(1378,8318859110013477),(1380,63810236),(1384,61984464),(1387,16455138366116),(1388,16247770136621),(1392,15350253299853),(1393,4223477353479239842),(1398,99985),(1399,31317904009),(1401,15349720893485),(1404,6626366317426733),(1405,4602272717717726370),(1406,28499323533),(1408,16036109568655),(1410,24816333901840),(1411,16791481905200),(1412,970258039749507813892),(1413,45161095),(1414,3771635239927183396),(1416,25278106244),(1417,25278106253),(1418,16034767653517),(1419,4401787758904895021),(1420,2301023505218334704789),(1421,8315766739904557),(1422,6274522591290413),(1424,61922921),(1425,4257672155267357220),(1427,8318859116306477),(1429,4403828036926203437),(1433,2254760449147834491437),(1434,25277581356),(1436,8953898754670632),(1437,8735635601119757),(1439,615307422216498193293934604),(1445,6697284814273592),(1446,4493904851952564386),(1447,33476150434),(1450,66968735),(1451,28506688188),(1452,31853726345),(1455,25549431977),(1456,31854514341),(1458,61164169),(1459,15145444664991),(1460,7826077128414874),(1462,9857679023157780),(1464,147229),(1465,32795871380),(1467,10104245042033684),(1478,213789),(1479,8777776389260450),(1480,7826077128424107),(1481,8775502728609945),(1482,5921439235773062),(1489,603152198860711980064916630),(1495,14593123985436),(1498,8950600213499920),(1499,16382399448718),(1504,8951412080804380),(1505,31862131337),(1506,4229353627995654),(1507,11002636933641),(1508,16240655538221),(1510,64067260),(1515,81452),(1517,8175715634696237),(1518,37821063),(1524,15146924716692),(1526,23102519837),(1527,41759374),(1532,17488088760404),(1533,65120340),(1534,3100699839445529),(1535,8175716446294061),(1556,33484291800),(1559,25274909244),(1575,17137495516292),(1582,187241),(1589,8636414236644520),(1591,4229349467246095),(1598,31728161425),(1608,125101),(1610,12943195449400),(1612,25811562646),(1614,121388),(1618,2092913033848825864),(1621,6626090876424741),(1627,24603603601),(1651,25817857688),(1658,12943195455636),(1659,15147331823733),(1664,1533938094005563924),(1673,11839786261130),(1679,130719),(1689,23128775306),(1720,8326480935436),(1731,64087735),(1733,16868936611994),(1743,4403339313442010250),(1744,99004),(1769,45665790493),(1785,1750181518664540686),(1789,16798737560114),(1793,8319623096534178),(1803,55388804),(1818,32528492181),(1820,15285306858123),(1821,5984198490590290444),(1823,19662508932634),(1827,25543124622),(1828,25028545501227),(1830,2273154701721233337481),(1831,49896090),(1834,7984500744212),(1836,32805857988),(1837,181077),(1838,30654171797),(1839,13833189533832),(1840,2092772301328890390),(1841,54366862),(1842,65400009),(1843,3392558803611570697),(1845,17075369240229),(1846,60141781),(1847,211743),(1849,4474334490777649165),(1852,203557),(1853,26486067365),(1854,203589),(1855,166669),(1856,66974367),(1857,207629),(1858,29175148198),(1859,199467),(1860,31317905573),(1861,52529829),(1862,30646815364),(1865,4087235848452633),(1867,20280848439336),(1868,51730597),(1869,2290823412890483226),(1871,6677218756628),(1873,33482711241),(1874,48054431),(1877,4439367835580984991),(1882,66972862),(1883,66974398),(1884,23376050819604),(1886,9893138809500692),(1889,16797136956052),(1890,23130348164),(1891,23125371533),(1892,4439684908055106198),(1894,8777913827689634),(1895,215833),(1896,181017),(1899,130753),(1900,3500503712831706249),(1901,65398953),(1903,4088064374750745),(1904,31316855428),(1906,48053902),(1908,66974446),(1909,31998186126),(1911,2180108357854895044646),(1914,9857472864203286),(1915,6768477522702486),(1916,24202299088921),(1918,1006502200585045155844),(1919,31327619716),(1920,23932512403),(1922,11758256690334734),(1923,11757088459231758),(1924,11839114910340),(1925,30654171789),(1926,24202298038801),(1927,11635106588817),(1929,55675557),(1931,33484788377),(1936,19253279078937),(1937,9857682921763350),(1938,50690231),(1939,98999),(1941,61196988),(1946,3697732239499279),(1950,62212749),(1951,16305880372356),(1955,31865277077),(1956,32928516740),(1957,32928516757),(1958,4401504215877573157),(1959,12942121703469),(1960,34290362002),(1963,4401504215877311013),(1964,7048441742037636),(1968,58554541),(1969,19364385929),(1970,185097),(1975,15969947823752),(1977,25543392910),(1979,15147331820165),(1980,31863707274),(1982,31724755620),(1983,29712021674),(1985,8600134121514648),(1988,22989052548),(1989,19364911748),(1991,117461),(1992,8989020733659301),(1993,28493292685),(1994,31854776485),(1997,8315766739854381),(1999,56979113),(2001,19318233638924),(2002,458919686058983091085837),(2005,6624298947344396),(2008,6625946055496231),(2011,65383108),(2012,16241730332780),(2014,37558921),(2015,32931145362),(2018,25028546304044),(2019,16455143608968),(2021,10280714513697289),(2022,28103232137),(2023,10280714513697293),(2024,33484820633),(2025,7261197359677480),(2028,9999031630833676),(2029,3842183266588712),(2031,20218434833926),(2033,20218434833935),(2034,12674015933009960),(2035,20218434833929),(2036,8950047236444176),(2037,17477312729116),(2039,3826102565609973824),(2040,20493045356042),(2041,15829951401609),(2042,13215790082697),(2043,1995712800036610451597),(2044,17488083451932),(2045,17488070850576),(2046,17471012902940),(2047,25953392295),(2048,4204719950711295108),(2050,16247741766157),(2051,4259255867573033508),(2054,5922471102452356),(2055,8953901445326912),(2057,3609645009848277568),(2059,31865277069),(2060,16037591469705),(2068,17140997254809),(2071,17488084303969),(2076,33464601736),(2078,4258307123239483448),(2080,21380801166),(2082,32927468164),(2084,31854774916),(2085,8601302889474189),(2088,29173310630),(2090,16317296232584),(2091,31854774933),(2092,32927468181),(2094,32927468173),(2095,31736304273),(2097,8949350357302815),(2098,66968759),(2099,1921998830070982023740),(2101,31865278661),(2102,11773214268036),(2103,3465177981402509840),(2104,11635914781329),(2105,9997661137811994),(2108,1958964513591634729536),(2109,8177644761326216),(2111,54365329),(2113,33484298981),(2114,20218437193225),(2118,19662508932622),(2119,23129574037),(2120,28360124552),(2126,13217241791005),(2132,16248977302157),(2134,3391707231316877833),(2136,17075373451475),(2137,1903624281370101055505),(2138,8174410238603925),(2139,2584130318511991168525),(2142,31199154824),(2143,31317904021),(2146,65398985),(2147,7984500744217),(2148,4088064374488601),(2152,8530867040388258),(2154,17066897736249),(2156,11016496293518),(2158,61972687),(2159,24202295128593),(2160,5378642594998538279),(2161,16317833628297),(2162,3718016174416756753),(2165,2001853407536631311),(2166,112813),(2168,17554933384354),(2170,24202297252425),(2172,8776879538801800),(2174,2180107296821870860808),(2175,4088064375798298),(2180,8775229331034760),(2181,19364384388),(2184,3876132708717076),(2185,65383112),(2187,16305880898180),(2189,17471690283073),(2193,37820973)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25101,get4 s25101 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25101 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fe47475b5970e04c968110fd6f661e9c263de9b710afdb865c29c5e3de9889011c0460af84fa02184fa1c780470af9a7a01196de10f9bad0afc04613e82be214874668e885b1069ab51d1c4321d148532fe86922ff484321096ba1149ad5210c43a10d97090afc0460af96ba1129ab50afc04610d84325bd408708799c9011cbfe13e82be01196de01b8f1e04f8085011c0462ff471f01b8841062c71e6c940470af8f1e13e813e011971201b80870888185011c2be13e804608982225a940470af8f1e13e813e06284b2061804601b80865ae970e1a58b522a78d05062c302062806e211d6ba139970d201cad631f87722c28d5a16248036ca838e3648dc216287726c647b72d48d051ecc7965db46d31fe86d10afcbfa13e82be2ff478f7169ada07d805203587ea1fd87f2714477707d81de6214417082999d065c20a1e140d30f1819603442bf0af841603488951cfcade3a39fcd034c89e0c084e603445172d48515105c09e0f184b20659a7a6f780521a58d8e0ef9fbd065c4b21dd873e1e398926b7841601481961a5478f8428da60ef8d9236f82ce10598651dddc626b6a10a0148e0a1a5473f12c873e6b39ade2a68b528428802369473f12c8f1e01486963638d920ef8dc2842871e1519c450afc2be0f1885a225809b3c7813e21e9ace6199ab60158099169c85268e42bf12c82be1dd83c63c7813e1ed83c604f85a66f39bae1ec818601f85e264545a71cf878e14e88450afcf1e0af853e68e42bf12c83c63c780521a58d9237085a62019b01034d61a063409b02681de1dc85963718d2203482be36598d9227c18e0899a21225d31a672487b0c084e670985e23659959216c20e06348536c084e66cd47776c09a3a6cd986a1dd82cd211d88261c987e0e381961c748437c48f1d201c71e1519b251edda7a6b39ab661981de01584160268dc634880d20af98da65f807e08981851ecc226616878e672473f0149c527079bce6208a9e1dc873d1e3c38e1ddcd9237084151cfc1de12145a714f8f1d0c8caaa0e980aa550853e01b8322169458f0759e69127c1e637f858e1279f891a4c0aa11886911c1cac20e795c51a3d2e61a392b91b5c81a74546d30158a923bb9eca7f2469301b822280045ff2188705167c20e22745178428dae1be4417077858d0f3c05e13c886e17f9cfe05d43472af9e150cbc99a24f431352c94ce1e8949d032d10248580ca479430f4ba87a24b642b7628989613998c1000c00263042b35de84e265f428701b91dd08fc4f25dd41cb13890ad070c5b25f941af0939f2506ac00e055816245a411b5bb8f05033c86e71340c723e81a9030c0c244d80ce45940c303180c24ec40a7097878d010dd9e790400f02997da0c3811a3b7804206b800e33b80a60c0903a058a235046c75606b833e831811906bc30e01082b6003874a33b81ae337898264c86d506bc0a60c0800e33b86d24dd804209682b6003874a64c82863d48d525c683260589509046c00e01089ae33b97fa4dd40ef0a9831277b40a71d580a60038cf633b80421a484168768f320548a224dd915a5fd40430c3800e33b86d22118ede0708846072873e46e804203b80fe0f9846a43b90f226e8a221ec938a09a82b1010d1ba01080ef1459529010d0f243b80ee5118b9e01088ee2c8859e2ff404328880ee1d8800e0f3a23628789ba4fb868e0a894f238589aa28889ba0c18042095832e3578d667378e2a387834625089463208c1e72c879e72e88062ac902d03bc00e43c90ee88d8a1e28893ee1a3877604087b623b809608f86ee23280ee06b811908fc30608f9012402477700390f243b83ce88d8a1e28889ba4fb868e53c8e1626a87761bb88ca03ba1da7c7830204683b205881ae7bb979d1ddc30600387763798dea37b9cde5c68e2a0d1832e251825667b8c810f3ca2226e88fa4fb8b022c194f204087b623b809682f88420f38c022e7896e374855a3a88235070c8460708ede4dd48471d5800e07088465228ba235e971a0c18d6e54a8a22876a2368398301197c10283d41cb1cf800e19782a2211875643b90f288d86d21458d2a54a951e23e89ba2329cda2f781ca2a191f212a8851211c1c21b5465f07086d61d586d235b948a54a865e288857e1dae1da0c046d71d59375070c00e33b81c1172d6de0749871070c30e1cf97ae68f81c239b91b9070c1561da952a26e84b22d881561da952a15f81ce43c90ee1b584b25f78846070818e5fb979e5d08caa17284ce1a897e5213c31a3c4484724180e25f789ba28881c276147bb2d6809e1eacade0f88dae2eb43ff05583fd1dac00e1b49ae11cfc00e33b830e1d59249198ca1a211465f0038662197472313c91a51becade2ec42cb27e82c91bdc67a83746bf1d291ed1aec4f238943af1e583ad180c51243245ff21b87a9168cc4630645370818535148c05628a4517265800d0fed1864b043c70219dfd0ccc8e2281430f33d800d029cc6e02942f37748bbe2f2816a038971d) (ReplayFast.packedGroup 6 0x6f2812613497ee1519872074841a33187a9034c4fa0348bfd2e8dbda2a79bde2ff820e064987212c8d127f14b2f2d48cd21ea473724f803600393c23fd8a0679593b63178b4e2cc88ee4ee88be71640530149df910bc40e46184233c7893e00d800e3fd8a067958be24ed8c5e2d38b324ee842244d88ee2164423281800e34a87364c340af3218c8a72680ad107c42e108841e5c243df6c083de5b1485b1528bfd103c40e2168b2e5b19b026c6844e5b29b312cbc85a0f79b01216c40e2cb83f5109c0360039bda5b79bd25fb81ee21a91690fdc42610783f5109d6de1099bad103c40e6c09a3a10c9b19103c40e2169a79103c40e1029bad012c09e0124b2f01da08a32e4b075f1981610996792bed70e21a96792b8d4ba52c8cea52d4abf2f396992acd17a45f8cea45d4aa3264800e4ef93c24ed902644d4a7b3369e562ba4a5f2218c9e26f811d295c4124ff9b19104ca561049cce6ad4a575ae840e5bd4a47362a21128ccb2e2719745028cc7e0284a2f16c85e264b4a2b73294020474a0f1a086be19f9229281d42259c49fb2739c5a27e983927fc8b233988f127ec86671449cf833886a218982d26cc0823b1818e0619b4e12c81362d58d1661c49372f48bde2f1893526ac3826724937038969924bcae62d0892e24d499701396dd172c5ca5fb494b1839b991f9c1e261c403732e893e00d87e625249937f5927524dc93632e498b13e822211c497b3eb8cf23e0494b00d8bda25249672038779252d186251dff2250c94233d8cf24c149434bf8cee4c0493f0e783a63c7493b2b98f6e77084d2008892d24dcf1e6358e0d24bc3a62db96991c4c712061491f1fe92b5229c39e2f780e22f1877a15284d282e8c923258b2e766480f1528f1d1eec3ce24b471301b84691c3c70e10284226b5470f68e843a6cc46fb687999e79a98591b5dc4e6209e6a6ca468f60b81d6620466b31f9ce5128df8e1de43cf07d81ea60c42871dd970607996810a0c8a661641770a1847905bc076806404721b886a6f386d66f44037011803605b9bda2ff8bfa2d086d66f38b1e0e781765fb84d221b8f8a5a684a27444177011816e2fe8b423db416f0a080360118bfe2fe86d66f3816e6f69bae05d97ee21b927a4b9866a4a787127fe92e10a0c16e00d9bae0f38bfa2ff9bda01181765fb828221b881a6f343cf1a392790a0cab67458aea6f38cda21b9ff23608cee4b9417705b8bfa3db804505bc0462fe8bfe00d9bda6f784062d184661179d165b79b026f3816e1e181765fb886e4b992e233a82824ba4177089812505bc0360118bfa2d1845e6c084665b784062ff9bde05b9bd9049c0823b1818e0619b4e12c812635d416f7459bce2d4816e5fb886e4b992ba33d92e105bcec66d387ba331873e7fc887e617822623c40d781790f24208cee43a400705b800605d403700d8bf9012c04a035403701196ca46180460f38bfe23b9d1623a880e0738b0200d86fa32e8c32307891e1dc870d1bec0462ad8b4e2ba8aee3369ff21dc86f9247d81613b96f670a9c2681e9c1e01281762a68d3e0f4891d203cb4646180360f381ce011845e745880e1bec6fa5bd480f1dc8bfe0f388ea2c08cba3308c1e288870f4ae92b64af80de0fe46fb60584ee70aa07a6c6804a8428d3605d43cf1c383ce2068bfd145c51659e970e5c488e65c096c62d48a9a1be8eca247470f0119d160f3c036134880e0f3877a249853a443870e1128939106d1464528cea45043cf0f38b3e0119d162038036134893e745890a14f8936106493f24f967a5c396f65c0877221b916924fc9421dc84ae14e89390f3c80e011803613483ce2ff4533242853e03889450f3cab60e78532038893e1fa881a0f3890a14f841a251c1ea5f1981610787721518be259c43cf0f3877244443cf6059c260f39c1d250d13645a844a81e493f2ad9d162d38aee106893624e844a1dc913524edb1a81e841e44e493707a97c6605841e3c345332ad887e2389d162d38aee1068516443844a14c441b59e970e5b196f65c0841a1dc886e4ed480f2d0880d24bd67a07c8171203c036134880e1de8926448911e33a9dae44949271518909145c1ea60f983a14597c5242c8ca59e81d65a0480f00d80462d19d1614c87722c092ba4ad91124b28c763308a220fe87a220381ea60b453360596f681e81ea44544d314c84d1239e1fa59e48cb07781ea5cc44af1d884ad00dcbfa00d96ca01140af045811e27180ad00dcbfa00d80463b180460208bfe0839dc2117856900dc046020a0da00d889f061813615a4853114841e6cc470f5b183f710696f50f7c44a6c642af5b597125b1858a3718dbe36a9d0e870413b5c496f65b183de5ba40370118082214818e061813a009803200d813621e8406011839e12582ae0fd870e2278386617489f444889e0e196a5229c1de5a9489f112a15921ec87a5c2844a708487b114844e5bd48530118082836818600981362148bfa15b84961c38f0e10f4853011845e)) (q (ReplayFast.packedGroup 6 0x5cc9f562a280d9033c4fa00d800e7e680de033868e03a81d6056988a61e817331f94b503ad8365cc9f5663740cf45a917a81e8c7e71780ce60d40df6f69bae6f597ee19a9bcd034c08614c40a30e284d22fe8b6e3018036003893e23c87022af408701880462d08b4613e846602883ba0218bf200d800e1019d1623c887e034851645d917a45a8cea81e917e83286f5034dbda5b780d26f7408713e803600384261ee8cba0ae8085028c04601884fa1198b4600d84060c080a22fc81aa23c983a59e983e21f80d32d4873d028c4fa119803600384261ee9d32021c9fa45a406300d800e011840602881ce63e80de12c80621429d160218c06167822201582be19b9e6a5a0408701180a263e80de0189d1614284b20738036003840611980862fc80d208299ca1668dc63708daa3a480ea688809e043dfb60f840eb5c396d65c081722d58a9a2188b81034c0a2037806214280462d080862fc846663e9d1612c81ce00d800e1018cba3308a2273580d210f859a3718dbe36a9d0e1d1809e0f883da2928a52183860670040d36f696de61c9b4e6f49bce3aa8e0214840872ff820e15a4063028804603a80a203784b201198fa073803600384061fc8062081820e067859a3719cf273e8d22043809e1e382ce6b485226b3406302880de01198fa1fc8f1e05f817a12c81ce00d800e24f840650780d203f82220878bfe2db80861668dc673c8b261019c0609e80621a5997d034d8fa1fc81ce00d800e10180d22fc819e1668dc673c8d22043809e1e382ce6199ad26b38862127410f04396b9067dbda69e96de6f49bce1fd85fd034cbfe06780d25c3838e5ae419f69e8ba25b740df58980a201180de03ac98a30140df0288f1e576813e24f80462c98b36460819e03a830210181de03480dd067cb6e2a1854a32e8bba6c540df2258bfd028c036003804610180de103877612c850a0679f7a028858a3718dbe36a9d0e1ea8eaa623988a7f88ada00283e11eadb862a9986d067c08200d800e7c5808206787aa19bc66e0af47ab6f689b22b69bd51ddc0de589840d14cc476011440f11b8045037c0360038046101840e119808206384b2142819e7c58046063850a2d18b422cd856a2fc80822c080360038cba30781863308032288827e7358c3a3048cde2b88e5e2f7877645b91660378c49067c19e5b7440f1c7840d10bc7e66f4440f11a80450e3ca9e2fc83c65c497021ed838d0a0c28267241df21196dd043c38e5c0404701187aa30181de14c81de1ea8bfa10b8046203811e04389be7b188a613e41df1ea8bfa10b840e24f80360038ff60778bbe2f29699077cbfa2e981dd1eac42e10387aa227480f1de89c6229880d227c42e10380360038bfe46182ad14cc22a1e142af2cf8b020ab442f14c8bfa2f6842d1cdc07682240a36f69b026f59bae61c8a8a028471f1c784f914cc40e14c8bda10845330118bfe20a8a7a10bc40e108d1862814047108804624f8935077ccba30c8c060038aa24efa0be23a82664ec93b688893b9015dbda5b79bd66f380532a287fa0159611011c04630184222e9840e24f80360038cba307805282f918623a93b23fd8a064f193b64ee861e24493bd014c422011840e10b96c66cc8052077914631f9b19077db0207781ea61a97c604d808206140536c080360038f1e01481de153986910bc0464058736103804614c803624f842e1068cba1dea0ba24984d11cdc03624f840e108896610b466f74b839114cdbda5b79bd62a2809e6eb8c7e5e2442f00393c23fd9136281861e4ed90264ef44232fe8047108840e10b80462fc9b2e00d800e5b19b0207d893a014442310380465b19b0210b8bf26cb81f610840536c09b36169805268e44232b98bf224f8cba7958b4e14c9186108a0ba1cd45334508f161068b3244f442f4618bfe2c0840e00d800e14c8b3e0abc2ae23a842d14cc0461038422281812632e8a7a2608c626c6a0b272f866d011c40e01185321eac93a3c7935200d800e3fd892d14cc0462cf8b0210380360038bfe14c88ea461842d14cc04610391860ab442f4ec93b64ee8cba30c8c1e03793bd0abddd232e8c322a84047011842e2ad840e0ab85322fc91861cdc03600387362e289ce4ed45331038bfe23b8aea46181273368a05011c04610b840e00d800e0498bf20ab87ba44d8f3610642af3db842d049c126011842e2ad840e24f803600382ae13485321de8546232871a10645333fd8a0644d8a7a2cc85310abc42e58a850a020889d049c04610b840e00d800e5c396f60498bf205c82ae13488e61ee8afa44d849e1de85465a042af00d800e020962a12c850a067c58a36f9d0e7c58745049d7122b7812613488e6875819e5a0861215196fd049d62a12c850a0ab4047049842e0118bf23db81e341384d1011dbda10380360038bfe07897ee01191864ed41e30838ec615a41275b7842e10381261ea877a2fc9bd25b7855e61c81e22f684191eacbf23db8425049c09e6f69bde2d48b2e) (ReplayFast.packedGroup 6 0xf28a0601d82ba2c142cf00d80de15a82ce2e78302159838e11983ba300438f1598036037856a2e783020e383bb0d580910e3c0360d883672e7830225182ba00397ee59e83ce2ac4363020a22d0b3c0362768a060afcb9e0c089460ae800e5fb857a2ac42bb25182af00381622b842872ac800e25141970888c01037c1963ca80de15a820611a428352788ba53041e308295f1065c0de3ca856a04d8711061cafe5c740df0618f2a037819615a41df5048cd9067cb9e00d41870618035062caba84141870568f2905fc21e05cd95665f410f281817a2cf93c24ed88d24ec40df00d856a043852605c858206e820e3008aaa2e48b9e0c084c67e9817a77480de878417b003899105cc10e1498036056cb9e063413b42c8cbd04ac70e6c09f626f5410f00d856a2e783027a7813604382064e6410f104956668e40df3fe8cf640040db5c78cbd01ec0da4f58e9a23588c24f393de1f6a1f226f807a3bd40db33c90e1033d8ba2df409b21e9bd66eb84565b7406b2109a7a5b784466f540374618035013c5521de40475b798726eb9bce6f58c7e013403700d804615585421348f1e0208bba7279621015c28610b96dd00dc0462fe8bfe01584d213e8ab614f80ce0c5803623b804613e845e2bb8ab62d384d20e8806900dc04613484fa117853e2bb803600383a2036808602640db117882a01d9eb1026cab201ac0da38340570158bfe01a820e08980462fe86920f180de2ee8ec604f853a0d89efa101830236581de787809a26a40df0118bfa00d800e2ff9e562bb806a23b8b4e0ab80563b182261a480de0d982fe26a997e10d96a5037c05601183a22fe8bfe7958aee01a88ee2d385821259616036c49a5a6406b01a80560118bfa79580cf14f83160e8853a2f8406b015813e0118bfa2ff869222d803601a8b4632e8cc20618c1e27b8a2223c807e14f88b2453838a0a080cd01acbfa795805601180360038bfa2ff853e0c5813e1a48aee0e8818e5ee8186126849601f8c5a2a1890201a82820e283860a88a3e20495462d3406b45d917e32e8c2601a40570118bfa2ff8aee0e88f1e1178ab6036858223b80562d340db2fe80463c7845e036a0ca5ee8495036cf1e0209f162fe80463c7845e0208bfe1a48aee00d800e0e8831615b80da0a083861cea21612540db45d917e015806b33a9179015ccc22dd9699012ce3a2218401011c0461018036003804a6cd9b020158c6e01a80da6cc846e04384d25f1929213c986a0378d0d043db322a2846e11d877a1e19b1a6c08406043406b0158c6e0129b366c080360038046101806a13e97c613c80da6cc80de1c88d0e6cb986a667835606240df2a280dd036c0562d08045015c04a6cd9b0200d800e0118406036805613484fa5f184f204a9b322a29b1a4a48c7e61a8d0e037cdc63708d3a3a48b162c287ea0379f8904adb366c097c613c84fa00d800e10184665b181ea1668dc23a480a2777886e0379b2e2069b29043c21e1589afa04a84c215788066ce4057036804a6cd80360038046101810e0158c062fe822211b85621de855e04adb026be84c261a8cfe04c40570129b0201184061199a3a169877a01583c6200410f01296c60369b366c08046101846a1e1877a04382260828bfe61a8f7a1529af9043c046020804a6cd9b0210185626be8f7a7c59869036c04a6c09b3600d800e01180da01a84d213e97c61199b322fe9b1a1538c7e61a81d645e98fa03794b501ac04a6cd9b0200d800e011840601a9b322a2840e3b19afa1308b56181406b036806e0129b366c08036003804610184662cd8b4668e85a62a7810e07384861f1806a6ca410f01180da119871d036c04611d804a5b19b366c08036003804610180da13e97c607a84f22d1859a3708e9202880df21b9d166ca40db011804a5b1846a02080da04d841606140db0129b366c08046101986a3de8ec66be40a32e18a4e2e3408724285c9018c4b24c8405f09998d9015c85a3c740532678875012d18600d8046101806213484fa02181ce63e805231b8b423b68bfa745804a08a821667280da0159c5e62398de714405713c86f9012c1ce015854e012405302181ce01884fa00d800e01184060148466301822a0859f9a03780da1be800e13b84f20588172717405301180a211d404b014800e04386d6166805e3718dc23488d3204e804a1fe9c5e04a988904ed70a1639681043c8e613c81627178b12714405360d983a59e805260b40d334080d1028c046018808663e84fa74581e22fc858202884d223a814a073803600384061658dc636a815a0c0840632e8bba7b094e2735813a027a10a0439c61056c0d223984f28429c61034d67a842983d028c4fa00d800e24f9bda6eb97ee6f3886e2b88cba187a0ca735894a5144087018804602180a203440cf00391764408c4a0979ca9028c4fa10180ce76d8aca2fe84d21538b6e00d800e24f80da0289d9a3c9815a41b40a37329e2e02840cf2fe84d2301854e03340db60d983a))) (q (q (ReplayFast.packedGroup 6 0xc083ca73d801201d8496026812d0a9c04601e80362fb823615096b23ca4197265987105edc4661f86d25bf404705e807a01182a611881950a9c03601182a679e84790a9c046067817a5078406073807a0e880362bb845e2aa8b422d18bf646187f208a8b663988a8614e959207582a671598827129bce70f88821658cd236f8e662ed422b0c0807a2bb87f208a80f50a0c28223488be525422b01e83a200d81de47c95920a981d70038941041d6d612d96b903ddace0759bcd011c19e05e941e01e8036461804611684620418c0208a978661780360c09e9e2d9807a03d83ee0c4c0362e6807a0e88a8602495920e4404700d817a06791860c0941e10181ce08d8bf623b847a745804604b80f60c443930a982ba60b431300d8b66745807a0e883ee14e870602484ae0a99c567139c1e70f8c7e069ccd2537412f01181a60e4812e31f877258283a50a9c3120a983bb5298cea52843a72a48b162c287fa2b597110e4c39260b412f70a981604b9b710e4dc5604b9b7d0e3dc8e0e0435b7bf80d905ec07a15080362fa835a05e84790d6c03601e8bee1508b9e0c09e7a7a7845a08d42cf0e095f10afc38226a98ae1db8f69024d71e324407b01e8bda02441e703a882a02141730798f99043c9be1f740eb03a810e05c41a76e184be60d407b4618079034d3b24f48cf24f3407b00d8b9e02480d2153803601e82be14d8f2901ec3020248bde0388bd200d8b5e01e81a6085c39e0b341a700d830201e80922fa83f6034855e2fb821607381a60ac9d32699835a0e3876216582ba37197c660d967a36a83910e3c3fe5fb435b710982a2199c3d0a9c2b21e894fe0c4407b00d80922fa83f62f780d21538bee3ca84c611c8a067e9807a0789fd1034c0362e780d200d80922d78bee0618bd20e782a60b3d71e50c42a703480360a982bf01da0910a9c0d200d80920e38bea11d421700d828607182cd034c0360248bea11b80d1079c00e41f41db0a9a1b1075c4b66df41871e5879a0d640eb03a973105ec0362e783023ca818e04ac21e57c40d302480362fa812a0348bde03880362e68b5e0e98a067668bee2fa854a2f78bd25c780da32389f225789c62649dee0e0800e7e99a19034c0360248bea04a8b9e0c08bee1318bde05e9fa5024c03602480f6034417361c81da6f440f70e981de338879a15187b103ad7ee0799831034c0d200d80922d983a605c8ac230080f6073858223b9d1646181d610180ea0f89e7a766807678b818664c83820af40eb00d8092034817203d81ce300850e46181d610188ee74583020ee822208582ba03a43bb00d8092034817203d81ce46181d61018ec60ee41d71438ac20c089da0f280760fd81d626443671e187160df42bf5de96a6687999e3479a1503dc172024803603d80d21438ac211d807674642b32b88d8233b8cf254140eb5f180ea60b40f76d080d205c809200d850e2b083ca01d83f603d4173034846e05c4187257897e0618c8d084c2b226a41736d0817105fc89a0524173034812a30080362e783020248a063a6817207388ea23b817e264800e19881d64ed93c24ec93be4ee80be058899e38641d700384124ed417f2d983a62e685827668c0223a820e15c86ae16891f22bf8956258896e3238ca61ac4173034812a03dca063a68aa1034c09200d80f687180d207391863b196c21018b420ee40d300d80f6024850e87180d20f78415034c03602480f61438bf615881721d2a1c60f3830205f840603483c67fd417f0f7841905ce1c62fd83ce5b08b420a1410f07c81d662140f746180f60d9809204380362d983a62aa8bf62289d9a2c78a862d0813a5c785a227c817e00d8b660e99402328817208483821ab836905fc0362d983a628a40f70d9803602483a62de80d62fd8b9e208830205f8b262d191f256482be03d842625182ba00397f660b98162b883121e8967e31d94a1109c036102cb9e76242bf0e9803603591f25648b9e0c0842625182ba003983260b8ae22ac88da0c4417f00d8b9e0c0836628182be05f82ba5fb97c610297a910bddd61f88b4d0afca0600d8b9e02482be109c13e4e6441f578963e138957d0d9c3662959b4204344170c08036043874a2fd8b4206383ce034910e0589139043cb3e00d8bf62d08e9a05e93b6043a0d64ef941a4ec43cf105841e6f483ce5c1441f07b81f25b743674618365105d7ee0f396790d9ca5611a8a05037cb9e0638365024c0de00d841600d80de024a07210041172d08b3e045441701d83e10fdc41e0fd9b01104c162034440f00d84032e79f290ffdbce2199bd10fdc41e21496c5024d18602443df0fd83dd0f8cb9e58843c74688c7233a83fd0b3c7ba5b797ee07b9bd1071c51e063409300d80de0e782ce0248582077409300d80de0b3856a0e78b9e336830250480e2071838602442cf037803615a82ce073838e10180820ee84660858c010eecb9e0c089460ae800e034d7ee03497c5020cb9e02088550e3c0362e783022b089da) (ReplayFast.packedGroup 6 0x13f9a7d021d56e13295cd020c99a20c825e0b1407b4d0800e498406b44a800e442405f4ce800e49640571949451013d386483404b5928e2256140475a8978e5dd40370a28306286825e75e9de9009c25e7d19de9004c02601e801200d853e0128f2a01b81360819e7d009c07a00480261568056832803601389da14f80460178a062e783020ec9a7a15e81e20a1405f01e805600d802601389da004853e0118b9e0c0818e08281b20bf82cd015c036009804e276807a004855214f804615680b20e88e421258a5a29c8af601a8be20498e9a2e7a02e0c0805e04380d1013c01201e853e3ca804b1038027004807a00d853e009804a1168f2a01ba22d012c01201e855a154804601280260fb853e0e88036013847a2aa8bf62288be2037404f101807a11780362b0801201e83a23388b9e2e4836203582860ac83022a187060578c0a78997d660d982e60f9f560e58b5a1e2404b43e803601e83a20fb845e0f280220f8404701e804e004402701e801214f804606e80e215483a200d80262f88ac282a402701e801214f804601381ba03883ee154855a00d8b9e2e48302009847a300808274c88ee086874e0c4402701e8012013853e00981ba03880362e783e615696022d1822a3ca4047081845a3ca402701e801206e80e20fb83a200d8b420f2401300d80b600d807a0e880260118012021804a2e780560c08a060ac857a05797ed021c0560a140130098036056807a004804a024401300d80b6012804600480260219dae0268419024c1065ac8035012c07a011801200983a200d804a1168b9e0158302024877a0a182b2057818e1de80ea5ed93665fb8bee7d5857e069983d024cb9e14e818e3ca404b01e804600480260e880362e7804a01582860638085015cbda0c581dd012c04a0718479012cb922e780860c083ee101847a128877a0c58c0214e8706207812d011c07a0098012011805602a80920129729024c03601e8026004804601596b202e83163ca8b660e8818a0249d9a29740bb02a854254f8e3a5ca816e3ca405f01797fe1fe80f5015c03601580b70098159015c086004805630088b60c5804631b802601e83a200d8b9a2e78b921008e9a0c09d9a01a8f2a31297b67e8914214e817a43f826274f40570118012009807a00d8af21558bee2f68186015877a7f4806a2d78215011c012009807a0e88036011845a02d831602e80da1e9818d036de2e732817502ec03601e83a2009801201180b60c583ee1168f2a2d9809102dcc9211683ea0e88bee15081862b18f2a78b9cca044404700d807a0e8802600483ee0118c020c58b9a2e4878204a942625589be83589fd011c07a0fb83a200d8bee15085560618b5e0d64013009807a0e880362bb8aaa0118bea2fd831602e80122d380da07980562768322550882e205856e18b86322e791f20c089025798985004c0362fa83160118aaa01e8aee00983a22cf801202a811e55081163c6807601b8f2a2d9853a2a18c1642d401300d8bf601580ba00d8bea0c5804601e80260e88b9e2e4823a0c090b204e89f20048f1a7ca838a1d48211004c07a0e880362fa83162aa8b9204e89f22e78302011823a02e8026125801202d839250083e214e838a0da8211041dffe3ca40bb01ea03200d804601e80262fa83167938aaa2bb8b920e891f224081062d395922fd80ba125801200a80b61ff89c21df88260df41070e89e4a04e80ba12589ea02d8a320d94047009807a0e8803611880462fa8bf62d0831601580db0778285011c07a118845e00980361de853a1c68f2a2fd8b422d180562e783460c080f6131804601787f64648cea462405f04196dd011d18e367919d009c0da5078036011819e276807a0e881960098c02088806a0778421009c0da507819e011807a0e880362bb805e3b7849633680120098c562e58191017c19600d8aaa01180da10b8bf601e8aee507819e27683a210891862e791f20c095920ec9a7a6b798666b48576220894657e805e52f4197036941e00d807a0e881de0368036011819e276807a0a98c0223b82220d1806a0af8b9e3a6830226481960039c5603d93ca334853a70f42bf06780da1408c010a9d41e00d8046067807a08ecaee0e88b9e2e4971e47c96166c3849504ad71e5e640db036807a1508bda00d8bea011819e2768b9e461830204a8a05036c07a155854200d8bea2bc8b5e507804606789da0e88b9a2e7918650980da0c0895e27189f20da82cd04ac12a01a419f0a9831601e83a200d81de0674197264800e4ed93b21e893bd05ec06a065817a0e98762582419f46182a60c5804601e819e08e8c020f38f2a14e88ea0f38f2a05283025ed958210782be28182ba0f142bf00d8b6601e83a23a68c925008ca6280831a09e82bd0f3df2a00d43cb2e4809108ec19e0c091860a98316011807a0e880362bb8bf608d823a57795423ca841e5608aaa2d98c5a2a183ca2d3810220b881675583810f2cb6642c9b0d0f1d7ee10e97a90e4cf2a)) (q (ReplayFast.packedGroup 6 0xe099ea62998961b285b23d940e346180b200b8cea1d5908d035d38209587d61b28d7d02cc02e33d8cf20038faa3958fa1014d1863d58f7e01480b242140534618f7e00e801e09c8f562da8d5641d402f4618171008c0e21e68a7e2a08a6600b83b62f98ce283286ee76b8126008800e010904a41b90663f0803f0a48051008c0223e98cf63e0402f46180d6008c796038a0fe00b8126008802e038816a424800e3eb402333c802200b8fc20108f81008c022269802e1e48cf23c99f6e41e906e78680ea3e0402300b80223d6800e3d3402f00881e60df877d008c03e008802e06e8fb60ba81167e8403f00f87660dc8126010897900fc3860d080e228da0520088a7e00f8a661b885aa74681ba062801109bc28e791426b52c800e4b8425f4c3800e49440c7031894508cd58a803409702598a9084ced23ee420723492e906fcb2a85e418b64a821217685ae634405726f8055053d39675a412f266891904ad97616d9979041c02a3d240c7031801103ace7e7678e7a5c68e767378306097828a3c1a16e0ca40db87a9cb628540c71b68301025c5e6625404303a861a0c6810601080ea26e80c602580da28f800e53789a228894e2876884a08c815652e9e1a39e971a37882ae095874271d410703a80960368042003812e038861a04140eb1d5812a02580da00380e904ac0960368042003812a0a98bd65aa412b1d5800e01080da02580c605389a2535917e04a9ba6308a08265b8e462c6819a51982d23b88c3e2c094ba782826e1f38206529414f53791ae45e412f18682a5041d08e0c440c702580da00380c67409092423969e03ad4d640994b9031c04202580da0039d0239b917d025c0da0108a3e0038cc633a80ea28889ba04181ce04b809687680c608c8b620ac8156236818a238814e5ec83b2281418b33180ea01080da025800e33a8a2287682321b680120ac89ba2d88a3e04181ce03188fa0c68a0204a814a5f7819a06f9be64549b3d025c04203a8a2204b80960a69f6e355879209a882504bc00e01080da3318cea03a810626e88fa2888a3e284a2260ee831a8768eb2280823239e884a055971a37882ae095892a1e79c7652d410704186ea3c88189041c286817908618f40eb03680ea041832633a800e40994d103ac10603a83260b38f32036800e41e907601082325f78a424a2819a52f812e4ef42cf04190260c9412f15e9be5041ccea036800e52d939226380ea0c980da0108a12003906a41b8f325f78a424a2823206694aa0b393b503ac0da0c980ea00381067868e760b488da01090265f78906066831503ac3264e481ce036800e03a812e0998e7a72a971a30782ae64882310c9c04203683260cd800e39b8c4a26382663cc8a4208c916e05886da0d443270cd80da33183265da83323124337036800e0c991690ccc266416432739b80410c8d9220c0431700394be4e49e0e526431318f917d0a9c8aa45f41c788896421f441bb00f879262740f70a6836e0688a3e071a05206e40db4c28041015cc4e764404301080f6461838a1b7404303d800e461838a0108056269825a0c4804e62a827a28882860a99e42354971a87682ae08c4057010800e4618239010d18603d83120c583221ef825a269800e0e2827a03699223078056409a1be516804239f4057003939251480567494323003838a4578f263c8969e52b431703d800e4618f56440818a4889026486431303d91860e29d490b3c8ce055857a50242cb09e96910abc6da53e40f768f800e46182ca0c489a609680f601382a67908d525c682ce288a1da08c86da0ab83250b3ca122699e427678e7e77c8d525c6828e096800e5fd9d2629b82b23078866648a13a0c940f746183122698a1200386ea0c59e427678e7e77c832241e939241d80f62c3a18a0b394bd0c8ca122699e427678e7e77c8d525c68d4e194828e0968a2600388f67498a6e307992286282321b6832605894ba3e18c421fb431746182ca0c486ea096800e41290465169452416944e8628c1e72a88be0b394550c4d1860038f563d6823a02d969e488921a41692168628c1e72a88be48782cf06d87e20cc971d0b2d18667342c71b680110afcb3e82f42a75198cea518423b48a8cea48b422b1018a0d067c4f2067421719e9385013e1aa01342131758a2d081c9c219741fb13c8ecd07bc9f60b2407b4618079079ca820eb41e358c8d55077c1ee3a041c70a8835d06ecf921ad41a717990a5067c4d61ae419700389c9063c6ce196418b0ce8709061c6e653a417b7a6919505dcb4a291416f32a8b9a2e495f5056d29e4a681fa4a8413b234916504bd16a3d0949104ad4ca33a94c5049cf9e0039081046d45e00392a9044d26a003934d024c4f2024410f4d1800e49941072639fdd03de0f24e440eb23788da52440df0c18119036c18e5408301034d6e240640bb3948e5a38c8d7221c89de0cd40b70958d563da40b326b825a1a1888902ace5644840830c1828a020409b6ef93265fa4093) (ReplayFast.packedGroup 6 0x3f283ea05384321028b562a78b7d102ca9e3ab8eb67439cf204c9f9661d9f7a5bc436316c85e60d8939e3f284e612d9c161029b6d0edccb628884a10d8c5b2179851e6ea433b0cc83b50c5caaa0078316168954a0f183620d48c9640a8aee8288339147c4e20cc451757a965216c9661144cf5e5a5450f82c87360bd42977df92020a5411333c8111142d5aa56e85b256d442f26e862672e9d850edd7a216e97c10ebc2e20e2437f23a94c10cfc38604a432f49480aa49d420777c9da209b413b80988da04e418f02a92c505ad31202a93c1056d35e02a94b1046c01e0ed40ab0468ede075815a04680aa31482a206382c22718f1a38e800e1248caa384848249f867241440ab056811a02a800e33c8cf63b782063c68c1e05a8e3e4be92da03684b1081c00e4c1418f1918641046c15a02a818e1d2811a003801e33c92b275b869a0df418f02a800e1d2811a33d92ad056c0aa056818e05accf6003816a3b78f024ab416b0078169063c15a02a874a007811a3b7816b0aa81d5056c15a0cf800e1d2838247192f609e867609898a9056c0aa003801e33c8cf606392b24ab9dd205a83ae2e98159063c00e02a8cf20638a0a2638ede473867676f832e0988c1e3548b1a2458ede00381d60c38c52161418f5d792a505cc42e326410b007839502ac4920428e56142864a0638cf204280aa1bc801e0aa8172003801e1b2835a0e592da4a0820615d8d19142c18e33c810a003850e269850a282832e098a1923548c1e2c68916395a18a0c3450f0428e560638cf200391cd142c172042834f00782a905cc18e00387560d0410b1d581d502ac6ca0638cf61bc850a05c810a3798df62749cde3a1a11a066850e02a834e3ac800e39592d673192ed02ac50e0638cf602a450f0638cf2003912606386f214281723799cde846819a37d8e861b2810a2748cf20d38eb2143800e4bc450f0039cc64b6450b0638cf615f850a15f80ab00380a9142c00e33c9125063c756063800e4c042931e89ae5063cc42331864a0a486f2075818e7378dda3be9c7e8468622278819a0f58cd62e9835f15a869e15c418f003801e0aa92f63798d4e063832e49f8396471435b26f8b3e23b82be2c88b9a2e483e5076c1da0d741bf06f8359136d1ea6fa84da60144b30038cf24ba43435e083f90b3c4b20b340c712c80c50c0c3420c0450312c939913ec4b24e344ef12c90cd135c4b268944d34038301133c52a0c044c712c8ea112bc4b221544a312c95f9061c1860c0449f12c8fe9126c4b285f449712c9095120c4b241c446f12c8b61060c4b2060446712c9181118c4b21ca445b12ca11d115c4b24c6444712c8e0d10fc4b22b3443b12c848110dc4b2505442f12c940d109c4b27a4441b12ca0ad105c4b27c8441312c9e11103c4b27ca440712c9e95100c4b276343ff12c8ad10fdc4b236543ef12c8d2d0fac5120c043131268301064c4b206441731b391f5024d036024817109cd53e09c414f0c49a5269b85ba6954023008814d05bc02205b43e700894250f8c0225a643df00893a10f3c02253941e300881e10f2c02242743c70089d990edc02240743af0088ff10eac02221343a70088be10e8c02247c439700892890e4c022878437f0088a690dcc0221cc436b008a1a10d9c02270143630088b390d7c02276c435b008971d0d4c0222a143471a7869a58d42731258bf9023c27209e808e72c433b478864e19c867e48142034cf800e49740977239dca7df406702582021788065080da0e17e997904ac33a08081290ced8a662a85b2625409702598c50cdc6821af93c50cac32a43195fd0cac5b217996590c9c32a55842cf2f0802e01485ea1799c6a0c982ce63343330cc982617398090ccc5b217998110cac4be574432771a85aa63f990a00685e682498c90c5c95261443130c49b7a16c9b6d0c4c5e61739b650b4d56a57284e258141a71338bc232a802e06985ea42a42cf12f97390abce360a984c21368fe108fc23e67141e71749a0d067c1e60a985b606798f50a9d2865f341e739284c213685b65f941cb64484f25d241bb0728e35062ce3606e85b6062417b05e81e66fe85d270e41e705e85ea16d9c15072c1ba16e9bea61384be6e441bb6e8980e12f9b69062ce4a641417b659993616e994d05cdaea40d84e26f841275919ba2138980d045c47e50185ea41440eb13995a5038e00a55e40d75738e2255640d33f296664eb81ca60985ce5e940b36a89aee16e9abd015d1565b9405358b963900ec022015971d00bc17a7ab9a8d007c0b246180ea41180e2421802e0e783aa3df80423ef82920079076263826600e908e75b86ee27585c6730403b3df82660108fbe50d9069007c01e46180b23df802e0108fbe03a904603890860e783aa30c8f0203580d2423401f46180b23df802e0108fbe03a9046038908600e801e0e883aa09c80b60e08052629861662640eb46180b2038908600b839e00e801e0ea8f923d589a63df827202d80422848fbe)))) (q (q (q (ReplayFast.packedGroup 6 0x51c4be13c9b92051990638d85ba6da824e39c808a243889209f82e672c414717a9b7504dc14604d852d021c27602184b612f955906fd3c2003927d06ac30674d418b00380b505dc982256850213582f504ec8da4ae412f06a911205792b9047c386011c0464f0410787288de8594057015917d01dc05645f800e449406b062841e13a84f65734057015800e33c911d015c11e3128076461917633182860158386444806a0998106457943645a41072718e3e0bf8e120419119047d1863c88cc60aa828501dd1863c88cc60a182aa46191023318286312826204b9db632491362cf867e04780760b2412f4618c1e01591864408c4a04b86ca44a85c2444412f4619102312826245d8a0a2698cc60a181be307812e39687ca072912a0a296da863994a19f88b602f913605d813a45a41cb461805506fccba64e82c6444418b062841d06dc2d20c984ca12d9571067c33a0cc97a5062d56e137955905fd8ce12e98c904cc1b629d885d01fc06e01f82e9038c8ee75140cb266826d030d4a200392d501dc0c203240470109275008d90212f9755005ccaa038802201184961b284063078caa005818a07a81e21b8817e01394da05992ca4d284ee0c1a1fe534401732b8caa109801610e83ee1a9869a735846e7428ea611781cd008c046125843a1018aca0e78b7a008819e0728c160fb845e0fc835204c8cae73588fa01d846d04ccaca2de80461018496008819e305839e072843a0fb83f20d4845e18a8cae327894e01dc9521a28bf9008c1321a7804607a8b7a078842606f807610e84062b2839e1b8804e13b84a600881de05f92ca1209462534816653782664d286fe63c41eb1a8843a1a796bd078c43a078845e07441bf0f581ca06f81e31a880461a7867a19586ca18d86e2085805a4a584ee4ca863a51641cb2de804612584062b2819e0fb869a74281ca11b9cd5072c42610e807681c41bf1a880460f586ca04c86e21a7863601384ee05f92ca53694625348166099861220f934905fc00e19292ad059d2ca01094d904ccb7a038c43a0e783c9011c04632a8cae34940471258caa38d80e207281322b2839e01181e22dc8391011c49632a842638d80e2072813201d843a0e781660118cae2808b7206f828608b817e09041e332b8a01072d57642e966d059c49632a81ca10e84060e7838205983ca2514167003804252c92260588165072ccaa125840638d81e225689c626e86e21a79d6a25181d68078266072994d078c49632a8e3604c86e2101842601d82f60a6897684882ea4538cae0e1a0fe5b441df11d81d31508bf9073cc0607b8bf9059c25a5d2413332a8131053c266807413312586aa38d40cf08781a502cc67a1958059028d45e4a5932a7ec8d66393831e516405b51780424a5405745d8042444400b003867a19d91c9001c00616e805a5b9827a015800a752824a013400b0e296e609e805a00185ba015831a5388a22231800a0ca96560c69ef204c81b6772804d015c382663400b10096e5001c05a001800a015a2460879975015c0b201580ce013800a001805a50b96e6014869e18d997614f838e4304057002805a5b980a201541330c58c91033c05a00296e6028c2e265d409f08a8335002c05a00280065b9942e03380a202740b31b8942d027c0b25ad8fca07d844a50b805208d853e1539a326ab809e7ef869e0ef9a9a36f875a16540cf016800a02c96b63f281f611280066ac96e6007a2460ce80525918b660339a9e7a381e259d40cf21981de11e9139002c05a5ad800a618942e5b98006028833a07480ce5ad8fca591844a2fd847a3249bf645140cf50b96e600180a20169646001942e0ca96e6028963a1aa8cb223a96d1028c6020949f35002c006002939e0838411002c05a5ad8fca1128006002942e0ce853e68c846a1a79a9a18d86124e9816249c400b014939e12b400750b80060ce83ea0538fca5b9805a64e9aaa0c0800a19c844a5ad80ce16481ce02840cf36f9d0e04c9f7a618400b50b83ea0538fca6ac993a6aa8a960029a3264e9aaa0338eae0f49d0e372813216298621d685526a6400b64e9aaa2d580ce3ab83d20ef9d0e372848a162800a19283d9033d93a7249aa9028c3ae65d400764e8a8e016993a6aa83026ac96e63f280066ab80a26a980ce05983d2372859207381ea65d83ae5ad41672d49ab22a596e62e081fa21a9a9e0f080b1033c7723f240a364e9aaa2d48a960338969001c05a0019ab26a98c7a3f2844e0c08c921dc95ae4f140073f2805a64e9aaa0c09ab25b9877231d8bf202c886a07c80a23ae8ebe0f48e6a7418dca33e8006166804211299767fa96b5016c40a0ce836264e8dde16c85e65b99baa0168a9e0c084327e78d9a741821a14784860d5800e0599875147c1ea67d83ae5bc43572a784327e78d9a741805a0c08486003875a00199f6702886a0d59c0d086ca9e10c9f9e3669d0601681ce121800e001816667d886a61d821a703440b17985b20d8942e64e8dde) (ReplayFast.packedGroup 6 0x548036141869e0ae8ce275a8416051404300d86a23b181c900dc49200d86a22e696e60ed80d100dc69e1a896e600783a618082b22518162067402775b800f01c801a00d800e07a804601086ca019827a3da94ce07e8efe016828e00984920588079011c01a0038f6a01792c601180ce02082be32aa189011c046017800e4b1801a00d81ea01580964ad88de223a18d025d2c6282899a4fd929604e8205011c00e0068f6a00d81ea09e804619f81fa00d800e011805e4b18a0a4b1801a07a801e3bf88ae0d692964af86664ad408341692b5003c01a09e8036003805e020826219d809664487621ce9941025c01a0208676025800e264827a017826202980aa33c8a0a26692b264480ca15d8d5264e82be2c6830e24540ab00681f9029c676098800e00698aa0e2991215d993a0af92e268092d1025c01a0208676003805e098827a76d8caa02598aa006827a76d8caa6538b420e2a15263e974a4b887c221b9945025ddb6307826272a88b63b6408300391c633c91cd017c3424bd403700d8072046801a09e838212483b2017810e02a8f6a6258b8a123840e62d9736630886e033405f006827a1b2805e06298a900dc072046801a09e86ca06f825e0cb80aa01793be00d91e501cc01a092405f01c805d019c00e0049226096867e19481be5179db64fd8e1252789b6533800e52c8caa02980563b681c60df405f003805e0e0808201980b632a82b6124405f003805d020c38217b407301c8b8a003801212380b67db80964ef91e6011930e05a8a1a26380de0e083062da828a020973606698a21bb9f4a02f822e75b8055025c00e19f81ea0e098a2113844a62f96ca5a140730068011017c1ea19f804500fc13e064403379e87ae854402b0b582a20b7898225f895e0db9186177801a5b98db64e09d6a1a8894600f81a6045805e089a02e20d401b271810a00c801a0a8850e01c802a30c8caa1b886a21a6852e5c981ae7fb401b00a80320429f7e1a8801a8228caa124846614b407301c802a00c80f60db829501cc10a1b8803232a8c3200a81f627180721c9849202580ae1a88136408850206940af1a881ae14b407332a9f7e12486a2060852d00ac0720e6802a00c810a124843a00c8c2630b8caa32b810a271801e47e82720f7953a12a835e2ff820e14b402b00c89c600a829e03982f64f689227db40731b8807227191fa00c810a00790220e68c3232b8c2e30983de04493da54e84aa1cb8cc901cc6e200c810a1cd807204a82de437815a27191fa00780760cf9e021cb89060ea90b614480fa01b9fe61d881060478e060d2857a2fd84d101cc032042873627191fa00782da0b8807270b850a02b8c9e31183a230b8369056c03200782f1044c03232a8c3204289c6408a0b20e182fa0919f26110849102ed2ce4a586fe495405f00386ca017949a51381aa529407b09a804201e403f01e866200f811101ec00e1b29392080945206a94b900fc00e05888d202e807a51694d61bf803d02ec6ca09987a202e9d71044c00e4d194ce05683060998fb206540ab02a8111033c4b24ae40331248c9204289c63c6902a3288c4600c8f3e71a8c4e007834e0e884a203440333ed82f65b296e61a885aa12480ce00c81760b3811503cc0165e486a203c417b0778179051c01607886a2051418f079818e63185b667d418f16e85ea62940f303c818e13c823e5dc85ba5e5418f67c9a2a16e9a09043c18e04340f367880f2671408b022852d050c29a06c836e06881da08b40ef05081b9023c38203b9932257808d050c2ae38d81ce16e84f21364133752869a5b385aa7b9814204c41e767981e662a41df07784c249b41f7271829a14341eb470804248940a32ab82361248caa32b852e41481ea71c80a202c8ede46b804d02cc1d6059868602c996e07d41eb1248caa14b895228f897628e8a36593823a0758b4603f82fa0ac82260a095ee12d961d028c49232a8c1e07a895225d8232028823a03f83f60bd40a31248a3a08c81522c98946075897225d801e1a8869e0b0851612a8366807826612880a2566860a567423344c86a208c41eb32a826e14b849232b8caa2ab823600786a212a81ea2c9836609d827a150a0e109bc49232b8caa2ab8236007826e0dc84aa07589462c98366807826609d854211a80fe08783ce0ad42772ff88ea5c8426f1248cae32a8aae414823a0fd824308d847e16d9f36305843e5f48c3908ec38238b423723ea16108ac24e1a6821b7a89d69085c1d607b81f63d8816507ec38a62a41f708e922507cc38a019400b00292ca1a191c1078c17a07284f2077c1e258341470058e3605181dd07ac1ea43741cb07282ed07bc38201941eb0499f720dd964613c85b63e5412713884e660785b204941c3070979d078c1e217a85b66ea41e364985ba64341df13685ea39298f5073ce3606e8fe213091fe0a941cb072981216d9825072c5ea1749809051c01605181ce39284c2072984d073c01605191ea5cf81cb17a8e35)) (q (ReplayFast.packedGroup 5 0x9c006000993a243841a005893246197f20ac9e7a0578026350402b0758006000993a243841a005893246197f279e94da308801a0ae9761009c00264e91860ac815e001890e106801624c9e7a15fa01e251801a409976230894d9008c00664e890e1069e7a00d8022646400312486e2001801600d80020ff802603b824e7c78041009c02a00140030098006005890e00d814624c81fe00680320004027001801600d802e051817a00184362988ede009402f001801600d822a0ed80ed00ac0160ed402711985a9006c00e00f400b007869a05b400712480361b2800600686e2002852e2f0808606d81a632a8cb2095805200b869a1a9822a31d85e650a8a0207582ba25182b253794da059934a555955e2128a1e33387d60c189e5002c00a32b802600a8ed2127402b001800a32b802600a803632a905200682420ba8aae1158c0500ae24601b821e08484c5009c00a32a846689186e2001801a570804230d8026088810203f95a22d38c05009ca3a25d895200680360be953685480a2281400b119a2461b88006006804a32c800a2e68026254896e5709f2610b810223f953610840270128cb20018252009807e3ee84c5009c00600686e2119804a0028946075938280782660aca24605486ca087802a6b8830a72f80c1002ca3a0948db608696e5001c6e200d8046414800608e800a36e827a89186c609280b1002c04600d823a414834611f909a009875e002825a07a404b00d83b60454047001840232c8caa001a0965b981ee36d81f2009846604c820a04881d6085a01d001c03606d8bc214b86e20698caa32c827a001824a7c1804e7cf809d010c0367c9808a09f403700d849100fc946075814d00dc036005803e32a804201280d613f84e655b40431b8875600d8caa003801600f81d6251869e0248cae1a88042011827601d8156016812615e96465e997be281860a33496be519405b0708099011c036005803e1a89131010c03632a86a2005803e44c803632b86aa2808bde05240371b8803500fc6e200d803e04f83f500fccaa00586e21a780261d5803e2ab8bfa30185421188e9611c8a0500fc6e2005803e32a869e00987560118cae08da246010a1ba5c840470758946807826656580ea563404308988ea56c972100fc01e23e8caa30d8c2a32b803e7bb895254e827689140371a78026010803614186a2011841a063404700d8ec601080f2141404300d85061a78042126845a146808e074a169010c042) (ReplayFast.packedGroup 4 0x395802626483b22de89c60f98c8e2f48c1e30088b600e800204b905601540034618022001800e00b86ce00a8b7a00782aa0fe8b922e689c60f98bd20f18c8e3078c0222d803a00480020058ca638e8e5600989920ec92ba05080e223a801a02e92b61ac829100ed1864ae8152891880a03892b5009c00e4618b42001801e00a803a1b386da0aa81720e580b609e802613784ea05f98e65cea24613ea02e0d6968a24798e1009d8ce16f85f213d990e64980261199f7d00ecb42008d93a00a4007008800600acbfa0078039001c022001801e2d08b1e00a800b0c4800900ecbd22f18009008d93a001d186395801e018890e001840e79e8ac21068b420aa8b920e583c600b800e01786ce4ae8f6a008812e13a835a647968e2479919008d186553975655487a24ad85867b78039001c01e00183ca00840471b3800d010c0da17d9059000c00201a403f00086c100dc0020314033000966900bc0020b1402b00084cd009c0020de40230008445006c0025ab40170009581004c0023ca400f0008011002c0020f8400732e8003001801e0008ac2003800a0e9400f461800e001800264e890e106801624c918610382b25fc81d600a80260a1883a0ee87a20068021))) (q (ReplayFast.packedGroup 2 0x1b68009004c0120008b1e001801e0118009004d1860008b3e00792ba4ad92c600382aa01083f9002d93a0028031000d1860098006395801e008800e00b86ce26482aa0ec800202d827a05f98e663384ea114973a13e9689000d1860078022001800e00a8b922e683c600b86ce0aa83fa) (ReplayFast.packedGroup 1 0x8756001800a10a8322061876a735803d002d1861d58035001d18628880361da40030008b1e001801e004800e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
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
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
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
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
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
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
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
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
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
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  intro h16 h26 h64 h78 h87 h88 h90 h92 h93 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u125 := (R u126 (R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109) 126)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25101 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [19,59] [16] 1 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z986,(zp true [21,26,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1859,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z1859,Z1859⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(zp false [24,29,53] [] 0 0 (by decide)),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z185,(zp true [7,11,31] [] 0 0 (by decide)),Z185,Z185⟩,⟨Z1115,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),Z1115,Z1115⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,20,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.conC 1 (by decide))⟩,⟨⟨(R Z379 u16 16),(zp true [11,21,62] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1333 26),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(zb 33 0 (by decide))⟩,⟨⟨Z618,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z618,Z618⟩,⟨(R u93 (R u87 Z1600 87) 93),(zp false [3,29,33] [] 0 0 (by decide)),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨Z2628,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [21,62] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z1004,Z1004⟩,⟨Z1888,(zp false [5,30,39] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk43.2.2.2.2.2.1,(zp false [29,30,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u87 Z1187 87),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨(R Z405 u88 88),(zp true [11,41,62] [] 0 0 (by decide)),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1410 u92 92),(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u64 Z2452 64),(zp false [17,18,39] [] 0 0 (by decide)),(R u64 Z2452 64),(R u64 Z2452 64)⟩,(zb 38 5 (by decide))⟩,⟨⟨(R Z746 u16 16),(zp true [14,31,41] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1617,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z1617,Z1617⟩,⟨(R u120 Z2672 120),(zp false [18,54,57] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zp true [7,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R (R Z1063 u23 23) u29 29),(zp true [26,41,62] [] 0 0 (by decide)),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2006,(zp false [6,29,33] [] 0 0 (by decide)),Z2006,Z2006⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R Z294 u78 78),(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1218,(zp false [5,29] [46] 0 1 (by decide)),Z1218,Z1218⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 14 3 (by decide))⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1428 26),(zp false [3,6,29] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk113.1.1.1.1.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 47 3 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u112 112),(zp true [19,21,31] [] 0 0 (by decide)),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R Z2757 u56 56),(zp false [20,29,39] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z158,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z158,Z158⟩,⟨Z1099,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1099,Z1099⟩,⟨Z2053,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2053,Z2053⟩,(R (R u126 (R (zl 61 1 [60,63,53,45,29] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨(R u87 Z343 87),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1313 26),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u93 Z1517 93) u125 125),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 53 5 (by decide))⟩,⟨⟨(R Z930 u90 90),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1779 u102 102),(zp false [5,17,57] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2816 120),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩,(zp true [14,31] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [21,26] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z992,(zp true [21,31,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1869,(zp false [5,24,57] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.2.1.2.2,(zp false [24,51,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z189,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z189,Z189⟩,⟨Z1129,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1129,Z1129⟩,⟨Z2176,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2176,Z2176⟩,(zb 0 5 (by decide))⟩,⟨⟨Z384,(zp true [11,26,62] [] 0 0 (by decide)),Z384,Z384⟩,⟨Z1365,(zp false [20,29] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 33 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1605,(zp false [3,29,54] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨Z2652,(zp false [18,24,30] [] 0 0 (by decide)),Z2652,Z2652⟩,(zp true [7,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1008,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1008,Z1008⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [29,33,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z247,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z247,Z247⟩,⟨(R u87 Z1191 87),(zp false [5,9] [46] 0 1 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨Z455,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨(R u26 Z1416 26),(zp false [24,30] [46] 0 1 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 41 3 (by decide))⟩,⟨⟨Z755,(zp true [14,35,41] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1627,(zp false [5,9,30] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [31,62] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2021,(zp false [6,29,54] [] 0 0 (by decide)),Z2021,Z2021⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [7,35,62] [] 0 0 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1225 u23 23) u56 56),(zp false [9,20] [40] 1 0 (by decide)),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1432,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z1432,Z1432⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 48 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [19,21,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u126 (R u120 Z2762 120) 126),(zp false [20,53,57] [] 0 0 (by decide)),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z162,(zp true [38,62] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1103,(zp true [31,41,59] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2060,(zp false [9,17,24] [] 0 0 (by decide)),Z2060,Z2060⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z354,(zp true [11,14,26] [] 0 0 (by decide)),Z354,Z354⟩,⟨(R u26 Z1317 26),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 25 4 (by decide))⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1531 26),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨Z2575,(zp false [17,29,39] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 54 5 (by decide))⟩,⟨⟨(R Z934 u90 90),(zp true [19,35,62] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,(zp true [14,41] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [21,35] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z996,(zp true [21,35,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1879,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z1879,Z1879⟩,⟨(R u26 Z2962 26),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z193,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z193,Z193⟩,⟨Z1141,(zp true [38,59,62] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z2201,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z2201,Z2201⟩,(zb 3 2 (by decide))⟩,⟨⟨Z392,(zp true [11,31,41] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1385,(zp false [20,51] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 35 3 (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [14,21,59] [] 0 0 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u87 Z1609 87) 93),(zp false [3,39,53] [] 0 0 (by decide)),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u120 Z2660 120),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zp true [7,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [26,62] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1025,(zp true [26,31,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1955,(zp false [6,17,24] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk107.2.2.2.2.2.1,(zp false [29,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z267,(zp true [7,26,62] [] 0 0 (by decide)),Z267,Z267⟩,⟨(R (R u87 Z1195 87) u88 88),(zp false [5,17] [46] 0 1 (by decide)),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨(R u26 Z475 26),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1420,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z1420,Z1420⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 42 2 (by decide))⟩,⟨⟨Z774,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z774,Z774⟩,⟨(R u64 Z1634 64),(zp false [5,9,57] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u93 Z1077 93),(zp true [31,35,59] [] 0 0 (by decide)),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2043,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2043,Z2043⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z328,(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),Z328,Z328⟩,⟨(R u93 Z1292 93),(zp false [9,29] [46] 0 1 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 18 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u93 Z1497 93),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,24,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 51 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [19,26,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1742,(zp false [5,17,24] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R u126 Z2778 126),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z167,(zp true [41,62] [32] 0 1 (by decide)),Z167,Z167⟩,⟨Z1107,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1107,Z1107⟩,⟨(R u120 Z2081 120),(zp false [9,17,33] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u125 125) u128 128)⟩,⟨⟨Z360,(zp true [11,19,26] [] 0 0 (by decide)),Z360,Z360⟩,⟨(R u26 Z1321 26),(zp false [17,29] [40] 1 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨Z602,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102) u112 112),Z602,Z602⟩,⟨(R u126 (R u93 Z1549 93) 126),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,⟨bk49.2.1.1.1.1,(zp false [17,29,57] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 59 1 (by decide))⟩,⟨⟨(R Z959 u23 23),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u87 Z2828 87),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(zp true [14,59] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1000,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1000,Z1000⟩,⟨Z1884,(zp false [5,29,39] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u126 Z2984 126),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,19,21] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1145 u88 88),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2206,(zp false [9,24,30] [] 0 0 (by decide)),Z2206,Z2206⟩,(zb 5 1 (by decide))⟩,⟨⟨Z401,(zp true [11,35,62] [] 0 0 (by decide)),Z401,Z401⟩,⟨Z1404,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1404,Z1404⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,18,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 37 3 (by decide))⟩,⟨⟨(R Z695 u16 16),(zp true [14,26,59] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 (R u87 Z1613 87) 93),(zp false [5,6,29] [] 0 0 (by decide)),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u120 Z2666 120),(zp false [18,29,51] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zp true [7,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [31,38] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1038 u88 88),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1965,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z1965,Z1965⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z272,(zp true [7,31,41] [] 0 0 (by decide)),Z272,Z272⟩,⟨(R (R u87 Z1199 87) u88 88),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zb 13 5 (by decide))⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1424 26),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨Z809,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z809,Z809⟩,⟨(R u64 Z1643 64),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zp true [11,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1095,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1095,Z1095⟩,⟨Z2048,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,(R u126 (zu 61 1 [53,45,29] (by decide)) 126)⟩,⟨⟨(R u87 Z334 87),(zp true [7,41,62] [] 0 0 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1309 26),(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1506 93),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 53 1 (by decide))⟩,⟨⟨(R u26 Z894 26),(zp true [19,31,35] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1756,(zp false [5,17,39] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,(zp true [14,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z178,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z178,Z178⟩,⟨Z1111,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1111,Z1111⟩,⟨(R (R Z2097 u102 102) u112 112),(zp false [9,18,30] [] 0 0 (by decide)),(R (R Z2097 u102 102) u112 112),(R (R Z2097 u102 102) u112 112)⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨Z369,(zp true [11,21,26] [] 0 0 (by decide)),Z369,Z369⟩,⟨(R u26 Z1325 26),(zp false [17,51] [46] 0 1 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 31 3 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1578,(zp false [3,24,57] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨Z971,(zp true [19,59,62] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1849,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z1849,Z1849⟩,⟨(R u120 Z2872 120),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(zp true [19,21] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zp true [19,59] [32] 0 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z989,(zp true [21,31,35] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1861,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z1861,Z1861⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(zp false [24,29,57] [] 0 0 (by decide)),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z186,(zp true [7,11,62] [] 0 0 (by decide)),Z186,Z186⟩,⟨Z1126,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u112 112),Z1126,Z1126⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,20,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z380,(zp true [11,26,31] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1360,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1360,Z1360⟩,⟨Z2329,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z2329,Z2329⟩,(zb 33 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u93 Z1601 93),(zp false [3,29,39] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2648,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z2648,Z2648⟩,(zb 63 3 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [26,31] [16] 1 0 (by decide)),Z35,Z35⟩,⟨Z1005,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z1005,Z1005⟩,⟨Z1889,(zp false [5,30,53] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk107.2.2.2.2.1.1,(zp false [29,30,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,19,59] [] 0 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1188 87),(zp false [3,39] [40] 1 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 7 3 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1411 u92 92),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2457 u16 16),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 41 0 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1618 87),(zp false [5,9,24] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u120 Z2673 120),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(zp true [7,62] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [31,59] [16] 1 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R Z1064 u23 23) u29 29),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2017,(zp false [6,29,39] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [7,35,41] [] 0 0 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1222 u23 23),(zp false [5,53] [40] 1 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2241 107),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z512,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨(R u26 Z1429 26),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u113 Z2521 113),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 47 4 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u112 112),(zp true [19,21,35] [] 0 0 (by decide)),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2758 u56 56) u62 62),(zp false [20,29,51] [] 0 0 (by decide)),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z159,(zp true [38,41] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1100,(zp true [31,38,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2054,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2054,Z2054⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u87 Z346 87),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1314 26),(zp false [17,20] [40] 1 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk107.2.2.1.1.1,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 23 2 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u93 Z1518 93) u125 125),(zp false [3,18,29] [] 0 0 (by decide)),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 54 0 (by decide))⟩,⟨⟨(R Z931 u90 90),(zp true [19,31,59] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1780 u102 102),(zp false [5,18,29] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,(zp true [14,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [21,31] [16] 1 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z993,(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),Z993,Z993⟩,⟨Z1873,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z1873,Z1873⟩,⟨bk113.2.2.2.1.2.1,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z190,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z190,Z190⟩,⟨Z1138,(zp true [38,41,62] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z2177,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z2177,Z2177⟩,(m.conC 5 (by decide))⟩,⟨⟨Z386,(zp true [11,31,35] [] 0 0 (by decide)),Z386,Z386⟩,⟨Z1371,(zp false [20,29] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 34 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,19,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u87 Z1606 87),(zp false [3,30,39] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2653 u56 56),(zp false [18,24,54] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zp true [7,19] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1009,(zp true [26,31,38] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [29,33,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z261,(zp true [7,21,59] [] 0 0 (by decide)),Z261,Z261⟩,⟨(R u87 Z1192 87),(zp false [5,17] [40] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,29,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 11 2 (by decide))⟩,⟨⟨Z459,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨(R u26 Z1417 26),(zp false [24,53] [46] 0 1 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u49 Z2505 49),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 41 4 (by decide))⟩,⟨⟨Z758,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z758,Z758⟩,⟨(R u64 Z1629 64),(zp false [5,9,33] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zp true [11,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z87,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z87,Z87⟩,⟨(R u87 Z1071 87),(zp true [31,35,38] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2025,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2025,Z2025⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (zp true [7,37,41] [] 0 0 (by decide)) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R Z1226 u23 23) u56 56),(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 17 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1433,(zp false [3,9,39] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk49.1.2.2.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 48 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u126 Z2769 126),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z164,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),Z164,Z164⟩,⟨Z1104,(zp true [31,41,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2062,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2062,Z2062⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z356,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z356,Z356⟩,⟨(R u26 Z1318 26),(zp false [17,24] [40] 1 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 25 5 (by decide))⟩,⟨⟨Z592,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z592,Z592⟩,⟨Z1533,(zp false [3,20,29] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(m.conC 9 (by decide))⟩,⟨⟨Z936,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z936,Z936⟩,⟨Z1807,(zp false [5,20,29] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R u120 Z2821 120),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(zp true [14,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z997,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z997,Z997⟩,⟨Z1880,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z1880,Z1880⟩,⟨(R u126 Z2973 126),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z194,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z194,Z194⟩,⟨(R Z1142 u88 88),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2202,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z2202,Z2202⟩,(zb 3 4 (by decide))⟩,⟨⟨Z394,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z394,Z394⟩,⟨Z1400,(zp false [20,53] [40] 1 0 (by decide)),Z1400,Z1400⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 37 0 (by decide))⟩,⟨⟨(R Z692 u16 16),(zp true [14,21,62] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1610 93),(zp false [3,39,54] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u120 Z2661 120),(zp false [18,29,30] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zp true [7,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [31,35] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1031,(zp true [26,31,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1956,(zp false [6,17,29] [] 0 0 (by decide)),Z1956,Z1956⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z268,(zp true [7,31,35] [] 0 0 (by decide)),Z268,Z268⟩,⟨(R (R u87 Z1196 87) u88 88),(zp false [5,20] [40] 1 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u26 Z478 26),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1421,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),Z1421,Z1421⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 42 5 (by decide))⟩,⟨⟨Z775,(zp true [14,38,41] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1636,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1636,Z1636⟩,⟨bk113.2.2.1.1.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [35,59] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u93 (R u87 Z1082 87) 93),(zp true [31,35,62] [] 0 0 (by decide)),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2044,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2044,Z2044⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩,⟨⟨(R u87 Z329 87),(zp true [7,38,41] [] 0 0 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u93 Z1293 93),(zp false [9,53] [46] 0 1 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 18 1 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1498 93),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,24,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 51 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1749,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z1749,Z1749⟩,⟨Z2787,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z172,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),Z172,Z172⟩,⟨Z1108,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),Z1108,Z1108⟩,⟨Z2082,(zp false [9,17,51] [] 0 0 (by decide)),Z2082,Z2082⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z363,(zp true [11,19,31] [] 0 0 (by decide)),Z363,Z363⟩,⟨(R u26 Z1322 26),(zp false [17,29] [46] 0 1 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 Z2312 45),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 31 0 (by decide))⟩,⟨⟨Z604,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z604,Z604⟩,⟨(R u126 (R u93 Z1554 93) 126),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u126 (R u93 Z1554 93) 126),(R u126 (R u93 Z1554 93) 126)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,30,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 59 2 (by decide))⟩,⟨⟨(R u87 Z967 87),(zp true [19,41,62] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1833,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z1833,Z1833⟩,⟨(R u87 Z2833 87),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(zp true [14,62] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1001,(zp true [21,38,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1885,(zp false [5,29,51] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u126 Z2989 126),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [7,19,31] [] 0 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1147 u88 88),(zp false [3,17] [46] 0 1 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,24,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 5 2 (by decide))⟩,⟨⟨(R Z402 u88 88),(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1407 u92 92),(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 37 5 (by decide))⟩,⟨⟨Z696,(zp true [14,26,62] [] 0 0 (by decide)),Z696,Z696⟩,⟨(R u93 Z1614 93),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u120 Z2667 120),(zp false [18,29,53] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zp true [7,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [31,41] [16] 1 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1967,(zp false [6,24,57] [] 0 0 (by decide)),Z1967,Z1967⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨Z273,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z273,Z273⟩,⟨Z1212,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1212,Z1212⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1425 26),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 47 0 (by decide))⟩,⟨⟨Z811,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z811,Z811⟩,⟨(R Z1646 u16 16),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2731 u125 125),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z2731 u125 125),(R Z2731 u125 125)⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [37,47] [32] 0 1 (by decide)) u102 102) u112 112),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1096,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z1096,Z1096⟩,⟨Z2049,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2049,Z2049⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨Z335,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z335,Z335⟩,⟨(R u26 Z1310 26),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 20 1 (by decide))⟩,⟨⟨Z565,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨(R u93 Z1509 93),(zp false [3,17,24] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 53 2 (by decide))⟩,⟨⟨Z906,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z906,Z906⟩,⟨Z1771,(zp false [5,17,51] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩,(zp true [14,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z179,(zp true [59,62] [16] 1 0 (by decide)),Z179,Z179⟩,⟨Z1112,(zp true [35,59,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z372,(zp true [11,21,31] [] 0 0 (by decide)),Z372,Z372⟩,⟨(R u26 Z1326 26),(zp false [17,53] [40] 1 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk109.2.1.1.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 31 4 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1579,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1579,Z1579⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(m.conC 7 (by decide))⟩,⟨⟨(R u87 Z979 87),(zp true [21,26,31] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1850,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z1850,Z1850⟩,⟨(R u120 Z2878 120),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(zp true [19,31] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [19,62] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z990,(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),Z990,Z990⟩,⟨Z1862,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z1862,Z1862⟩,⟨Z2893,(zp false [24,30,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z187,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z187,Z187⟩,⟨Z1127,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u112 112),Z1127,Z1127⟩,⟨Z2155,(zp false [9,20,57] [] 0 0 (by decide)),Z2155,Z2155⟩,(zb 0 4 (by decide))⟩,⟨⟨Z381,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z381,Z381⟩,⟨Z1361,(zp false [20,24] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(zp true [14,19,21] [] 0 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u93 Z1602 93),(zp false [3,29,51] [] 0 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2650 u56 56),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zp true [7,11] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [26,31] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1006,(zp true [21,59,62] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1890,(zp false [5,33,39] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk107.2.2.2.2.1.2,(zp false [29,33,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,19,62] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1189 87),(zp false [3,39] [46] 0 1 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2225 43),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 7 5 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1414 26),(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 41 1 (by decide))⟩,⟨⟨(R Z748 u16 16),(zp true [14,31,59] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z1625,Z1625⟩,⟨Z2674,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2674,Z2674⟩,(zp true [7,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [31,59] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1065 u23 23),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2018,(zp false [6,29,51] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R Z296 u102 102),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1223 u23 23) u56 56),(zp false [5,53] [46] 0 1 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2242,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(zb 14 5 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1430,(zp false [3,9,17] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2759 u62 62),(zp false [20,29,53] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102)⟩⟩,⟨⟨⟨Z160,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z160,Z160⟩,⟨Z1101,(zp true [31,38,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2056,(zp false [9,17,20] [] 0 0 (by decide)),Z2056,Z2056⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨Z348,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z348,Z348⟩,⟨(R u26 Z1315 26),(zp false [17,20] [46] 0 1 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 23 5 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1519,(zp false [3,18,39] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 54 1 (by decide))⟩,⟨⟨Z932,(zp true [19,31,62] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R Z1782 u102 102),(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2818 120),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [21,31] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z994,(zp true [21,31,59] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1875,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z1875,Z1875⟩,⟨(R Z2942 u125 125),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z191,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z191,Z191⟩,⟨Z1139,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z1139,Z1139⟩,⟨Z2178,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),Z2178,Z2178⟩,(m.conC 11 (by decide))⟩,⟨⟨Z388,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z388,Z388⟩,⟨Z1383,(zp false [20,33] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 35 1 (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(zp true [14,21,31] [] 0 0 (by decide)),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u87 Z1607 87),(zp false [3,33,39] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2654 u56 56),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zp true [7,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [26,59] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1018,(zp true [26,31,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk109.1.2.1.1.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [29,39,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z262,(zp true [7,21,62] [] 0 0 (by decide)),Z262,Z262⟩,⟨(R u87 Z1193 87),(zp false [5,17] [40] 1 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨bk107.2.1.1.1.1,(zp false [9,29,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R u26 Z471 26),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1418,(zp false [24,57] [40] 1 0 (by decide)),Z1418,Z1418⟩,⟨bk113.1.1.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 41 5 (by decide))⟩,⟨⟨Z772,(zp true [14,35,62] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1630,(zp false [5,9,53] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zp true [11,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1072 87),(zp true [31,35,41] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2026,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2026,Z2026⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z300,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z300,Z300⟩,⟨(R Z1227 u56 56),(zp false [9,24] [46] 0 1 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 17 4 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1493 93),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 51 0 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [19,21,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,17,20] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112)⟩⟩,⟨⟨⟨Z165,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z165,Z165⟩,⟨Z1105,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),Z1105,Z1105⟩,⟨Z2064,(zp false [9,17,29] [] 0 0 (by decide)),Z2064,Z2064⟩,(R (R (zl 62 1 [63,60,58,54,46] (by decide)) u125 125) u128 128)⟩,⟨⟨Z357,(zp true [11,14,62] [] 0 0 (by decide)),Z357,Z357⟩,⟨(R u26 Z1319 26),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨Z593,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z593,Z593⟩,⟨(R u26 Z1536 26),(zp false [3,20,39] [] 0 0 (by decide)),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z957 u23 23),(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨bk107.1.1.2.1.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [21,41] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z998,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z998,Z998⟩,⟨Z1882,(zp false [5,29,30] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u126 Z2978 126),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,14,31] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1143 u88 88),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2203,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,(zb 3 5 (by decide))⟩,⟨⟨Z397,(zp true [11,31,59] [] 0 0 (by decide)),Z397,Z397⟩,⟨Z1401,(zp false [20,53] [46] 0 1 (by decide)),Z1401,Z1401⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 37 1 (by decide))⟩,⟨⟨(R Z693 u16 16),(zp true [14,26,31] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1611 93),(zp false [3,39,57] [] 0 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2663,(zp false [18,29,33] [] 0 0 (by decide)),Z2663,Z2663⟩,(zp true [7,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1959,(zp false [6,18,29] [] 0 0 (by decide)),Z1959,Z1959⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z270,(R (zp true [7,31,37] [] 0 0 (by decide)) u102 102),Z270,Z270⟩,⟨(R (R u87 Z1197 87) u88 88),(zp false [5,20] [46] 0 1 (by decide)),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 13 3 (by decide))⟩,⟨⟨Z489,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1422,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1422,Z1422⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 44 0 (by decide))⟩,⟨⟨Z776,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z776,Z776⟩,⟨(R u64 Z1638 64),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [35,62] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2046,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2046,Z2046⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨Z331,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z331,Z331⟩,⟨(R Z1304 u90 90),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1500 93),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk113.1.2.2.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 51 5 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1754,(zp false [5,17,29] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2801,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z2801,Z2801⟩,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z173,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z173,Z173⟩,⟨Z1109,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1109,Z1109⟩,⟨(R u120 Z2085 120),(zp false [9,17,53] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z365,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z365,Z365⟩,⟨(R u26 Z1323 26),(zp false [17,30] [46] 0 1 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 31 1 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u126 Z1560 126),(zp false [3,24,29] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk113.2.1.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(m.conC 8 (by decide))⟩,⟨⟨(R u87 Z968 87),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1837,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1837,Z1837⟩,⟨(R u120 Z2867 120),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(zp true [14,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [21,59] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1002,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1002,Z1002⟩,⟨Z1886,(zp false [5,29,53] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2996 u90 90),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u87 Z1185 87),(zp false [3,20] [40] 1 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 5 4 (by decide))⟩,⟨⟨(R Z403 u88 88),(zp true [11,38,62] [] 0 0 (by decide)),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1408 u92 92),(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,18,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 38 0 (by decide))⟩,⟨⟨(R Z697 u16 16),(zp true [14,31,35] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u87 Z1615 87),(zp false [5,9,17] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2669,(zp false [18,29,54] [] 0 0 (by decide)),Z2669,Z2669⟩,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [31,41] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [26,38,62] [] 0 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1969,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z1969,Z1969⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z276,(zp true [7,31,59] [] 0 0 (by decide)),Z276,Z276⟩,⟨Z1213,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1213,Z1213⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1426 26),(zp false [3,5,29] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 47 1 (by decide))⟩,⟨⟨Z820,(zp true [14,59,62] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨Z2734,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1097,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),Z1097,Z1097⟩,⟨Z2050,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2050,Z2050⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,29] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨(R u87 Z336 87),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1311 26),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z573,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),Z573,Z573⟩,⟨(R (R u93 Z1515 93) u125 125),(zp false [3,17,29] [] 0 0 (by decide)),(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 53 3 (by decide))⟩,⟨⟨Z921,(zp true [19,31,38] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1772,(zp false [5,17,53] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩,(zp true [14,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z182,(zp true [59,62] [32] 0 1 (by decide)),Z182,Z182⟩,⟨Z1113,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u102 102) u112 112),Z1113,Z1113⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,20,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u64 (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u56 56) u62 62) 64)⟩,⟨⟨(R Z375 u16 16),(zp true [11,21,41] [] 0 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1327 26),(zp false [17,53] [46] 0 1 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 31 5 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1582,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z1582,Z1582⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 62 0 (by decide))⟩,⟨⟨(R u87 Z980 87),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1853,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z1853,Z1853⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [21,26] [16] 1 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(zp true [21,31,38] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1863,(zp false [5,24,53] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.2.2.1.1,(zp false [24,39,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z188,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z188,Z188⟩,⟨Z1128,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),Z1128,Z1128⟩,⟨Z2175,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z2175,Z2175⟩,(m.conC 4 (by decide))⟩,⟨⟨Z383,(zp true [11,26,59] [] 0 0 (by decide)),Z383,Z383⟩,⟨Z1362,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1362,Z1362⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 33 4 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [14,19,31] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u87 Z1603 87),(zp false [3,29,53] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2651 u56 56),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [26,38] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1007,(zp true [26,31,35] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨bk45.1.1.2.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [29,33,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z244,(zp true [7,21,31] [] 0 0 (by decide)),Z244,Z244⟩,⟨(R u87 Z1190 87),(zp false [5,9] [40] 1 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,59,62] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1415 26),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk49.1.1.1.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 41 2 (by decide))⟩,⟨⟨(R Z749 u16 16),(zp true [14,31,62] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1626,(zp false [5,9,29] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨Z2678,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z2678,Z2678⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [31,62] [16] 1 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1067 u29 29),(zp true [26,59,62] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2020,(zp false [6,29,53] [] 0 0 (by decide)),Z2020,Z2020⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [7,35,59] [] 0 0 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1224 u23 23) u56 56),(zp false [9,17] [46] 0 1 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1431,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),Z1431,Z1431⟩,⟨bk49.1.2.2.1.1,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 47 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [19,21,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [20,30,53] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z161,(zp true [38,59] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1102,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1102,Z1102⟩,⟨Z2058,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2058,Z2058⟩,(R u64 (zu 62 0 [63,60,30] (by decide)) 64)⟩,⟨⟨Z353,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z353,Z353⟩,⟨(R u26 Z1316 26),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 25 1 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1530 26),(zp false [3,18,51] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk113.1.2.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z933 u90 90),(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1784,(zp false [5,20,24] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u120 Z2819 120),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(zp true [14,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [21,35] [16] 1 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z995,(zp true [21,31,62] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1876,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z1876,Z1876⟩,⟨Z2946,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z192,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z192,Z192⟩,⟨Z1140,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1140,Z1140⟩,⟨Z2200,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z2200,Z2200⟩,(zb 3 0 (by decide))⟩,⟨⟨Z390,(zp true [11,31,38] [] 0 0 (by decide)),Z390,Z390⟩,⟨Z1384,(zp false [20,39] [46] 0 1 (by decide)),Z1384,Z1384⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 35 2 (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1608,(zp false [3,39,51] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u120 Z2659 120),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zp true [7,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [26,62] [16] 1 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1019,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1019,Z1019⟩,⟨(R Z1939 u102 102),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨bk107.2.2.2.2.2.2,(zp false [29,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z263,(zp true [7,26,31] [] 0 0 (by decide)),Z263,Z263⟩,⟨(R u87 Z1194 87),(zp false [5,17] [46] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,29,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 13 0 (by decide))⟩,⟨⟨Z472,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z472,Z472⟩,⟨Z1419,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z1419,Z1419⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 42 0 (by decide))⟩,⟨⟨Z773,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z773,Z773⟩,⟨(R u64 Z1632 64),(zp false [5,9,54] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [35,41] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u93 Z1076 93),(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2032,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2032,Z2032⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z309,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),Z309,Z309⟩,⟨Z1254,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1254,Z1254⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1494 93),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,24,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 51 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [19,21,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1731,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z1731,Z1731⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112)⟩⟩,⟨⟨⟨Z166,(zp true [41,59] [32] 0 1 (by decide)),Z166,Z166⟩,⟨Z1106,(zp true [31,59,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2067,(zp false [9,17,30] [] 0 0 (by decide)),Z2067,Z2067⟩,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u125 125) u128 128)⟩,⟨⟨Z359,(zp true [11,19,21] [] 0 0 (by decide)),Z359,Z359⟩,⟨(R u26 Z1320 26),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z596,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z596,Z596⟩,⟨(R u93 Z1547 93),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 59 0 (by decide))⟩,⟨⟨(R Z958 u23 23),(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,20,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [21,41] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z999,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z999,Z999⟩,⟨Z1883,(zp false [5,29,33] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R u126 Z2983 126),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,14,62] [] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1144 u88 88),(zp true [41,59,62] [] 0 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2204,(zp false [9,24,29] [] 0 0 (by decide)),Z2204,Z2204⟩,(zb 5 0 (by decide))⟩,⟨⟨(R Z400 u88 88),(zp true [11,31,62] [] 0 0 (by decide)),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1403,(zp false [20,57] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 37 2 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u120 Z2665 120),(zp false [18,29,39] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [26,35,62] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1962,(zp false [6,20,29] [] 0 0 (by decide)),Z1962,Z1962⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z271,(zp true [7,31,38] [] 0 0 (by decide)),Z271,Z271⟩,⟨(R (R u87 Z1198 87) u88 88),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 13 4 (by decide))⟩,⟨⟨Z500,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z500,Z500⟩,⟨Z1423,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1423,Z1423⟩,⟨bk113.1.1.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 44 1 (by decide))⟩,⟨⟨Z808,(zp true [14,41,62] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R u64 Z1640 64),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u93 Z1088 93),(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2047,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2047,Z2047⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨(R u87 Z332 87),(zp true [7,41,59] [] 0 0 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1308 26),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 18 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1503 93),(zp false [3,17,18] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 53 0 (by decide))⟩,⟨⟨Z883,(zp true [19,26,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1755,(zp false [5,17,30] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z176,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),Z176,Z176⟩,⟨Z1110,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1110,Z1110⟩,⟨(R u120 Z2094 120),(zp false [9,17,57] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z366,(zp true [11,19,59] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R u26 Z1324 26),(zp false [17,39] [46] 0 1 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk109.1.2.2.2.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 31 2 (by decide))⟩,⟨⟨Z613,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨Z1572,(zp false [3,24,39] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.2.1.2.1.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u87 Z969 87),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1838,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z1838,Z1838⟩,⟨(R u120 Z2869 120),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(zp true [19,21] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [21,62] [16] 1 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1003,(zp true [21,41,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1887,(zp false [5,29,54] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk43.2.2.2.1.2.1,(zp false [29,30,33] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [7,19,38] [] 0 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u87 Z1186 87),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 5 5 (by decide))⟩,⟨⟨(R Z404 u88 88),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1409 u92 92),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,18,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 38 3 (by decide))⟩,⟨⟨Z724,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z724,Z724⟩,⟨(R u87 Z1616 87),(zp false [5,9,20] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u120 Z2671 120),(zp false [18,30,57] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1042,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1042,Z1042⟩,⟨Z1996,(zp false [6,29,30] [] 0 0 (by decide)),Z1996,Z1996⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨Z285,(zp true [7,31,62] [] 0 0 (by decide)),Z285,Z285⟩,⟨Z1215,(zp false [5,29] [40] 1 0 (by decide)),Z1215,Z1215⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1427 26),(zp false [3,5,39] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 47 2 (by decide))⟩,⟨⟨(R (R Z825 u78 78) u112 112),(zp true [19,21,26] [] 0 0 (by decide)),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [20,29,33] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z141,(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),Z141,Z141⟩,⟨Z1098,(zp true [31,38,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z2051,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2051,Z2051⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨(R u87 Z340 87),(zp true [7,59,62] [] 0 0 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1312 26),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 23 0 (by decide))⟩,⟨⟨Z579,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z579,Z579⟩,⟨(R (R u93 Z1516 93) u125 125),(zp false [3,17,51] [] 0 0 (by decide)),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 53 4 (by decide))⟩,⟨⟨Z922,(zp true [19,31,41] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R Z1778 u102 102),(zp false [5,17,54] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2815 120),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(zp true [14,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z184,(zp true [7,11,19] [] 0 0 (by decide)),Z184,Z184⟩,⟨Z1114,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z1114,Z1114⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z377 u16 16),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1330 26),(zp false [17,57] [40] 1 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1591,(zp false [3,29,30] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2626,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2626,Z2626⟩,(m.conC 6 (by decide))⟩,⟨⟨Z982,(zp true [21,26,59] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1858,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z1858,Z1858⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
