import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s32997 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 1315106069256880132) (lf 9150404794865009737744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928551661581) (lf 1135030263614275638) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860933196) (lf 1071947981517602854) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 92919001325703) (lf 878301993096364056) (lf 92919001325703) (lf 92919001325703)) (node (lf 876587) (lf 9371765728147973521432) (lf 876587) (lf 876587)) (node (lf 1990867) (lf 1135039062526001248) (lf 1990867) (lf 1990867)) (node (lf 132507057660081) (lf 8781451911086266007590) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44533509398541) (lf 13087801524) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929043885775664726162) (lf 8855355982071061905448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728715) (lf 1044951123838697520) (lf 1728715) (lf 1728715)) (node (lf 136905641238745) (lf 1062963868517138488) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1237127) (lf 1117009268907638868) (lf 1237127) (lf 1237127)) (node (lf 12953452704) (lf 1144046258291196016) (lf 12953452704) (lf 12953452704)) (node (lf 16443580645) (lf 792710503989641228) (lf 16443580645) (lf 16443580645)) (lf 3391773))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 8855391997673941401616) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 1008919579114340430) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 127554087092280) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9597722763) (lf 98967322124328) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693907620) (lf 9150512885654113337368) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 974937) (lf 1062965519663857672) (lf 974937) (lf 974937)) (node (lf 66528306159701) (lf 8560090984400371990570) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114910844559503) (lf 107215270101046) (lf 114910844559503) (lf 114910844559503)) (node (lf 93694038668630720082395158) (lf 1135043456814481448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980386013) (lf 778296) (lf 16980386013) (lf 16980386013)) (node (lf 1144052860663513322) (lf 130857453863016) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 119307817394325) (lf 1144046257687216240) (lf 119307817394325) (lf 119307817394325)) (node (lf 117111747289221) (lf 136352328220792) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 9003074034455920082956) (lf 15638257831) (lf 15638257831)) (lf 3457327))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 864783497632743448) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 1144046259633373296) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 8560036937906308562980) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95117487743115) (lf 107214598930486) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449403407) (lf 9372062965723380514840) (lf 7449403407) (lf 7449403407)) (node (lf 1728663) (lf 950340894765252622) (lf 1728663) (lf 1728663)) (node (lf 134705544077493) (lf 7010564485504485965872) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10403094675) (lf 116561118134339) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1008906383632629814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709823844560) (lf 855771899257929736) (lf 123709823844560) (lf 123709823844560)) (lf 140204310388927)) (node (node (lf 12819112091) (lf 9371630615761105649680) (lf 12819112091) (lf 12819112091)) (node (lf 15638077637) (lf 1117015864970772576) (lf 15638077637) (lf 15638077637)) (node (lf 136904835915945) (lf 96766553096206) (lf 136904835915945) (lf 136904835915945)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 878301992559493136) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402149) (lf 1144008873553674264) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178595473) (lf 8855446074954330406990) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 6494019617145101828134) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956875) (lf 131954482970736) (lf 9731956875) (lf 9731956875)) (node (lf 132503030833297) (lf 1080962877890625576) (lf 132503030833297) (lf 132503030833297)) (node (lf 1843417) (lf 127557510103144) (lf 1843417) (lf 1843417)) (node (lf 16712130743) (lf 127555160834096) (lf 16712130743) (lf 16712130743))) (node (node (lf 810731505810817156) (lf 139650862964862) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 138552156717132) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 114358336749576) (lf 1892515) (lf 1892515)) (lf 3293449)) (node (node (lf 15101075617) (lf 1080958478233501712) (lf 15101075617) (lf 15101075617)) (node (lf 7181279307) (lf 1144019870683217974) (lf 7181279307) (lf 7181279307)) (node (lf 7449960491) (lf 7010555462912068419604) (lf 7449960491) (lf 7449960491)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 927847086018904080) (lf 99517145063557) (lf 99517145063557)) (node (lf 100344827939109294114947084) (lf 9372026953419035902006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 11409817642) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 92918464454789) (lf 107215269855256) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053936882281627786) (lf 1008911879848591384) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 64327135043605) (lf 1144052858850623584) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919390896) (lf 1044926379994841126) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 82209907429028706310520840) (lf 116561320247380) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 134702322573477) (lf 1135020367069954088) (lf 134702322573477) (lf 134702322573477)) (node (lf 1663131) (lf 116010422566962) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 15972810808) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 13745439023113) (lf 1144030864524427348) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 105565331554358) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 7010564465713276665868) (lf 15906676933) (lf 15906676933)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3195253) (lf 1089541) (lf 1089541)) (node (lf 1035927981128999074) (lf 8855446040869469945872) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100949364644900102929465358) (lf 1144027567935701070) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574827) (lf 12751994942) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403045515) (lf 107215269986344) (lf 10403045515) (lf 10403045515)) (node (lf 3288686631) (lf 8855392002071987912728) (lf 3288686631) (lf 3288686631)) (node (lf 679959) (lf 116009215295500) (lf 679959) (lf 679959)) (node (lf 139104933028083) (lf 855777391849963562) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114910844559501) (lf 954870335600754742) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407757334) (lf 12886376620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232471756) (lf 950373883738456132) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 139105000128748)) (node (node (lf 7969714099905612644488) (lf 139654889758846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5302181895) (lf 1008918478797406284) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 747685508603494414) (lf 16577781927) (lf 16577781927)) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 1134999475274973208) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750395921) (lf 8265096220299510841420) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 792723698129174564) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552868493) (lf 13087801516) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142328850567661928462) (lf 105564660367400) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1108004269683425430) (lf 1098994317085540366) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9150688575524852891828) (lf 936845484885475376) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1677893651) (lf 123158187999299) (lf 1677893651) (lf 1677893651)) (node (lf 66524279021593) (lf 1144014372453990454) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709555343520) (lf 8560027915313891016712) (lf 123709555343520) (lf 123709555343520)) (lf 140204243271870)) (node (node (lf 12819062927) (lf 7527028265980833103888) (lf 12819062927) (lf 12819062927)) (node (lf 15637979273) (lf 138554572701808) (lf 15637979273) (lf 15637979273)) (node (lf 16712016101) (lf 1044913185855307790) (lf 16712016101) (lf 16712016101)) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 918823943845543952) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 954862087250280472) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353741) (lf 1144052857642664014) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 93469628776486) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892706443) (lf 16912842915) (lf 13892706443) (lf 13892706443)) (node (lf 132504104607889) (lf 8264961092519480180776) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777817) (lf 1310815) (lf 1777817) (lf 1777817)) (node (lf 17114783927) (lf 855781789896474674) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087250813060) (lf 1008918479804039244) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8523341879) (lf 1144027566593523790) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 7674512144379207122956) (lf 1990819) (lf 1990819)) (lf 3440913)) (node (node (lf 123708011454609) (lf 819754097892048912) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291179273090748661770) (lf 1135019268497834038) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 104463537258516) (lf 15906726059) (lf 15906726059)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1116998270368808976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724033677) (lf 927853686309896268) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 1071953479075741744) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11342520453) (lf 1080971123154092056) (lf 11342520453) (lf 11342520453)) (node (lf 130304007577771) (lf 1144019868669952024) (lf 130304007577771) (lf 130304007577771)) (node (lf 134704470204565) (lf 1144052860461236344) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 129753513033766) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 131954483036272) (lf 79724190736521) (lf 79724190736521)) (node (lf 134152566751396) (lf 9371900844932887904296) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510321749) (lf 1062965522482430002) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 130854635290686) (lf 1040507) (lf 1040507))) (node (node (lf 10330573011789929414664) (lf 1080987068958376032) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 55531042086981) (lf 1116992775226589238) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 8560145011103226118156) (lf 15369543845) (lf 15369543845)) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 9150666003643397701648) (lf 1384489) (lf 1384489)) (node (lf 1071971074416656582) (lf 138552693751892) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856897103) (lf 13959954512) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7453250302387237781643) (lf 1080971124227833896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228259879) (lf 8855446045267516456984) (lf 4228259879) (lf 4228259879)) (node (lf 974871) (lf 950367282910494732) (lf 974871) (lf 974871)) (node (lf 139104933028069) (lf 104465013653546) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114910844690577) (lf 1080971125167358006) (lf 114910844690577) (lf 114910844690577)) (node (lf 135802505322675) (lf 131953476337776) (lf 135802505322675) (lf 135802505322675)) (node (lf 1843297) (lf 1071972723750453328) (lf 1843297) (lf 1843297)) (lf 139104597410012)) (node (node (lf 972865490711117960) (lf 6715299469142098378768) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1630343) (lf 1008919578309034062) (lf 1630343) (lf 1630343)) (node (lf 66528037642343) (lf 10738581518) (lf 66528037642343) (lf 66528037642343)) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 136352529055779) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061833) (lf 105564660236312) (lf 31339370061833) (lf 31339370061833)) (node (lf 123709085573325) (lf 9150593979034708475980) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144046262788374734) (lf 855774093315080228) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 918828891648401546) (lf 113261241024547) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7583703081) (lf 1116987276863143976) (lf 7583703081) (lf 7583703081)) (node (lf 5973385241) (lf 1098994317488193556) (lf 5973385241) (lf 5973385241)) (node (lf 8523817079) (lf 11811618864) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704425477) (lf 131954281152579) (lf 5704425477) (lf 5704425477)) (node (lf 516139) (lf 123158188621920) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 8560036922513145774088) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 104464343318670) (lf 9150341744470226436112) (lf 104464343318670) (lf 104464343318670)) (node (lf 1044953874766020804) (lf 139654889635966) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16175145129) (lf 104463134605326) (lf 16175145129) (lf 16175145129)) (lf 3359055))) (node (node (node (lf 22541666230281) (lf 1080971122617221136) (lf 22541666230281) (lf 22541666230281)) (node (lf 792726454291169416) (lf 138550545940504) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101206673) (lf 9371954912317672259668) (lf 15101206673) (lf 15101206673)) (node (lf 13577312604388730732592) (lf 7674638259462424887334) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9346855575561) (lf 139649520787582) (lf 9346855575561) (lf 9346855575561)) (node (lf 8855301943827363070096) (lf 927847087629516840) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 680011) (lf 1044951123167608870) (lf 680011) (lf 680011)) (node (lf 66528440393785) (lf 8707718984583891894322) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691192343) (lf 1144026468625399884) (lf 3691192343) (lf 3691192343)) (node (lf 17114325175) (lf 138552693588052) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 936836692819181580) (lf 7315726437) (lf 7315726437)) (lf 3424531)) (node (node (lf 1351843) (lf 1080962876280012816) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 1135020368009478198) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 747687708834709540) (lf 16846250155) (lf 16846250155)) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 3691323431) (lf 7822338300747308433424) (lf 3691323431) (lf 3691323431)) (node (lf 8707800064226900869260) (lf 1117004870659801164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 1071954578587369522) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11342651529) (lf 138551552573464) (lf 11342651529) (lf 11342651529)) (node (lf 130304007577765) (lf 9150503878454858579992) (lf 130304007577765) (lf 130304007577765)) (node (lf 9002984002601856041108) (lf 950350789967396872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 96768432144426) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316511015049) (lf 16912908451) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 9371954888128416448552) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 129756532932664) (lf 761941) (lf 761941)) (node (lf 16980599027) (lf 129756331606096) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573028832560971784) (lf 138553499082848) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 13758931077) (lf 113262584037454) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 9002947933666353479692) (lf 7047274535) (lf 7047274535)) (lf 3522857))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 9372062961325334003728) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 138553499058272) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 16375873652) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957189) (lf 12081004707) (lf 1140957189) (lf 1140957189)) (node (lf 4228210727) (lf 9150666008041444212760) (lf 4228210727) (lf 4228210727)) (node (lf 2023641) (lf 1071933684510777356) (lf 2023641) (lf 2023641)) (node (lf 136905641074869) (lf 114360618450986) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252833928) (lf 112163273834572) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974220161190) (lf 105565331488822) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348688) (lf 16376291444) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884496544365527102)) (node (node (lf 761869) (lf 8264825971336519286800) (lf 761869) (lf 761869)) (node (lf 15637995717) (lf 1117009267901005908) (lf 15637995717) (lf 15637995717)) (node (lf 13282160193960349040680) (lf 7674611224670521081870) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 94568939913232) (lf 4764803079) (lf 4764803079)) (node (lf 89464347826477860678582308) (lf 1008900884732313624) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16174948559) (lf 9372062994310682837068) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 114360215797796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973579) (lf 123156846370912) (lf 1140973579) (lf 1140973579)) (node (lf 97318390276241) (lf 105565197238312) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272277) (lf 116010423418930) (lf 15101272277) (lf 15101272277)) (node (lf 8523800631) (lf 8707800048277673082928) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190661) (lf 16913006627) (lf 99516071190661) (lf 99516071190661)) (node (lf 1007659) (lf 139650863038590) (lf 1007659) (lf 1007659)) (node (lf 1876131) (lf 936823494652919816) (lf 1876131) (lf 1876131)) (lf 3514795)) (node (node (lf 12953329817) (lf 819749699845537808) (lf 12953329817) (lf 12953329817)) (node (lf 1044953874766020744) (lf 1008911881861857334) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7449976939) (lf 801728704534691860) (lf 7449976939) (lf 7449976939)) (lf 3375445))) (node (node (node (lf 9740061028098951421956) (lf 1144021517400522768) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1044931881915957384) (lf 8264961083723387158552) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 696403) (lf 1135043459767271508) (lf 696403) (lf 696403)) (node (lf 132507192074417) (lf 801731996895559718) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 44531361898505) (lf 107214598996022) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617462112403) (lf 1116998271979421736) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810643) (lf 950357389721616432) (lf 1810643) (lf 1810643)) (node (lf 113643491687329514818043960) (lf 127555295051826) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893319) (lf 1144027568137027662) (lf 10268893319) (lf 10268893319)) (node (lf 12953567408) (lf 138553498894432) (lf 12953567408) (lf 12953567408)) (node (lf 7315693605) (lf 747674507715854348) (lf 7315693605) (lf 7315693605)) (lf 3473689)) (node (node (lf 1351717) (lf 864791193677381648) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1135023666544410678) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662989) (lf 11007164452) (lf 62129722662989) (lf 62129722662989)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 1135007171319611408) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947140) (lf 9371954895824997842998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639371844329701452) (lf 11141382182) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 10268778631) (lf 105563317100568) (lf 10268778631) (lf 10268778631)) (node (lf 129204227498123) (lf 918839887301017624) (lf 129204227498123) (lf 129204227498123)) (node (lf 1728659) (lf 9372026976508780085344) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 97867675353126) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44533509398537) (lf 112162266964044) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089970077883973778) (lf 1135019267558309928) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2056403) (lf 1062965522348212272) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 13959299128) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1499287) (lf 138552693514324) (lf 1499287) (lf 1499287)) (node (lf 1597507) (lf 138555109507192) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 8560081960708442816524) (lf 15638241477) (lf 15638241477)) (lf 3440925))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 9150539902853831098384) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523139599) (lf 1080977173152399438) (lf 44535523139599) (lf 44535523139599)) (node (lf 8855504637150434525356) (lf 130852622024760) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403029131) (lf 107214464679976) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693907596) (lf 1135020365996212248) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 729111) (lf 1098994316682887176) (lf 729111) (lf 729111)) (node (lf 66528306045013) (lf 8707664936990316838954) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88520417976457) (lf 918841538581725238) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855654) (lf 9372062974519473537064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832804045) (lf 950373883335802942) (lf 14832804045) (lf 14832804045)) (node (lf 139105067245805) (lf 130857722298476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119307280490633) (lf 1144046259834699888) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670172895966150788) (lf 16913006772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 130851279847436) (lf 16577847527) (lf 16577847527)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 8264898033328603856920) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 138555109671032) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192058063) (lf 91270471270436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112711552835723) (lf 12886310947) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142112670088564097038) (lf 1144052854018785304) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 2023623) (lf 950357387439915022) (lf 2023623) (lf 2023623)) (node (lf 9298276040563618513108) (lf 7674647272159237783600) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013707411) (lf 116561320345684) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 1080963977670688822) (lf 31339772715033) (lf 31339772715033)) (node (lf 1013430876934635680) (lf 10738532360) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 140204511772910)) (node (node (lf 10805764239) (lf 810740301567426576) (lf 10805764239) (lf 10805764239)) (node (lf 14027366537) (lf 138553498959968) (lf 14027366537) (lf 14027366537)) (node (lf 15638257833) (lf 8781451897892126474254) (lf 15638257833) (lf 15638257833)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 105562780229648) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 819754098428919832) (lf 97318121824393) (lf 97318121824393)) (node (lf 15101206733) (lf 9150666037728258162766) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695729) (lf 6567806593440074252326) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113809185431691) (lf 136350985551907) (lf 113809185431691) (lf 113809185431691)) (node (lf 106114751733905) (lf 138550546071592) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711950553) (lf 134154579869812) (lf 16711950553) (lf 16711950553)) (node (lf 17114783987) (lf 129754184122416) (lf 17114783987) (lf 17114783987))) (node (node (lf 954846693886673028) (lf 139651064529022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516151) (lf 1144026467081896012) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 127552476479496) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 106113677861009) (lf 1116987275252531216) (lf 106113677861009) (lf 106113677861009)) (node (lf 5167996939) (lf 7822338321638029361206) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 96766955749396) (lf 16040960235) (lf 16040960235)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 954868683783176208) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827939109294114897932) (lf 1135043457754005558) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 96767761121328) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731907717) (lf 918841536568459288) (lf 9731907717) (lf 9731907717)) (node (lf 128654337392778) (lf 1080969473886650392) (lf 128654337392778) (lf 128654337392778)) (node (lf 102762974726248130400632900) (lf 1135043461646319728) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367650955440) (lf 11140530214) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10035389090457605750796) (lf 123157383241824) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322573461) (lf 8265096200508301541416) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056347) (lf 950367285460631602) (lf 2056347) (lf 2056347)) (node (lf 136905708339416) (lf 8781695118660283990078) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 31337759301641) (lf 1144030862041055299) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630403) (lf 954863188640956470) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 936825693676175372) (lf 15906676901) (lf 15906676901)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 1035920284480454790) (lf 9150593946049359642640) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929432590) (lf 1008922877649223764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929871) (lf 13154648132) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11476787339) (lf 918841537642201128) (lf 11476787339) (lf 11476787339)) (node (lf 4228259883) (lf 9150539907251877609496) (lf 4228259883) (lf 4228259883)) (node (lf 778263) (lf 950356287794053132) (lf 778263) (lf 778263)) (node (lf 136905641320629) (lf 1044928579018096682) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 97317584773257) (lf 1008906383028650038) (lf 97317584773257) (lf 97317584773257)) (node (lf 93696104730988573316399126) (lf 112162267037772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794719) (lf 1044951125180874820) (lf 794719) (lf 794719)) (lf 139105000128732)) (node (node (lf 972865490711134356) (lf 6198790635077291409424) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12027736546106338197510) (lf 1117004869854494796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 765699907113009166) (lf 15503777959) (lf 15503777959)) (lf 3211577))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 9371702677753190219800) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843418129) (lf 9150539935839179931724) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017742) (lf 8560081973902582349860) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112711552835717) (lf 112161729380387) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328850567259275278) (lf 954857690277511208) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1777753) (lf 116009215361044) (lf 1777753) (lf 1777753)) (node (lf 9298262528114529304756) (lf 1044931877552980016) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704425491) (lf 123158390112352) (lf 5704425491) (lf 5704425491)) (node (lf 1405154423445192728) (lf 112163072344140) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 876645) (lf 90169080578056) (lf 876645) (lf 876645)) (lf 1148555360443678910)) (node (node (lf 12819030159) (lf 7822176171160722800656) (lf 12819030159) (lf 12819030159)) (node (lf 15638143185) (lf 1144046258828066928) (lf 15638143185) (lf 15638143185)) (node (lf 15638241449) (lf 1071934784022183950) (lf 15638241449) (lf 15638241449)) (lf 3375437))) (node (node (node (lf 1122313) (lf 954852740864573456) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 1008905282778824728) (lf 128104984289445) (lf 128104984289445)) (node (lf 123709085556881) (lf 8855446078252865290324) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 6567833615037838524454) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892706439) (lf 16912842819) (lf 13892706439) (lf 13892706439)) (node (lf 864788446778294416) (lf 1135007172930224168) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711884953) (lf 950357389050527782) (lf 16711884953) (lf 16711884953)) (node (lf 16577781943) (lf 11945836594) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1080976073842098252) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 1008922876307046484) (lf 12953575607) (lf 12953575607)) (node (lf 1597603) (lf 81373255860236) (lf 1597603) (lf 1597603)) (lf 3457297)) (node (node (lf 1008911880453030032) (lf 105565197041680) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893214411) (lf 9371864823832450269238) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 107762072190996) (lf 16846282987) (lf 16846282987)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 138551351181328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886822541) (lf 954875284074168396) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 11812470832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 92919001391241) (lf 1116982327987077144) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119232770189) (lf 7822338305145354944536) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 950336496316022792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846332147) (lf 6567833617236861780010) (lf 16846332147) (lf 16846332147))) (node (node (lf 97316511015053) (lf 136351522775160) (lf 97316511015053) (lf 97316511015053)) (node (lf 134152566751380) (lf 8855446054063609479208) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510321741) (lf 1071972721737187378) (lf 6510321741) (lf 6510321741)) (node (lf 1007731) (lf 134153170223166) (lf 1007731) (lf 1007731))) (node (node (lf 10330573028832560988180) (lf 1117015863829921888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11953940561512599404548) (lf 138550680387638) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 104463000387596) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 1135039057157292048) (lf 26940786663461) (lf 26940786663461)) (node (lf 936862535504150670) (lf 1144030866470584404) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211047) (lf 15570567272) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 1116999921246863400) (lf 1155085) (lf 1155085)) (node (lf 3288653839) (lf 9150593950447406153752) (lf 3288653839) (lf 3288653839)) (node (lf 103367511432038938879508502) (lf 950373879980359692) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104933028053) (lf 107763548586026) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674566190327676371080) (lf 1116999922186387510) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135801968418983) (lf 136351522848888) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600517712) (lf 1062977069569114216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089087)) (node (node (lf 1269907) (lf 864774701002719248) (lf 1269907) (lf 1269907)) (node (lf 15503843527) (lf 138552291000398) (lf 15503843527) (lf 15503843527)) (node (lf 66527500754985) (lf 90169483231246) (lf 66527500754985) (lf 66527500754985)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 878285499884830736) (lf 1006706695) (lf 1006706695)) (node (lf 57728186064937) (lf 918828892184739864) (lf 57728186064937) (lf 57728186064937)) (node (lf 132505178595533) (lf 9150666036628746534988) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144046262788341966) (lf 1044925280483213348) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 918828891447050372) (lf 116559776604244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703057) (lf 138550009200680) (lf 7583703057) (lf 7583703057)) (node (lf 8120967257) (lf 14161182740) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 8781505959779352690736) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190675) (lf 131954483134576) (lf 99516071190675) (lf 99516071190675)) (node (lf 1007679) (lf 131954281644144) (lf 1007679) (lf 1007679)) (node (lf 1925349) (lf 792708304966385672) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 104464343285902) (lf 1134999474738102288) (lf 104464343285902) (lf 104464343285902)) (node (lf 972891882010476680) (lf 918839889314283574) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16712016041) (lf 8781587005880947834894) (lf 16712016041) (lf 16712016041)) (lf 3408207))) (node (node (node (lf 9740061023700435124228) (lf 1116999919636250640) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044931881915957412) (lf 1144013271600185368) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16174948497) (lf 9150666041026793046100) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107241) (lf 8560081975002093977638) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175854093) (lf 139649520484419) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 954868685393788968) (lf 1466419) (lf 1466419)) (node (lf 1007699) (lf 1062965521677123622) (lf 1007699) (lf 1007699)) (node (lf 66528306077753) (lf 104465550524466) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175943) (lf 1008919579315667022) (lf 3691175943) (lf 3691175943)) (node (lf 139650863194294) (lf 1144030865128407124) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852597349) (lf 1071944681640542220) (lf 7852597349) (lf 7852597349)) (lf 3375385)) (node (node (lf 1368227) (lf 1116991673299042320) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 8265096208204882935862) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 792723705108496420) (lf 15772246187) (lf 15772246187)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 3691307015) (lf 7822347307946563190800) (lf 3691307015) (lf 3691307015)) (node (lf 8707854109071898132620) (lf 138552156880972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 11946688562) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6198790635083801870468) (lf 1144021517937393688) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 1135019266484568088) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 950356287525617672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 801734195918815274) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059465) (lf 16913031348) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638441930803) (lf 9150666016837537234984) (lf 34638441930803) (lf 34638441930803)) (node (lf 761933) (lf 130856044576824) (lf 761933) (lf 761933)) (node (lf 16980599019) (lf 130855843250256) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954929301) (lf 1144037463741677664) (lf 88520954929301) (lf 88520954929301)) (node (lf 15369674949) (lf 116561118920788) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 114358605185036) (lf 16040927463) (lf 16040927463)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 1144052853481914384) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412365) (lf 1144037463540351072) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 6494001601647080685604) (lf 8523735119) (lf 8523735119))) (node (node (lf 5167521805) (lf 13087703212) (lf 5167521805) (lf 5167521805)) (node (lf 2886000655) (lf 1135039057694162968) (lf 2886000655) (lf 2886000655)) (node (lf 1777815) (lf 1071972719187050508) (lf 1777815) (lf 1777815)) (node (lf 139104664461525) (lf 127554758180906) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1204243) (lf 113262785462350) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 918834391085056054) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457315920) (lf 720654014831771656) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884494345342271550)) (node (node (lf 156136825323532) (lf 8855121781696298680336) (lf 156136825323532) (lf 156136825323532)) (node (lf 13356277897) (lf 138552693653588) (lf 13356277897) (lf 13356277897)) (node (lf 136905372803303) (lf 792711603501269006) (lf 136905372803303) (lf 136905372803303)) (lf 3260741))) (node (node (node (lf 9597689991) (lf 107213927612432) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678582280) (lf 1080958478770372632) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448465) (lf 1144052857508446284) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946225) (lf 127554355527716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1140973575) (lf 123156845822019) (lf 1140973575) (lf 1140973575)) (node (lf 132503030833321) (lf 918833291304992808) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777877) (lf 10738098232) (lf 1777877) (lf 1777877)) (node (lf 16712130803) (lf 8781587024572645507120) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108257235077) (lf 16913006755) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228276267) (lf 1008918478260535372) (lf 4228276267) (lf 4228276267)) (node (lf 1925351) (lf 1044909887320424456) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 15100813465) (lf 105564660170768) (lf 15100813465) (lf 15100813465)) (node (lf 1044953874766004360) (lf 1080969475899916342) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7315742795) (lf 10738630676) (lf 7315742795) (lf 7315742795)) (lf 3391829))) (node (node (node (lf 84122371432583) (lf 94568939978776) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044931881915941000) (lf 8855256894083166552088) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 679955) (lf 9372062998708729348180) (lf 679955) (lf 679955)) (node (lf 132507191877809) (lf 7010564480006927826982) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44533509398543) (lf 12886376483) (lf 44533509398543) (lf 44533509398543)) (node (lf 133602945179827) (lf 138551351377960) (lf 133602945179827) (lf 133602945179827)) (node (lf 1810635) (lf 116010288349232) (lf 1810635) (lf 1810635)) (node (lf 13872496543862660726840) (lf 134152364916786) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282175639) (lf 1008922875703066708) (lf 12282175639) (lf 12282175639)) (node (lf 12953567392) (lf 1144037462198173792) (lf 12953567392) (lf 12953567392)) (node (lf 7852564549) (lf 7674593209172499939340) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 1315073083908046852) (lf 7822239221555506102288) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 59928820162629) (lf 9371900852629469298742) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639371844329750628) (lf 792724804620124198) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3473761))))) (node (node (node (node (node (lf 155659) (lf 3228003) (lf 155659) (lf 155659)) (node (lf 95119098552453) (lf 9371765723749927010320) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344237589254090412032012) (lf 9150666024534118629430) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091627) (lf 792727003643379754) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11342520455) (lf 105564056256536) (lf 11342520455) (lf 11342520455)) (node (lf 94569476931722) (lf 927847086555775000) (lf 94569476931722) (lf 94569476931722)) (node (lf 1744981) (lf 1135043460572577888) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 855775192826708006) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10035244958226898321416) (lf 112163273736268) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1089971177395601554) (lf 9371864816135868874792) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728667) (lf 1098994319367241776) (lf 1728667) (lf 1728667)) (node (lf 136905708437736) (lf 1062977062656868408) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282159239) (lf 138552693776468) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 1144050656337707128) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 8781442889593360089100) (lf 15638241445) (lf 15638241445)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 1135023663994273808) (lf 127004935774343) (lf 127004935774343)) (node (lf 100949364644900102929465414) (lf 1117005970171428942) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298226494919463764140) (lf 1310776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476770955) (lf 819747502097350696) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 9371873814539030609944) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 680007) (lf 14161084424) (lf 680007) (lf 680007)) (node (lf 1675405039932162148) (lf 8781451913285289263146) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 97316510998665) (lf 927848737836482614) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407855638) (lf 1144052855092527144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353237) (lf 1062965523287736382) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527069) (lf 134156391448686) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 119307817394313) (lf 138555109695608) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630279) (lf 139650863104126) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 134149814779916) (lf 16040911047) (lf 16040911047)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 8855193843688383250456) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 1144050657679884408) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735759) (lf 6567806592340562624548) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 95117487743109) (lf 12886311075) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567661961254) (lf 98967590600744) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1630359) (lf 116008006647822) (lf 1630359) (lf 1630359)) (node (lf 9298276040563618513076) (lf 8781451916583824146480) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 123158187999267) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 1116992774689718326) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709823844512) (lf 6125057697579801018376) (lf 123709823844512) (lf 123709823844512)) (lf 140204511772862)) (node (node (lf 12819112087) (lf 6715371526736136437776) (lf 12819112087) (lf 12819112087)) (node (lf 15638143173) (lf 1144037462735044704) (lf 15638143173) (lf 15638143173)) (node (lf 136905372803301) (lf 97866064740366) (lf 136905372803301) (lf 136905372803301)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 105564056190992) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289447) (lf 105565197107224) (lf 128104984289447) (lf 128104984289447)) (node (lf 16174948557) (lf 1135039061318041678) (lf 16174948557) (lf 16174948557)) (node (lf 62129722499121) (lf 7010528451209908797478) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956871) (lf 136352529481848) (lf 9731956871) (lf 9731956871)) (node (lf 132504104607913) (lf 1144013272673927208) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101272217) (lf 1310803) (lf 15101272217) (lf 15101272217)) (node (lf 16577880247) (lf 130853695766576) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087250813074) (lf 954875282128011340) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341879) (lf 1117005968829251662) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 639588116658765836) (lf 1925315) (lf 1925315)) (lf 3195149)) (node (node (lf 123705863905425) (lf 138550009004048) (lf 123705863905425) (lf 123705863905425)) (node (lf 7181295691) (lf 8265060179407863906358) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 9932570644) (lf 16846266603) (lf 16846266603)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 1008911879311720464) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323595) (lf 9372062982216054931510) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091621) (lf 1044931881311469616) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 92919001325701) (lf 954870333587488792) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390292645) (lf 1116998270905679896) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762089264516544363790356) (lf 9372063014101892137072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085497268139327664) (lf 104464745218086) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10035389090457605750792) (lf 123158390014048) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322458773) (lf 8855392010868080934952) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126020867216195738) (lf 950373882530496562) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 136905574121688) (lf 127556100358206) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 31337759285257) (lf 1144030866671910996) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 1008906384169500726) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1062926485121597452) (lf 16443547845) (lf 16443547845)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1135030261064138768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967695) (lf 1080980471687282772) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211051) (lf 1044949473497514064) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476885643) (lf 1008898681950724136) (lf 11476885643) (lf 11476885643)) (node (lf 3288686607) (lf 1135023664531144728) (lf 3288686607) (lf 3288686607)) (node (lf 974919) (lf 950357387305697292) (lf 974919) (lf 974919)) (node (lf 139104664576213) (lf 1071950177184972842) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114909770817673) (lf 1008913531129298998) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015642841255) (lf 116560313548884) (lf 105015642841255) (lf 105015642841255)) (node (lf 778319) (lf 1062965523690389572) (lf 778319) (lf 778319)) (lf 139105000063196)) (node (node (lf 972861642219094152) (lf 774702708455309328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1695943) (lf 138552156782668) (lf 1695943) (lf 1695943)) (node (lf 9076870068535266164902) (lf 792721504877281294) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277113))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 98967590469656) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192721) (lf 1135023668020805708) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374758) (lf 7010564478907416199204) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 774698310208405636) (lf 112161730093132) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 1008900885806055464) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 950350790772703252) (lf 6510288981) (lf 6510288981)) (node (lf 9298276040562678857908) (lf 1062946276330897456) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1677893637) (lf 131954281152547) (lf 1677893637) (lf 1677893637)) (node (lf 1405189058262908968) (lf 113262583971918) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 876579) (lf 6494001586253917896712) (lf 876579) (lf 876579)) (lf 3162371)) (node (node (lf 87971266216078) (lf 8264898028930557345808) (lf 87971266216078) (lf 87971266216078)) (node (lf 15638077577) (lf 138555109572728) (lf 15638077577) (lf 15638077577)) (node (lf 16712081641) (lf 9529917454) (lf 16712081641) (lf 16712081641)) (lf 3391821))) (node (node (node (lf 13745036271623) (lf 954870333050617872) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447385737) (lf 1080962876816883736) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178579089) (lf 9150593983432754987092) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 792724797640802342) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927820697673220230) (lf 16913031340) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080961228892078224) (lf 9371765736944066543656) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 761931) (lf 116009617260582) (lf 761931) (lf 761931)) (node (lf 9372063017957968363702) (lf 7674701316454277955634) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1677910035) (lf 1117004870861127756) (lf 1677910035) (lf 1677910035)) (node (lf 140200686117047) (lf 1080980470345105492) (lf 140200686117047) (lf 140200686117047)) (node (lf 8929278100447367282850) (lf 747685508469276684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522833)) (node (node (lf 303139) (lf 954862086713409552) (lf 303139) (lf 303139)) (node (lf 15772262603) (lf 8265069186607118663734) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 114359142055956) (lf 16040943819) (lf 16040943819)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1144019868133081104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132676) (lf 1008918479602712652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 97867272749106) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268844169) (lf 1116999920173121560) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125925) (lf 8265060162915189489688) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117540287063797563540) (lf 950340894362599432) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 7010555475006696325162) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059469) (lf 136352529547384) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098977826827436180) (lf 9150593959243499175976) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794717) (lf 14161428530) (lf 794717) (lf 794717)) (node (lf 1007723) (lf 130855037943876) (lf 1007723) (lf 1007723))) (node (node (lf 84628054252196339615170568) (lf 1117015865977405536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 14295867589) (lf 1144014372990861366) (lf 14295867589) (lf 14295867589)) (node (lf 7449944167) (lf 107761535320076) (lf 7449944167) (lf 7449944167)) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 9372026932528314974224) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071971074416623758) (lf 1080987068757049440) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826572574799) (lf 15839002732) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1140957195) (lf 138551552704552) (lf 1140957195) (lf 1140957195)) (node (lf 7449485351) (lf 1135030261601009688) (lf 7449485351) (lf 7449485351)) (node (lf 1777875) (lf 1044951121422778380) (lf 1777875) (lf 1777875)) (node (lf 139104933028021) (lf 8560226092389193351210) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638247921714299016) (lf 138551552819254) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 135802505322663) (lf 16912908460) (lf 135802505322663) (lf 135802505322663)) (node (lf 12986944728738600517712) (lf 15570985064) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902529118)) (node (node (lf 1269899) (lf 7526956208386795044880) (lf 1269899) (lf 1269899)) (node (lf 13893165191) (lf 1008922876843917396) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642341) (lf 8781397854696597929998) (lf 66528037642341) (lf 66528037642341)) (lf 3178821))) (node (node (node (lf 1543577607) (lf 878294295977984016) (lf 1543577607) (lf 1543577607)) (node (lf 57727649128457) (lf 927836091439497240) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858316945) (lf 1135039061183823948) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144045712696983758) (lf 11006312484) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 918828891648401540) (lf 116561320181844) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695639569) (lf 1144008874627416104) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510288921) (lf 93469226459178) (lf 6510288921) (lf 6510288921)) (node (lf 8523800691) (lf 104465416306736) (lf 8523800691) (lf 8523800691))) (node (node (lf 117108257235091) (lf 136352328081528) (lf 117108257235091) (lf 117108257235091)) (node (lf 417835) (lf 136352328155256) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 8560081958509419560968) (lf 1990885) (lf 1990885)) (lf 3326211)) (node (node (lf 104463940632718) (lf 9371702673355143708688) (lf 104463940632718) (lf 104463940632718)) (node (lf 1044949476048404616) (lf 927847088569040950) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9150666052579048063144) (lf 129751902421006) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457359))) (node (node (node (lf 9740061028098481635332) (lf 138551552507920) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560081976655523119240) (lf 864791194214252568) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132506252353681) (lf 1135039061720694868) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107185) (lf 8781442903887011250214) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44531361898509) (lf 139651064365182) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691405331) (lf 1008911880922333224) (lf 3691405331) (lf 3691405331)) (node (lf 1007691) (lf 14161330214) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 8560226096787239862322) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893331) (lf 1117005970372755534) (lf 10268893331) (lf 10268893331)) (node (lf 106115691323553) (lf 1080987067414872160) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258149) (lf 10738565132) (lf 7047258149) (lf 7047258149)) (lf 3408153)) (node (node (lf 1400995) (lf 138550545874960) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 8855392018564662329398) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 90170691354660) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 6912663591) (lf 1135020365459341328) (lf 6912663591) (lf 6912663591)) (node (lf 8707854107422429315212) (lf 1144026468424073292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 104464342564920) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1138699) (lf 94569275613224) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 9371864807339775852568) (lf 130303739076749) (lf 130303739076749)) (node (lf 729171) (lf 950357387037261832) (lf 729171) (lf 729171)) (node (lf 9224480056519836713138) (lf 7010564482205951082538) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97317584773263) (lf 139651064430718) (lf 97317584773263) (lf 97317584773263)) (node (lf 31339772796967) (lf 1135039058767904808) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305045) (lf 134154579509304) (lf 15101305045) (lf 15101305045)) (node (lf 17114816755) (lf 134154378182736) (lf 17114816755) (lf 17114816755))) (node (node (lf 88520954929289) (lf 1117024662070427760) (lf 88520954929289) (lf 88520954929289)) (node (lf 14295801989) (lf 123158188687456) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 8707908114877520871436) (lf 16577798375) (lf 16577798375)) (lf 3408175))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 774711505085333528) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434573) (lf 1117024661869101168) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 6567788577942053109796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5167489029) (lf 100067101294627) (lf 5167489029) (lf 5167489029)) (node (lf 7449436199) (lf 9372026936926361485336) (lf 7449436199) (lf 7449436199)) (node (lf 1728711) (lf 1098994316951322636) (lf 1728711) (lf 1728711)) (node (lf 139104664461493) (lf 129753781469226) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10109185075051545919507) (lf 116561118134307) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1107986125593821334) (lf 927841590339813430) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890896033) (lf 81372987424776) (lf 123709890896033) (lf 123709890896033)) (lf 115457101795695841518534718)) (node (node (lf 10805797015) (lf 9150269686876188377104) (lf 10805797015) (lf 10805797015)) (node (lf 15638077639) (lf 1144030865665278036) (lf 15638077639) (lf 15638077639)) (node (lf 16175145191) (lf 7010555459613533536270) (lf 16175145191) (lf 16175145191)) (lf 3293509))) (node (node (node (lf 10134560903) (lf 98966986424336) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 1116987275789402136) (lf 97318121824421) (lf 97318121824421)) (node (lf 132506252353743) (lf 1135023668155023438) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 130852890460196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301739535) (lf 123158389948512) (lf 5301739535) (lf 5301739535)) (node (lf 106114751766673) (lf 954862088324022312) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885013) (lf 14161281080) (lf 16711885013) (lf 16711885013)) (node (lf 17114800375) (lf 114361021104176) (lf 17114800375) (lf 17114800375))) (node (node (lf 117110136316053) (lf 16913006659) (lf 117110136316053) (lf 117110136316053)) (node (lf 8254906419) (lf 1080976072298594380) (lf 8254906419) (lf 8254906419)) (node (lf 1990887) (lf 9127264264) (lf 1990887) (lf 1990887)) (lf 3178761)) (node (node (lf 12953329809) (lf 954857688666898448) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 1116998272918945846) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 91269397528596) (lf 7315742763) (lf 7315742763)) (lf 3424597))) (node (node (node (lf 92918464454791) (lf 107213927677976) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 9150404799263056248856) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 1144052858045317204) (lf 1745107) (lf 1745107)) (node (lf 132507057856721) (lf 7674647266661679644710) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26939175837705) (lf 12886376611) (lf 26939175837705) (lf 26939175837705)) (node (lf 819754100241744018) (lf 1144019869743693864) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2056413) (lf 950367285326413872) (lf 2056413) (lf 2056413)) (node (lf 13872496542763149099064) (lf 12751192120) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1237139) (lf 1008922877850550356) (lf 1237139) (lf 1237139)) (node (lf 106115624206496) (lf 1117024660526923888) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778560549) (lf 91268860657676) (lf 6778560549) (lf 6778560549)) (lf 3522841)) (node (node (lf 1315106069458231330) (lf 8264961079325340647440) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 44535388872717) (lf 8855446061760190873654) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148749317144652) (lf 91270202982438) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3490145))))) (node (node (node (node (node (lf 286731) (lf 3309923) (lf 286731) (lf 286731)) (node (lf 125905692598437) (lf 918839886764146704) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344827885064449117683724) (lf 1135039059707428918) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 855777398426681386) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84122371432581) (lf 105563317362712) (lf 84122371432581) (lf 84122371432581)) (node (lf 128654404575394) (lf 954868684320047128) (lf 128654404575394) (lf 128654404575394)) (node (lf 64327403610181) (lf 9372063005305799114848) (lf 64327403610181) (lf 64327403610181)) (node (lf 8892402629997261095088) (lf 936839987327336486) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10035389073414974177288) (lf 113262785364046) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99517816152213) (lf 8855364989270316662824) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056395) (lf 14161412144) (lf 2056395) (lf 2056395)) (node (lf 136905708437720) (lf 15570108472) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1253401) (lf 1144030862041055267) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 139654889570430) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 96766418878476) (lf 16443613413) (lf 16443613413)) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 9371900831738748370960) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100948774286038799349235726) (lf 138552291098702) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1071961175657136190) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 878301994170105896) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693858444) (lf 8265096191712208519192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 974931) (lf 950340894631034892) (lf 974931) (lf 974931)) (node (lf 1675403390463279188) (lf 97867943788586) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 114909770817677) (lf 954863187500105782) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104703966975552176150) (lf 100067639132214) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980353229) (lf 1071972722542493758) (lf 16980353229) (lf 16980353229)) (lf 1139548161054703836)) (node (node (lf 720660063086346376) (lf 1144050657881211000) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 6912860231) (lf 954875283268862028) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 81373390077966) (lf 16040911015) (lf 16040911015)) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 9150341748868272947224) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192781) (lf 139654889734270) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485263) (lf 93469494558756) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112709673787525) (lf 12886310979) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328850567661961230) (lf 819749701456150568) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 2023575) (lf 950367283044712462) (lf 2023575) (lf 2023575)) (node (lf 9298276040563618382004) (lf 855780690384846896) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1220629) (lf 123158188548192) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 138550680322102) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709823778976) (lf 738665109437841416) (lf 123709823778976) (lf 123709823778976)) (lf 140204511707326)) (node (node (lf 12819112079) (lf 864783497095872528) (lf 12819112079) (lf 12819112079)) (node (lf 14564237449) (lf 1117024661063794800) (lf 14564237449) (lf 14564237449)) (node (lf 16175145189) (lf 936826793187803150) (lf 16175145189) (lf 16175145189)) (lf 3293515))) (node (node (node (lf 13356032135) (lf 107215269789712) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 918833290231250968) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432081) (lf 9372062995410194464846) (lf 14027432081) (lf 14027432081)) (node (lf 62129454063665) (lf 8781415882289246978086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892722831) (lf 16912842787) (lf 13892722831) (lf 13892722831)) (node (lf 132503030800529) (lf 864791195287994408) (lf 132503030800529) (lf 132503030800529)) (node (lf 2040025) (lf 1728672) (lf 2040025) (lf 2040025)) (node (lf 17114783975) (lf 134152230699056) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087049461892) (lf 954875284275494988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1040447) (lf 138552290934862) (lf 1040447) (lf 1040447)) (node (lf 1990851) (lf 6567707499954620760076) (lf 1990851) (lf 1990851)) (lf 3375377)) (node (node (lf 123708011454617) (lf 1144008873016803344) (lf 123708011454617) (lf 123708011454617)) (node (lf 7181262859) (lf 8855355989767643299894) (lf 7181262859) (lf 7181262859)) (node (lf 15906726091) (lf 8781505944386189901844) (lf 15906726091) (lf 15906726091)) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 1080969473349779472) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323589) (lf 1144052856032051254) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 1062946279820984368) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268778629) (lf 1008913529116033048) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292621) (lf 138551351246872) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632852) (lf 1144052859924365424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 114360350015526) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389090457605734408) (lf 131953476264048) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 99517749035156) (lf 1135023665604886568) (lf 99517749035156) (lf 99517749035156)) (node (lf 1810525) (lf 1044951123972915250) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 129755123646526) (lf 2056315) (lf 2056315))) (node (node (lf 10330428896601853558792) (lf 1080987066810892384) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1613893) (lf 1080963978207559734) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 9395699724) (lf 16443547813) (lf 16443547813)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 9371954874934276915216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 1117009268706312276) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574823) (lf 1071971071261786192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13624500363) (lf 1008913530189774888) (lf 13624500363) (lf 13624500363)) (node (lf 7449485355) (lf 9371900836136794882072) (lf 7449485355) (lf 7449485355)) (node (lf 581655) (lf 116007872430092) (lf 581655) (lf 581655)) (node (lf 139104664576181) (lf 8560145027595900534826) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114910844559497) (lf 1080963977066709046) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015642841239) (lf 123157383315552) (lf 105015642841239) (lf 105015642841239)) (node (lf 1040479) (lf 1062965524495695952) (lf 1040479) (lf 1040479)) (lf 1139548161054703836)) (node (node (lf 972865490711134344) (lf 810731505474273296) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1892551) (lf 1144026467618766924) (lf 1892551) (lf 1892551)) (node (lf 1908841) (lf 1071944681774759950) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 819749700382408728) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448525) (lf 9371900864724097204300) (lf 14027448525) (lf 14027448525)) (node (lf 1080995317913796814) (lf 97867541135396) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 918813498284261508) (lf 112163273670732) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288670225) (lf 1080958479844114472) (lf 3288670225) (lf 3288670225)) (node (lf 8120901717) (lf 950356288330924052) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 1071953475719856176) (lf 2023543) (lf 2023543))) (node (node (lf 5704458261) (lf 131954281570416) (lf 5704458261) (lf 5704458261)) (node (lf 516147) (lf 116561118855252) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 747672308692598792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195139)) (node (node (lf 104464343318678) (lf 8855193839290336739344) (lf 104464343318678) (lf 104464343318678)) (node (lf 15638143113) (lf 1144050656874578040) (lf 15638143113) (lf 15638143113)) (node (lf 136905372803241) (lf 7674701296663068655630) (lf 136905372803241) (lf 136905372803241)) (lf 3457357))) (node (node (node (lf 13745036271621) (lf 1008913528579162128) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104984289417) (lf 1116991673835913240) (lf 128104984289417) (lf 128104984289417)) (node (lf 16175079633) (lf 1135030265627541588) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488242360368) (lf 7010555472807673069606) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1187857) (lf 139649520484387) (lf 1187857) (lf 1187857)) (node (lf 1080969475564830864) (lf 918839888374759464) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1007709) (lf 950367284655325222) (lf 1007709) (lf 1007709)) (node (lf 2039929) (lf 8560145031993947045938) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 138552156905548) (lf 1677910023) (lf 1677910023)) (node (lf 17114341567) (lf 1117009267364134996) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 87970325921804) (lf 1876069) (lf 1876069)) (lf 3358995)) (node (node (lf 319523) (lf 1008905282241953808) (lf 319523) (lf 319523)) (node (lf 13758980235) (lf 8855364996966898057270) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 130851816718356) (lf 16040943787) (lf 16040943787)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 7600977371862391160848) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 1080976073640771660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 855781796473192498) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11342585993) (lf 138549405089816) (lf 11342585993) (lf 11342585993)) (node (lf 97318390243469) (lf 8855355973274968883224) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 116009215262728) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846348531) (lf 7674638261661448142890) (lf 16846348531) (lf 16846348531))) (node (node (lf 88520417992841) (lf 16912908323) (lf 88520417992841) (lf 88520417992841)) (node (lf 134152566636692) (lf 1135030262674751528) (lf 134152566636692) (lf 134152566636692)) (node (lf 6241820749) (lf 116011630624824) (lf 6241820749) (lf 6241820749)) (node (lf 17114833147) (lf 127557308317776) (lf 17114833147) (lf 17114833147))) (node (node (lf 10330573028832560988168) (lf 138553498820704) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15369609413) (lf 112163072409676) (lf 15369609413) (lf 15369609413)) (node (lf 7047274567) (lf 8560226075896518934540) (lf 7047274567) (lf 7047274567)) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 1135043455203868688) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071970524325265550) (lf 1117015865776078944) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523751535) (lf 15973220462) (lf 8523751535) (lf 8523751535))) (node (node (lf 5167489035) (lf 1144021519011135528) (lf 5167489035) (lf 5167489035)) (node (lf 7449485327) (lf 9371954879332323426328) (lf 7449485327) (lf 7449485327)) (node (lf 1777863) (lf 1062965519932293132) (lf 1777863) (lf 1777863)) (node (lf 136905641205941) (lf 8781587021274110623786) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7674638256168252850312) (lf 112163072270412) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 855784546461073558) (lf 139650057732222) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457348696) (lf 1071986467847127148) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902398014)) (node (node (lf 172045) (lf 7822104113566684741648) (lf 172045) (lf 172045)) (node (lf 15503777927) (lf 1080980470881976404) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 91268994875406) (lf 66528037642281) (lf 66528037642281)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 94567663951888) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 954857689203769368) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206735) (lf 9372026965513663807564) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 104464611000356) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 123156845821987) (lf 1171471) (lf 1171471)) (node (lf 106114751766697) (lf 819754099502661672) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120901657) (lf 116010289201200) (lf 8120901657) (lf 8120901657)) (node (lf 8523800679) (lf 8560172052492199690288) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283283) (lf 136352529645688) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007667) (lf 16913006764) (lf 1007667) (lf 1007667)) (node (lf 1876163) (lf 855758700152291336) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 10805780625) (lf 98967590404112) (lf 10805780625) (lf 10805780625)) (node (lf 1044953874094915720) (lf 954868686333313078) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1925227) (lf 130851414065166) (lf 1925227) (lf 1925227)) (lf 3490127))) (node (node (node (lf 9740061028098951421958) (lf 1144003925214478352) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1044928033423917192) (lf 7822239225953552613400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8855446076609906966672) (lf 9372026969911710318676) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074449) (lf 96768163708966) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 26939175854089) (lf 100067639058486) (lf 26939175854089) (lf 26939175854089)) (node (lf 7717969971) (lf 1080969474960392232) (lf 7717969971) (lf 7717969971)) (node (lf 12765696389844770111562) (lf 14161362986) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 13872496543863466033208) (lf 114361155321906) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253527) (lf 138552291123278) (lf 1253527) (lf 1253527)) (node (lf 106115624206496) (lf 1117015864433901664) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315693637) (lf 90169349013516) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 1466531) (lf 1144013271063314448) (lf 1466531) (lf 1466531)) (node (lf 44535388921869) (lf 9150539923744552026166) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1044925284241702948) (lf 1941613) (lf 1941613)) (lf 3408225)))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 8265096187314162008080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898083468) (lf 954876383585796174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 114359947362360) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5033271307) (lf 107213927809064) (lf 5033271307) (lf 5033271307)) (node (lf 792728653582860428) (lf 8265069170114444247064) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 729159) (lf 950367282642059272) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 7674647268860702900266) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817679) (lf 105565331415094) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638441930791) (lf 9372026945722454507560) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305037) (lf 1728568) (lf 15101305037) (lf 15101305037)) (node (lf 17114816747) (lf 129757942218856) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520954912905) (lf 138554572824688) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377247941) (lf 131954281709680) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 127552744914956) (lf 15638257863) (lf 15638257863)) (lf 3440943))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 810740302104297496) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523155985) (lf 138554572800112) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192090831) (lf 747687701855387684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887797105876965343236) (lf 100067102187574) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449436175) (lf 1135043455740739608) (lf 7449436175) (lf 7449436175)) (node (lf 2023635) (lf 14161117196) (lf 2023635) (lf 2023635)) (node (lf 139104664330421) (lf 130853293113386) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10134659219) (lf 116561118781524) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 954863188104085558) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622460577) (lf 87970057486344) (lf 123709622460577) (lf 123709622460577)) (lf 140204578889967)) (node (node (lf 10805797007) (lf 1134990678644949008) (lf 10805797007) (lf 10805797007)) (node (lf 15637995657) (lf 1080987067951743072) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 8781442890692871716878) (lf 16712016103) (lf 16712016103)) (lf 3342661))) (node (node (node (lf 11208302727) (lf 107214464483344) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 138550009069592) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085573265) (lf 9371900865823608832078) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856716849) (lf 134151425392676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5301723147) (lf 131952939393136) (lf 5301723147) (lf 5301723147)) (node (lf 132504104607917) (lf 1008905283852566568) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368537) (lf 116011631378500) (lf 14564368537) (lf 14564368537)) (node (lf 16712130791) (lf 8707908134668730171440) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283269) (lf 16913031360) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414197357364789290) (lf 1117004869317623884) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1892547) (lf 104462731952136) (lf 1892547) (lf 1892547)) (lf 3211529)) (node (node (lf 15100813457) (lf 1008900884195442704) (lf 15100813457) (lf 15100813457)) (node (lf 5302231115) (lf 138551351492662) (lf 5302231115) (lf 5302231115)) (node (lf 7449960523) (lf 93468420816916) (lf 7449960523) (lf 7449960523)) (lf 3473749))) (node (node (node (lf 9731907719) (lf 107214464548888) (lf 9731907719) (lf 9731907719)) (node (lf 352267) (lf 1135007171856482328) (lf 352267) (lf 352267)) (node (lf 1728707) (lf 9150666047623862812768) (lf 1728707) (lf 1728707)) (node (lf 132507057856689) (lf 8560090982201348735014) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 44531361882121) (lf 12886376515) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177462849698) (lf 8265060171711282511912) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1810587) (lf 950373882396278832) (lf 1810587) (lf 1810587)) (node (lf 136905775554793) (lf 1044949469739221048) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 1080980471888609364) (lf 12282159251) (lf 12282159251)) (node (lf 106115624206496) (lf 138554572636272) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906709733) (lf 6567806579146423091212) (lf 15906709733) (lf 15906709733)) (lf 3375389)) (node (node (lf 10773348921001831055364) (lf 8855256889685120040976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162573) (lf 9150593966940080570422) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639371844329750604) (lf 1044926383753330726) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p32997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2547b640879ed220c203dc08700f6009a840c2e9070141fe42287a2a0fb405441747e3908a1f8c259507b8dc61b9c2b6449789be125a565c835159541e6237906589c21502565c7f90a6d2b1e42587d590461f5251ecac720ca2b2444e8ad10da607840ec8acd147a14ac26985150a6e05c41a387fd20aa1ffc0a3814f10722b2c37b847d0d3e136c24b852515a541de38b8744a0eb1afc839c5250e5541c60a78192a0df0344836c0bb1ae941ae26985150a6d4196832906b09c22b32835cac7099612ec25c889d15a21454564906920922b52834c52b0da61c441b28737202e14da833c4750a8d4196564906515aa0dbc56383631c514196563906720ca2b32833c52f113a2b4426985150a6e1fd4422884306d214bc44e8ad10da61c4439b50659fea2b4a831c15d092d41860738f4ea0b3029c01350418e321caa21ac461086911a628f84690a8122768208ac9113a078456650438b8a2b3c2b65041913a2b348018ad2a01f14bc36c9058913b227451e851520862b54297900f0fea2114421904120862b5429786cf0dc22b1c3889058959f181438d8726958b0dac562805b03a52b161b590211fc2227e0d98026913b2b1427587070db61c142ce8ac920862b540ec8ad3113a2b3c31b8e370c9a178c394489d958a1c1444e889f0b8a15b430287289fd311f47f4505f8a4a125a82ec515201d416e31b866e9f8b11f47e2505986d21cda82bc50b0e551e9641a87a4a0ab145426a900f20a7064c828c7f9209f20d43bb504d8dbe1b6c2b6504b8c8a10c2824c36f039e142c3a250478e3e1c742b6504589021c7434e50438dba4106562902ca07f039c219503d88fa125a81dc395092540e623e8492a06f1ffc3fe503582860bf2819c7170e5540c60c083b1099140be290872a9ffb17147fe502d89ce1c1a815c6270cdd40a635586b70ad9409e36e86a90d621c5c3a190258c7a19042b6502389d606aa810c36b203f060c0e7501b89d63fea562d01b158940760da80e10399406e35a8ad2a00b134423c90048f531ecc3d4501989ce173438550178fea40564228842a00f11e434f9006a027173434650118a4e184c396500f89aa14da806c6370e71402e1d683d8a00313ac80047dd906a1f72804c479099a401e2478f6b1e61401624781930fb71f6c4208774a007138c7fa500183b205dc0d54fff8b361d0a7fec6dd0b7615b438f863d0e853fee0bd81aa9ff31aa4358856c9fef1b84383478190821e027fac5210a893fce26387069fe301ac0864fef8ffa1ffc41c4fed82f61ba419d4feb8dba1d127f4c52509ba125a7f3c6dd1fcb1ae47f1c4dd0e0d3f860da81ce83ff00ec0ff4fdf8a460e5424a4fdd87e63d222d5c5ab0b5213227edc5ef0c993f6637487449ee307cc2d58f709faf20e43bdc7ff0ef53f562bf85d49fa716042ea4fab8b423eaa7e8c5a70c993f3e056850c81ab0ba4068c0d1001a03527d9c4e709910cce0fb869906663ecc1164fc783ee3f1a7e6c58d0d893f2e2d082651f3d3f262cd864c9f8f050c18588049f8b147424b4fc38dc23f0627385d30e111ef62ec86008f271fcc3de47898f261e227dfc3af07b13ef602281609f7717743004faf8cb23eba7dcc659101d3ede1d880269f6b07dc2ad8563045e3ece00b83049f6307dc00a801d045e15741824faf8bb217ea7d6c4db09913dc6033822c8e1b01347b847058e0a12e43864fab80c608ba3b2c83f0ec93ea6293872a9f4f158c326474d8e9a00223a7c74f001120b62f8850c882720b440943a38712104c1d1477d89b6125a3adc75b0ef93e96283841a901f17642ca87318bf6153c407883d10051ca639484fd0e613e8e1c483a29f43166c2ea4f9f80c608aa40bc227045200542ad828a8eaf1d5c40b4793907a1e4a7cec1f1009e16441094f9b8c42179e2f285e70a19107e0c2833e8833107c27d84189f330fbc20d4f9789d20f627cac82d0f713e4e0f8804f0b2208427c8c8130f1b20b43c64f8f8af200dc10048058d2a0c0a3a8c751100a153a7c6c51d09b2150a7c5c5890e4d3e261a2834914e93e1e057850c9f0b1a542c086c29f0702ac2f4828a9f03169c2f186549eff138423885429efb11f426c84c89ef7138c2a243c587d610ca1dcc3c5077213227bcc5ef0c9d3c1667e84c89d9b3b3433386651e093b3676586611d993dde2f6864a9eeb3cfc0ea8f73836a009a1edc3af076208ba1eac3db096e0f527b8c389092216341d145ed8bda17ac2864f6f89d206b27b6c4e9035d12ae25584a90946144429a848d1ed71fdc7b4c8410fb53d9e0da80b09ecb14642468f6383763d863ee8f5f906a1e0a7aec515037614d47adc78110821fda7acc3df08093d5e1f984368faf07c40f982768eb31d643eb4f5589c2115c7a48f5389f615027a8c15d03593d3e1d683eb089e10ca7a6c4571e970eb421a4f49875a115c2194f4788c63d1628f85409e870fac20a4f419a9a354c1218d548ca717bc14546518ca6156c32841b189d606ba0d3c1b10976069a79fc17d03660752303c6071e7b18642b64f3b8176042a79cc6090c3615b279bc4c309723cd604c83d691f31afc35d88f911ee15b2799c4d7068e1bda798c52b099a144429b4f2f8a2611242024f2d8a56113426a853a9e57144c29584490a67135429940a78146029c2864f2983da07fa793c045019d) (ReplayFast.packedGroup 6 0x42fe3838705217e1b6c821502989ce457a7fec71f0e3a19047fe90290e0945961d784c8a1d70eb422d83d88f4711043d190eaa2c705c4299c4d50a56065c8288532a2c30fac20d515f8b9a1c0a8aed01d004d456e83e86f6a2b315742ea515782e20ca285cc47d0d7642e27ffc6e71ffd455635d86ad2049454e38b91128c0b181483d5151875a13228a7c3bf099145361ee80b30835452e2448d04a29316bc1e851478a3e118c2a150bd8a560d0c85e47b985aa19ba209c4130f71451605d8106a2871a7c382514180d60b54087513f8dba1c1c38586ab1ff94176295905ca27b038489dc0e5004d44e61ea83d30b02167c2ea45378a5614da89bc3450da61bda89ac1db035544ce1f5851f08a21052898c2eb16ad423e0ae908ea25f051c81e512d8e361c642b6512b89fe142c39750e5a1ca1c12894d051031d449e2b68ff90db61c0a88cc71720211e1e3d987868ffb14843fe50d782ee075c04a81a8a1a31abc35e902490871bec4178777908a14bc421873685e33fbc37d42eb913a0bac3bb8b510a42138c2a0911916a63d1c2388b4b01a2276c17890d69ce32114421900e8eef0bac273889d05d61ddc7388b53224e2d6436e90d0a24f2944892c52b20ba448e3fa9121908a210c88dc711201939c67388b5909ce1b7446488c5204e1c1a738ce711672139c88d511f8c261ca2885c6e11fd31ad43834e7194a20d0c7f447778eee0bac36e84eb21a133fe67f8e711ee213223bbcb5922161c44297911916a60bac28a877713b6113429c87f5223b2114421900d86ce14bc806500f8e22403a88cd11905d5446e37090d1a1a21c1a88cc5cd21fa2ca288bc6e10e1543f635a8704a1bb43744ed5067817635c23bbc17703ae02540d842eb913a2d541758a5106921ddc5a8852120ce443c27090fca21f077c7bf4a3d8a5e1c4436886fb147a20ba833c89d16aa0bac3bb8b51159b148483c47fd83be419a3bbca510692135c5668b590eee443c5a947778a560d2426b85b720ba1ff43fc87ff106a20e43bb86fb096242da887c7170a2a14ac8898b3902e242dc3bb88350ff214d48088b4b089210ec4ed910d16992b36528852b0e221b44566905c85d70bac885d0cf16a140fe1d6845b207d2b2e1a2880f8da61bea175cb5509a61454295910b16b21c5c44e911316720d1436982eb0b6e2b2c37d47a381ce2d32175cb5522162d6438b91131672227426985150a562d4c88a89db0f460bac5a684430a6a1fdc42087cd221e02ec1ef84090bee1cb2175c9db22262ce4462889d0c8a11647a5874701d60bac0e382270fa30b3c10c8dfa8f47276c5a986d3068a134c28a852b1186231c2938525169603445a780bb089211e47ae85350fea1fdc3fe884510821ffc3d187d10fd61f3441c8d8b08b22d341ef8f59081213dc1c884890e260d4c1ab86f9064a203c2578424a22b05dc0eb9082a0c7137c831511386e23f62888c0b30811443e8088b4a9d0f0864743510d8c8a039c3a184c308694266388852f2131123623c848ca217433c8858b5095972b2c419510ba13a2d52568c0bb0892366a249c7110a5e2b421cdc49320760e6c31151098a32441e0a79004a20b12c437d51038bc641ea880c6d116b143fe86a8766a1af0b5486b50fd913a276c5a982d505e23d1c5a580d10176360287dc51b212943e60f28f7ea1ef115c5a6505f89ba417a87ac6b50d662cb2879c1f1062143c6385859f099143be36e8706a1db1acc83950eb888e11045a58f4f169943a627f872ea1b70c4486d83128ea700243f98752a0c71afc831449788fa149424b50e7816604d2872c6730e51438e0388196a1c3279c05d8b629677276405d8b3aa1bf11e40a3848ea1bb2d2c06880bb089235c2837d06f1695436e0258210a1b31b3c36984c902f62ce2825c3ad2095435e05d8d868edb1ecc3b650d5908a1f42869c6b50e55432e01f809a833314bc36890ca831f0664251818ea1a31ad459450a986d242a2867c521219b076c84350cb8c6e19bc39d9015103543262328418a0bf11f482f50c78886145429583df21861d9c3b5884510461f443fd8427093e14d2862c4a309420ca281dc47d2075430e05d843f02153f7e23e8fde9043208c4104ff389763fca860c5270c261c9a85fc6df0b761c0a85ec17120a942ee2db86faa1730e6c24950b7832642d60a3814f165242ce5a7877d88fa149435f877ca1631ad459b50af8d6a1ca48578706a0bf1acc82f507189a241c2831c47d0a4a418a855c17703ae07340d781ab01c242aa7a0ce7304ae3d02857c60d0c0a41327f4c6d906d208640b884d506521e8c42287730326051c0a78b29169e1ad47f450ad8a4e1cb2855c15300f542a610c8328a14f11647a550a58592428e42587a190461e82845c171064e09140cb4ac988fa418a44ec89d21160784564433989ae0ce2850c51b01763d7e3bb8f5f0375427e04386f695ab1a7c3954ad18a6e2b363fa8a3d908a210c84c489d9592227451e8ad482af057c0ab8026913b2b3444e8ad1213b134c29585150a6e1fd442288430da2426e388909986ce1cda84bc5250e5d425605d81baa1271a7c394509187d6143219cc1931fae1bda19bc337098e0ce2569c6e920ed28f651e86e906da41dc569508f82f6423626f81aaa11728f4564908986d60dea843c4e50a89421627f901ea107)) (q (ReplayFast.packedGroup 6 0x407444f81cc918f2d4436388c7169e3d445aa4f6b86e6074a463cb550a2a294426a91630fee3da489888c3891e123434f838f20d51b36313842a8d8f2d540a38a51029e422c5a7414585f20512255c5210a8d12a636685550d8d107e271854883170154718412d8a6a3dac24740b782fa051202ac41f08e229440968b551652015420f84d716a214548b187f50fee1fe43c087c91ed2413c5ab90b5032206ec0b6816f21ce12bc25490d50a2a14ac46388c30956123c01a857b0d4211cc22d846716a62d345a583df016e1ec421287530e2a18c43f34055883e11c4528812d16aa0154594818b031a107c26b913104622d44295851522c61fd43fb87f90f021f247b481bb16ae00ae01590e7969e1afc29284db08b6119c81c8b4d16960e3c1ef84030bee1ca2015c479091e1bc43e2805908b6119c0158b4d16961d541ef90b786ae1ec202ac41f08e20152859c7170e8d41ce0a3903d03131afc5944055883e29440968b5509ae44c41188b5116ae41cc0c4805502da2064015c02b01de231c461846700e62d2c3ae80b70e9941ce8b187f9209e135c85b4d598ea61f9a20fc1df083e29440968b5509ae44c446288c916a2458c3fa87f9202a413c6ac83471672060c78e81910962358408b807d01123dd41b0837116b2419638887369e3b29445948b57028e053c8594d59883e44c404b8d58883f2d5c3c5841e908b18dc39d43ab8c520eac3f3478b8a42419220fc06b14a204b45aa9131118a23245a8851522c61fd486a878b169e3c74781834716722ca4839815f083e2d6426d85d1108941ce898806b21cd3c763c58b4f14a22d440358b57025a2d548988b5323062ca435f8b55118a232426d90b91e3a1bcc78b85c3225a41ca20fc18306e21ba420f8f7501c2055a8c1d1630ff2413c3e687f70f921fd486a851509ae46240c984af09621bdc37d869f0b5e460c1c784db207643ac5a58b4d07be100c32c8424a31314940a38b29230f1afc8c2c4db20791e2e09680ef16aa29445a891630fee3da45948515029e135c247848d00620e3c23c87f90fea14ac03591310462460c882818b068e1bc459c87e303060e9402c807307aa0f4c3af84b90f1607ec6f691751cb1441682787cd09ae441483851838b5e0f528c0c7db0321107e110841ea2ff147426c8540a1cf0b9c3fb87c90fea435426d85d121d63f7c1ec83d5169a2d2c1d2838f07be109c20280d721cd45f626b853aa2f71c5c3a15155a2aa1d0a8bcc639084945de1ef8424a2eb0c1c130833ca2c714548b9412d825a3d468988f51227f174c38250a989861c2a845d05f16ad412e35c8704a01318dc1b4873a825b29445a784d10a32412c09681312012119c825cb4f2262025c8255009a01214d42388b50a01329445a7814f0a32134489887f71ed2123c804869f20d7139c2e9906987ae130c384504b94a2053c28c84d12262412c2468f690fee14d40ef8b50a0ab1034286504b871e410e2e983d4a01344c459490090ba609ea804c20b04123e8a7d7c3ef004d1d3e3a7875e9f1f0eb41e84f658a3a15127aec34322c53d4635c8b28958b00fc021849480c3018426448f98c7219b2422c3d907aa43ac1d28395169a2d2c1ef843b0c761092420c17f004d20fe1a1908a907b16ec821439b88fa0e6a41ac4eb227d20ce0c18ac4905314ac82a482388f23d9240cc52b1eb9205e35688f890231b64854480d8a224022403c4d320d1200e22c904a83ff15f40ff47ff8a5641aa3f9c1f5102d1fc62b88fae8fdf07b47c747b389be3d4229dc52b0a750e4e1c2839283fb07b40fe420183da0802213c52d084d123e23c848e891711e424545398a5614e239bc52f0e6d1ce629787388e6b14bc39a473d8a5e1cf2215c52d085510962968424885314b421441fb83da07ea3ccc7b30f311f963ff87e48f871ffc3e1474f907e1d3a3f6c83f10511ede41f87b68f1720fc3c547eb907e20423e7c8230f9d1dae411876a8f2f208c3cb47c5906a1f1209ec83502791e5641a87948f9b20d441947c790821f1a3e4c8410f991ec642287c88eab21143aa47af908a1eba3cdc8450f351dc63d887708edf1ec43b747e98f6220323dfc7b10f7d0fa63f983e887571fcc1d547618fe61d823d6c8190f59153e41e854e8e9b20f43a6454f9006153a3f3c8070a9d13de3f884f68fcb1fbc27b47c98fd613da3e3c7ed09ed12ce3f384b28f8b1f9425947c38fd212ca1f4c7c707d11f063e283e88ee31f241f443ab8f820eaa3b7c7c3075504f63b8813c8eab1dbc09e40098eaa002210fc59903de087a8b9c4d50a6b14ac29a5171803a0c0a81dc4db0a4640ea8b7c177039d1cee297873a9e671b4c79950b98a4a42e288bc4eb222d435e27490d6a06b07dc81a43338b520cca7d5c1f31f553e7e0f98f9e9f0707d47c1480583ee20121edc1f307b545b62d38f788ca707d4329421583e20852109c1f104251a76240869c828b120c0a2421183e20842116c1f3045908be0f9822e850b07d4142422b83e608aa114c1f30451089e0f98226893711f424d449588fa125224cc47d09310a2e0fa828a850f07d4143428983ea0a22181c1f706050c160fb8304860307dc18042fd83ee0bf217fc1f705fd45ae0bd81b0a2d313848a34feb8e2e3faa569c36d15a5411637190449f9707cc7e54f4789c23d1a8b3c5af0e09) (ReplayFast.packedGroup 6 0x1444266846507aa0e3c4634b5580562d4e04c8f6e969b0c3c7c2831695ab131c0d748c98faa1fea462c43b22ed230e1c783d6881b00ac2748b4f22620264206884182ee06ba206c02b16a22d4c2668099118611340bb8f6f028e10345a580bb103110365a884cd16a614444208b550a6e1fdc7b4802b01322ca45ab88c302ee3dbc0a3848d071e123c34f815902a611343fc87cd0fea405486a84e9118a2324293906f089e2d3486e90b507ae170c20691010a0a436456a440d8a4e103439351018a4e143424086070e5d42d646288c907623dcc85a50dd8e2e44048da506f8056026427488c511920f4c1ea83b1075e172c013912d036a42d2461c02b03ae276a420c02b0132144426685d30a6e1fdc7b48841028e230a828c5f720a141561d68476a0a316bc2e9867105aa22727b2c38f091921064208f6e9ae7178c3114b5989b23d9229fc4e108de1522015c53f00562d5c59cc4e11fe906263288d72820b41448b1402b8056276c29f906f16ae04145a781892075294605d91a6820b2d4429f802b13b62d5c82a81050872110c86e8b4d0c26149c7a783eb083610540508399019904160828b5514a2053c23c851509aa458c3fb87f91ed2413c247848d23922ce4528915316b20e3c8b187f9209e14fc89885d12286063c3798e32a28744c42e88a5122c61fdc28a852b00d60f5422c8465169a2d2c1ef87110f8d0416528814f0a2a00ac4ed853f2262173c8a187690ff2458c21c844321ba2d3427386130a4e0eb47a783eb0d1a106c1ec80d7059a02cc0358104a0ab2d5c528814f16a2145426a802b13b62d4c22691630fee1fec7b48821091e123434f838f20aa13fc284850b103202cc05d8b4b0e5e105c2fb802b13b6113c5a6863905a619b282aca510056276c5a88b53089a458c3fc904f238a2d548e48b390a2a053c26a87f71ed2123c34f8b570a7e41548c484bb236547260b8834720e141565a88b5316aa294401589db089a458c3fa90150a7e2d643688ce71c6241bc293844f169a46d482a8726a31347145aa8a510056276c5a88b53089a458c3fc904f029e135429f91890322426c0b58b3923670dc40e7518996ae1c5c5a88b53238a2d5452884d5029e145401589db089a458c3fb8f69091a0e3c3fd88210ff21f343fa901521aa14fc03591b321ba11dc1d6918907ae2ce42d7880ea3671c5c29390b507ae0f4c8d9844f1699471e0788818a38b29445a884d5029e145401589db16a611348b187f71ed212341c7848f0d3e1fe48278a51226241ac7e1806b167205c40c851c38c26119420a85070e5d47063ea884b0e7546fe2cd864ea13f427c24743b7876e3df28dec425158e1cd28ddc4c7039d46e622c90e6a347173c3825181a302123a420c4e7098a131c1eb88410e11462e34f848aa1ef060c3748371067541ce283841c8a7f14fc8d1802b08de07aa819c2230dd616b26d2c6e906e21d2a3eec0d703a914fe8d184390056276c8c5853d0a7e2d5c8dc8b4b0fba2d3c28d80bb20e606ec3c287cf21ee3d641c7818920711f7652891bb16aa135c8dc8b4b0056276c28b80bb029e06ec3c187dd091e1a7c8dc8b4b2346462c22b802b13b602ec06891bb16aa2d5c29e903316a62d645a686351b4644c446288c91b4a172c2e1912d0c96178c3934da59b4a367c3798d8ea3772d5c89891bb169e1acc89f51bb8056276c8dc8b4b0176146c528814f2376450c3c181baa287294426887dd2286123a8ddc5d3226146e68d18463231546be36891aea36f44b42864ad58b5e172c2e186f5225a2b528dac70f0e2e46bc5ac50df8d3e437a8c4d18906e21ba4216874aa36700ac4ed85af0c720b4c33751b189621bda854d0a907ad46be31a8734a35b16bc1eb51ab808600f420c51a98a4215028d3c51b234b1e040dd51a3a3161e2c5ab51a187da15b28cfc60707da105234ec6e505f61a728cec4f50e6945260a7851908f2135c0b8834720e21dcc3ba877b0fc63da441c83a5091a203c1c79148a3370e741e951998ada465e1f8863f08611fae3f58808a32b1b4439a5193a1363f5c4075191803a05820bfc55d0d8505160bf8144a31f4354215518da1363f5c799518b805607aa8c4c18303aa0d841b88b5923071c448bec6d10e6d45e631d873aa25f0e3c20c50eb8d3e44ba407c347101d439e1d68432a16b0e9425e83ad0a1a2d341ee917890831a7c420509b82e20d1c0cb4841871e122a015c02b16ad1e8e0c28840826b138c2a0402b826a00ac21c878a826b00ac5a8909b169610e489880970f4617441ea843b169a0b9c81f80e707e604d402480d2a13744c43d18b51005610e452880970ba20f541c78395169e144426a8f310fee3da4845c14f09191e8e5a8802b0f462d4a78ec0971e393d4625881909e3b139c2e990ea918f123444fcf690fee14da3acc21704e91b362158ac70e71062e2468f690fee14d2015c18b08e200aa03ec759104901560a081cc805701545288b5100fa45f43fa90d5202a00ac0b584af096205c459c889f16b20dc437481d3039e035c073850b169a1b343a5489f8a56426a015cf1d14a22d440c5807d22fa1fe482787f71ed21f243fa84d50a5644c4118819103262ca428a8b5700562062363c17d004d01f65288b5109aa062c02a9131118a232436391630ff2413c463806b00fa022408d819102d6))) (q (q (ReplayFast.packedGroup 6 0xd2437883850f021fd480a852b08f21eac002816d02de1c4404f81bb0f621cd400180070a9a215c05d863523c1001628c814f1e621fdc7b4848d0ff620843fc904f0f021fd4295847903221f8c02c8005089a22f2002c0310a3211e442b80730ebe1c4404f876503761ec400283f9017d1eae28c814f1e621fdc7b4848f091a15ec3fd88210ff2413c3c089e7089a06ec05c80bb07261e4c40a87b701fa06440b6816f0f551ede33887bd0cdd1ed679887f70ff2413c3c087f50a56053c414818f220a12c40b6816f00d600c42d7838f202a14643d58711013e06ec39a8857017618d41ea88cb089e23423d5c38513ce23bc00481ba869b053c8ea85191e621fdc7b4848d070a00ac80687510bb62b4c0ee8b8513c61ed44718519029e3cc43fb8f69091e12342bd87f9209e1e043fa852b063206ec05c80bb069a0644258816d02de027a1a6c071069a0e4c3db87aa8f6b07744f18ad3170a238c79887f9209e1fdc3c087f50a56053c414818f096205b40b7806f2445027e1c290150a3211e438881bb0f621cd401a809f07f248823a8d00d0bb6475401581dd0ea2296452e8a4f135a3cc4369844d0fea20043fd90150eda208452687b506de476a3dac7b5201229823dac379059a21f443d871720ee1ed43a386e70dc61af48e5856d14aa178c06e90c30e5a149c52948bd85a6416a3e0c0ab004d1ed638b836f0e8e189c90e4779810a009a3a8c02b0ea22d045bb91c90ee640543bc900f16f51de61a38d2102e2053c28c90050d3e1b4c8e48779104207744ef871706de47cc3a384b90c4e452421c921c8ea3053c0ee85191e621fd43fb87f90ff61e047b4904f1042123c246869f070a15ec8d69213243e113491287290bee39c445e8b450d421bcc0dd8669017202ec3da4629817602d431a862f0c521d443e0522583ba3cc43fc904f243e053c8d692130a321fdc7b4848d070a1e043fa852b0326063c258817102da05bc03788bd2447405428c84790e2206ec3d88735017602d4910c6350c521dc290fc9d92392278a8d6cf310a32053c3fb8f69091e1a7c3fd882103ba1c5c1b7874720ee189c8d6921d089a486a90ec72906f217dc166866ca43727641a389e2a35b130c25c814f0a321fdc7b4848d071e1fe48278193031e05c40358b45235a4412909cb8523922d22828c57f0e5135ce38287290afe1ca438b86dd0e561d0c2938d72a01b00ac2ed91d5201a1b848288f31242640b2828d05124321ad452650518fee3da43708519029e414424752198dc240b290ac6e120a31a7c816500d83ba403452c905124271ad45975051968205c40a785df16f6277c28c900f108e21244258781209e20840dd819101fe4142806c5df0a323cc43fa87f7202a3da4806848f029e484a806cf310fea40542ef869f201a484e52791dba01e2982806cf310fee1e043fa90150bbe14640a791db169206ec59d85270e561c3c806520f8b5e0b3433851db9e621fdc7b48519029e1fe482791da8bbf0dbc7f545dba3aa484c5b8920f16f2146423c802b0a563cc43fa87f70ff640547b4882114be239c4758b83029e07741b5848f091a279435086a3089a206405c80bb07261e4c2ed8b870da21c4439a87b10bbe18bc3f345db902a1ba42ed870f0e2a1d2c3f386010c4e16c433445db902a1ec416992150cda176c30052158bbe18cc3f3520f96f23cc43fc904f241e297a909cb7114be47549098b790056053c28c905d0fee1fe43c08f69209e123c246869f070a15ec0ee88e713ca48540c8816d02de485e0dd80b9001302ec05a80090f7e0e4a90ac0711f862272909d1d516f2053c28c905d0fee1fe47b4904f091e1a7c5a391db82e242f4414819123b622723dac3930c5e18a42a787b4a4230b8c1bc520f968e47245c150e58d6a0de433fc67f0e51409e38b90270dba43943a150e38692438a906d07f0ee519fe33f8704a417010c7d1520985ca0de2903c3431689481640092038eda0432900c0dd085547fe2888534a3fb16bc33751fb8b36411a8fcc7450e9243bc8fbc70b0e3e1c748fac59b0b0215b28f9d07706ea47c61698ed0a3df0d242db82d523db01c412d51e1a3c20e4a8f5c6d1213147a60428091004d172e2e185cb0ad91dbe3b78008a0a31c148288728a3cf161c36451e58b0e478e2f1856ca3c33e543e051df8fce1e4c1c946fd869216dc37e51dd8ba61c2a8edc06b031a3d9483551d98ff2413c3fa907f02e2064c0cb814700d60c4c13c82f3042e0c9a8ebc17103ba27628ead1d514ae13545b551d589a2133452c51d380e23d728e8c7bf0f21472e32486470ad92d5e013840d836a03a40e6402ba39600ac20684e51fea2d5a8e7c48b010f021c37a51cd80b603b23e1c7c31071472e01581db081947161f7841c96531a4c362440d805610345ab9063165146d60bd81aea34f0eb42185189a25a1c9a8a1c4f5081144c681b85388c0b1834302510187be1ec286ec4eb0b9e1c2a44fc89f091d4366031822ea0e741cc397506f81a202ec6c74f4388a63d0a815c6dd0e152d5604981a696a31c5c5a7c6dd0e852d2e0bb8093035d1dc63b8800893b7035c07b902b086d231e27581ac881b1034898802b01322d445a784cd02ee2d540a388c7169641bc4ed90b58176112440c506f8ba211cc17383d504f601347c2c5911f45231e2e8802b0132) (ReplayFast.packedGroup 6 0x23462708544919b3ccc465d07d201d21ee369915b201d21661d6845907b11f6622685388f6b134c40c475f82f63db20b6c02b000605b43af8b71159a2db23d5d20b07a11d7e5b68a5716d62dc43af8b2d15a62dcc1b590e524122dbc44e8349013d1d7e59f875f16de2cb428a88d311aa1eac4038b728f571c5c1b787450e8e1b8c30290250ecb1af4394475f965a183e35a87b48bb7184c7a1416d80560784001802b02da176c52d8a590c1e293c3b28a4d15a6298435a875f14b91dde3bb87f48ecb475452c85190e5217dc3098a531e621fdc3e481dd135a034422480bb081610241ef87651031183e3078a610a321eac52686b5100e29723d5c5190e5217dc3098a531e621fdc3c087c903ba26b406884490176102c20483df03761d9652a848908b23662307c87b10fa1c5c30786e30c0a1ca43b290250d7a29323b2c36f0e8d183e1b790768bb705b48ea802b0bb61d94307814f0a3247543ec869f091e1f843ad87ab0c5e2ddc0ee836b13be482444e8857869201c40c747d98f5618bc5bb814f0a321ca43098b5b03ba0dac4ef9209017622741a480711ebe063a3d5c14f23aa146480387aa8faf149c309841482d3053c6f2416582d2003c0b247ab86d60774317809f06f248243948681113a184c1a480d116be2b444f1460f829e1464015860f168205c43d58b77068e472480287750d3e1e0439481dd0c26277c84a8b5a8f5705c43d58343165e22743dec6b523451eae0a78519200a1a7c3da460f829e146401587ab03ba183c2588171168a1f6484f869f0e52184c0688b3b1b1d183e0a785190f7a1edc3ec87d70d3e123c8c087e11ed21e1c3fb860f0a691f665a286d106923cc444e87f505ca40541bc836120c91f5e1a387290c2642d45af47bda43620a23dbc14f10511eae0ee87ab02e21ed435a8b268f57053c28c87ab0f6a1a7c24791811ed201ac03887f7113a14d417285cf087211243eb868b0d1a09e42d385e30c26233c7fc47ab8f561ad44eb47ab93b21c142e7889d06861eaa3dac5cd0e091eae838877320fe20444ec47658bb605b4001802b16ea1d943af8b7c8ecb2dd43b28b430f5648623b2c14f02e21d945be834710511d9628c81dd13c21d943d5c6b516611d9647088df0e0a17242df85d3225a22740388f5d08923ea45ae45db829e05b48ea8519000600ac2ed87650f6a2b4c5bd8b8503ba0dac44f8ad313ce1a7c1bc92090e521a0444e86130f560d2487080d10892362a3dac14f0a321ed446e88d916822ddc5bd8171068e1b4c8e48717200a1dcc34f907f0e52183430290770e860d84812832505e641123dac14f0a321ed43db84af02e22d2438b836f0e8e1ef431386450d3e2cf4247844301ba463c3ec47b78a32053c3da87b7091e46043f080710eb6227490982e510470dbc1bc47b78a32053c3da87b706de484c82787f91e611ede34f87bd16922e141a387b68f7b1c5c3a383790cea1ca23dac1dd10b2216c8eb89e7243640141b787b48f6f053c28c9071200a413c34f87f90e5214d422487aa8f6b41dc34f86050e511eae3098b63119a233c30290768ecb00ac00191d502da176c2ef85cd21621c122edc14f0a322dd45c08ad30e2e2d0c0b885df16fa0d1c8e490050eea413c34f87811ed21fe424685350e56149c5ae83fd037505b6001802b02da297c8ea8b7f16f2176c5a3862f17061d7e3688f310eab1fd43a8d015213118be37090188c530ba41bc45db96f214bc36c85db017e2e0a2edc171029e14642ed819120e20d0c44e85cf0e0a1a7c24787e11ed21e1c3fb81dd0a6a2794307c0ff0375176e23c87730eea413c3f18f690ff20e942468535071e10e42a6c4e70b9a0f421d5c3431df905b60b68a5e869b1b743a28ffd0e9105b68ea8519000600ac0a7816d16fe2de447488ed170e14ac374836d0e8a1d2427e870f0a0e1c74322902516ce0eac29a843908762d841cb834c8757146423c87f50fee1ec43c08f6907be06ec2468b6101660e3c307841c869b183c20a416da3aa000c0b6416f8b4208ba0b6c16d170602fc5a3416d96fe2de40a785191e621fdc7b4848f0d3e2d1c85e91a3113902fe0b88347029e20a45bc400380560784001409f86ce3bf2003c7b10efd000e01591d50bb6000c5b585150a6e1fd480a8007167e2b4c88d8b72800f47545b58515000e2dbc29b87f90f9a295c1a38f330da6203c34f85af0b6e227459691d906ea00261b18efc800f2dac28a91d50cae14dc3fa9015000e002437090f5205900265b9900f167d001e87a8d72800700ac2ed875115a6000c52c8a61000b448c79840038056176c3a88ad3201a14648ea814f03ba000c46b88db16ee277c5bd86d1000e446c42387811ed2123c35086a30de600140b6816f0012146490b40098a5e146424688230fb21f8405c8787244500160a780050e22146423c819100de01b404f877f0fb20024246409f8a5e40543f187350c6a18bc1d540098e22146423c81bb017603fc07e800907261e4c40a87b7103640543aa834f0e6d001e368814f0a32427c368852f11b6235c0a785190d421a8c0028193031e05b40b7806f000e06ec91180090fb21232003c711223a1dfa002c7110a5e146423c87730eea40543d887810e6a18a40dd4003805647543a885db15a607741a68519029e3cc43fb8f69091e12342bd87b50de6)) (q (ReplayFast.packedGroup 6 0x1d1c40b83790bc619d418d82ed06f6082c31185270e561afc728c1d902d9242e485889d048608e4728420b84161af41884e65833e026a598c019003641ea485c58b21b2084240bc717102e1cb4485829106f12cae1a78e64921f0b5c1bc4817902e0de4146890b869e0d5475848a185320de240bc31b05e6205c3928310902f0bcc18d90770e2e1d1c39486bd102e43642f782a5008a0c3a40bc7170e8e205c15082a70bde416a40bc31b0e521af417988170e2e1d1c83b82d705be0b7445082a50bde194c45cc02120f5228683b86e71fd6499418d87290d7a149c2928fa30a421b8c26184b90e2e1d1c0678021239611dc1e8412d899a04b240bc527003e00440f881f521e61c9415082a505ba033a18dd0770dc61b3c7f58ad3102e143c2928521063615643648729117218541bc82d7122623dc48588a11206243a18dc8170a4a41dc37184c309721c5c3a38feb06360de433a86790cf61ca43648add8b1a0f4256dc2cf218d0c6e40b852715a60c6c1bc82d705c649844ebcb2713ae2cac1b1921c863749b483b86e71fd6499418d8a3f869e24461aa8eae86373fac83b86e724ca49b440b85270a42149428786e3098612e418d8bc717822ee45998bab122a13342238f390e521b242c6858f07ae0f4415282a100d604bc05982cd13e614d408788a38eda200218dcad31fd6496c83b86e724ca49b440b85270a42149427f86e30986131c25c87170e8e0c6c59889111e721ca4364858d0b1e0f5c1e882a1025e441c0ea431b902e149c29085250a1e41dc37386e30d9e130c25c87171fd62b4c2db889d15ba2b6c56f88a3099e111c79c85350e521fe434f86c90b1a1f348eb83d70dee28fc041831b063a48e4746526f83b2073a936c7170e8e41dc2638653002a003401080ab1ee9496e5c88ad70b6e2e3a6c8c0bb021d240e1a282f0902f1c5c3a3872d102e0de41489262902f41dc38b87470e5a178c7f59007102e495c42ec1d906f5205e92d90770e2e1d1c39685e309723fac8038f8b21b21cac3738ad3003e07c440b88b91226217430a861f121e033c481829f01760b5c7ea88a10b6e0d8c6c8525ba4b649ae16e8378a4b741dc38b87470e5a178c25c8feb200e3e2c37384c324b61c5c3a3872d0bc63fac803907706fa078c45c9256a4b719d4311864f08aa0fac92d8432a4d311442a0526783ce3fd2932c9d90ba9440e83b84b90e2e1d1c7f590070e5a3e2c8815261a0ee12fc25c87171fd603442938efb200d495e25c87170a4a495c7c5c5250d763e2c81c5257a4c2008492b435b86b6382246bc8d70df5498e2f78286a4c3149438b907b0d76498439342f189a616dc1788536a4bb08646fe4eeb8d92497433c8eeaa4bb1b242ea8eea9d833b0415582b91cd53b0676082a91cf5495e25c90d924ba41ec00d92569df7029c90c80cc9dd73bac77d86f31df1498625c922d2072162492e525f8bc6033492d81d2a4bb008c012907aa4b7039c3275259808a059a86cc011002641ea54bc5a721b126ee2ce86ec936b26d4224844d152d26d64dd84471369495e0b080270712125292ac4d30a6d494e53985151ce339c429b51558e2e14948aa5251885213b429a524f8ba22162926c5130a69492e1b7913ca493144c2238534a48f03ac0748026a48b0124921c0a1019d490605280cea47f40dc82e523d8096013c24a523b8abe15943275239845e1b9c2d3874aa46f4174738ce710fe9455639691550e5543ae23286130d193f7e3e6904f21d50ce626d903b1fbe1a7c0a38338a46b2084336523388121fda875c4d721d63cca918c4f5084943ae875819286731b4c19c522da07248b481e522f9e721cb234dc2ff0d361a643a2522d809a0582915c6f720fa1cd2914d12d1651489e00580cea44b3cfc0c081d51eea1424911c3b508650606262818108660fcc01352218a12075290fc4db1fbd487605d8d92a4370acc7005219808a012424a513da3aa44f28aac7170c0a455289ed13d1ee747540e981d103023dca90bd07b0e9108560238214a42702840764105820a41c28f9cedd01fa366a3f4c7e90f21479e2208776a3c3141c20a51db8156194a8ebcf331fde417244fc14f0a22135444f4d21812e34822cbc5970edd47560d9817d039d4746288889ea37747441c940b7836602da8d6c2ff0d361a543954f3d8bc63cf28c7c5272303187c396515b899a42d28a4c1dd06f9202e2dc80730ec2202a88ec7f720b9441e2168476a1eb05c441450e1807a033a858c43b213f0f7c214509585424196153905b814a0a2a829c515100d414630a872ca08b0b4c0855007a0ee1c5c371872b23ce1cb2363c1810d8d11ae28f846a8a8b401c2a284b9097641223e1c7c30df54036270847107b1401e27f84fd06de46ec802c36f0e893ff627084710a913d7e28c8171220d3d7630a872888d711ac2a34de58ac6188a6ccc71f0e95363e14f8f83054d35ce86a84289a43174423983d496bf18541534b5d8c6e3c425adc3671c510f2e26983ca967b18541504ad1809a3e8a52ac849201d0f2e26784d7154d0ef61e583bd0991167e2cf859d09911d663ac832893c3144424749df9556135463644098f9210224ecc58120a11dde3bb8534842b162c14e821491c71b443698a0491bf414c79548db8dee235e7f7853491a70b5c15347a98f52213a19cc1710671) (ReplayFast.packedGroup 6 0x2a60a080a9004d0c7e2b88fb8863711841708686860340ec541428983060dac0ee81d2850f110431a82870e6a1284256853511921092143c84b109a1f5481b8425093e14d2132d065050d092e370817b04171c241e481ac83fb3c0476486631dfd034e149804701a50356368922a80530b7c326400395a63fac38b90770dc603540148557004a004c001872d0e52149429085270d9207f4904837905be0ba4108830505120c3a0fed0771fd6000c39480d500521c5c396869f0a4e148400d86e70d9e2b4c180822d24ca143c009802106f20c6c16e80cf063e07f4499896d1166082c43941fd8042004c067824b114e22c445581fd10a9092e0108013019e092c4988861124616dc132424b8042004c0678903068a25ac1258870863f26444ca892d115e16dc1a282191d110c6e28788e111ca230444e890311b90c0600187170e5a1494487837b02da035401490770e2e000c3968525121e149c9088521098e02647b78289828e233c46a88dd22b6216a001c0d5005215942ab80030a4e0a24311890f1fd61c5c3a390770dce355c001852701aa00a42ab85650512188c18f87250a4a0e2418d86e3098612e4569837907ae0dec0cf8300863f000c292837b02da000c29280d50052009400981630e4a0c6c83b86e70dc61c5c3a38feb15a60de4180c0250aae0b5c14c8317060a3bac48a400390ba000a125c0bb043235e2001c00301aa00a483b80130aca00942ab86e31fd62b4c182824b200e0a2431188a102c60c3a144c7170e8e19d41bc424b81aa00a483b87170aca41d492b40cd819a394c72082411a910336066823504963542066cd5b046e3a22001c0d500521594010861f0512187c38b901101aa00a483b85f70026008437384c70e8e000c92f81dd0199000e38b901101aa00a41c68389082e10e4001413189a60c7c29d400381aa00a483b8717004a1d1c31386e309723fac56988e111ca04c4180837b06f241d4166800311aa499c267851911ba14d418fd2350ff504c618d8ea706a23bca06ac0d5026104a629285271f45035609490770dce3fac16b82df24ca0352094c31f03ea07c4008801f02510c7e18d82dd03ea07cc0fb8ec11d3a398c1588e92826307dc18d8ef315a60d8c45f412985420a7c30f80ce81ab0c6c0fa81f703e207cc09480d51c8a393415c8e3c82532b4c452836303ee0c6c77940d5825207d40f981f704720352094c1f503ee07cc094412f8b121634394402980520de2089c00f019d00a683b86e70dc604bc01481131e721ca42c781310549099605d8d9e841702ec10c8d7c83fb02ec5958d7d063e364a098c7170e5a13fc3a39077098e194c05581d482271c5c09781fd0262044a0fec5270c321cb2098c12f0e2e41dc25c8f8b152e0dea094cea11cfe0ae47774113825e00a408990770dc62b4c0948ad313ad04a635e87290b16082c17641138e2e41dc25c89d909861d1c33a867b15ba1ca206ace7b06a2398a014c7170052404416f80d480531c5c83b812f13b215bc2a982650dce1b8c261874702261cb439484fb0d7a163c0fe82d705ba0a3c3278029085a2b4c34d831b1d4e2b4c34d831b1d060aec6e2402986362b4c38b872d0d36149c27d907709863fac2198911014204c40148e4f0252080459d83510f22177477787570bf504a674d8e9d1cc63a8418f925a8227154c30d8f3d0b0e03443958113025213ec219864e8417082c485c317102f050c18241fda0ee1b9c26187170e8e498417488170c9d04be132831b20ee1b9c37184c309721c5c3a38feb15a641ec8e590250bae178c2f7872d0e52149429085270d92242c2ea8a3f025e0c141bd801d001e2a5c098c2ed019e0a92097c6c9147e07f405982a505da2cec73e8579006608043c887570c0206dc1ff8911025e04c41eb8ad11bb107f63648a3f1662244477c8b3b0ae217ec409878d1cfa07f46c4824d1cf139f672683511c89362611c81fc96773bc41a88ea28bf715c433085fa966311dc0948d8906a235fa51fc37b147e2a5e16e81e302d928fe1768477041a3e8c1e849119dda39f415c8e9e921741dc38b874720f6178c396852505ae2cea132d077098612e438b874715a6242c31e86470bc6244439692390a42149c02f921106f211dc13283d8921741dc83d871720ee1d1c5698a970dce1b8c1149239002e242c182820a921741dc263910309fe075245cc69f2211205e089812908650c6e38b87471d5e178c485881720ee2b4c18d8b31117248e451f431b9d5e0c6c17986bd0b160c427eac00d003a058a79bc00b002e058a757c31b102e1c5c83a83790e5a149c56990770e8e242c39482f30d7a22e451f891104ba0994187837b15a23cdc0b64b2b89a6111c46d4a3f86aa2caa488c6e70451242e1a7890b122228fa6abc6731fa9244638b8747102e0de49318d5713b224426abc7170e8e178c40b831b0cea188c293872b0d7e2cee728837a947f242c40b831b20ee1b9c38b87471fd61ca435e88b906f22cec17182e924ca28fa45cc1f50bde22e41444b3b902e1c5c396852701a21d1c5698d9324c62cea485c8170e2e1d1c569890b0e5a149c9318d5701a2364c59dcb3b063a3aa61aa8ea89aaf205c1bc890b06361ca435e82e3113a090c12282391cae08440208d5692170de440b90770e2e1d1c2f18eaf05c6242a757c2f30e2e)))) (q (q (q (ReplayFast.packedGroup 6 0x459298ecc7120c62f1298dc38f0b5e415298cc17b03594c5e0bd8b52a62b3edc1eb53138d7a1abc2b65311a1460b1a987c45d22fd4c36059829ea39f133c8e7530b89c2115c2a0511185420a7c2fb9110a61310fc7ac4f4d9e9a450c06b8ff0884f10fc2134fc589b23f12983c4ad22ed4c1627083ad08ae0f4a7dbc38b1f6d4c0e1a38b8880fb112c169807ca603051c74e52f5a25a4bd23d5c457075a13843d59142a5ff16bc13b44a5894a1f1a343c5d10d0d4bf634f86fca5f71aec81e52f988b63d2a97bc71720a14bd6396872b0d5a3ce2979c3df21aa1ec4978c4a522ed4bbe02392a2a5db08bc1d985a7086d4bae2d5822ca5d3155c2af85d4a5cf157c2b386ed24e5441e2b38565071a441a7d5c2711f5609ea86cc55f071615941c690d8a5cb15642b085d4a5c70cfc19b86e506054b8616b83809f0b013c7c252df868e2e4a96ecfff24c94b6e0258212a5b3080c18b490b92160c4296bc5b71c414b560a18302a5a71bac3728f38a5a3089c11480650b554b3e417901513bd02be057828a9bcb15546f2440b83e207d414f4407880e13b420552cd87e2143284dc0710b6e426a965c20311a54b262c58212a58f17a431052c58bd20a2a961c2df07014a4625d84b9067a49c494852c180b6026a7ecc36d1fb14afe2a985630d854a1e36992869b3f163c14b8d9ea57b0d2471252bb908e426295cc2d516154a869508a6aa56b4ad415052b784e649fc13d52b58aa6099294fd2ab253d4ace198832f09914ac616989b8a55f1ba43a452ad9da23c2432e8f06a55715542b18620a55318ec06e909e87630ec41ec4d7387be03746b952a788764932952c2e906fd4a8e2c78212a5430d2456f529f8b0e1b0a94ec3470da61f343d28f33064a1a7c94dc2f306254a6638b872ca52f085c37d529585421c6c1325293875a3eb2948c221004d4a3e16f8378a51b0db41bc528b86ce1dda302c6450e2e1d0c302872ca51310ec61152878da2302246fc17111bd4a1607381d0a0ab0f5c82a83d481c70eb40715283875a3bda940c3ad086d49fe02f822ea4fb1124926527b83e20c3a37dc4d7032e1bec03592798b5e09e21cdc4db073501f631c927700fa19b293bc639213d450e2708457201513be27791429efb1bac1d98f7c8ef3138422b83ad07a20f640218778a4eb1b4c3688be0a4e70e2c23f84c8818303040628026a4e307dc0f9833ca4df0ec4034522b812a48ac8034ef787b20f4c2c18fa2998b13a40d545179d720d5477b4079998a132203bc4790a2e1f1a000c077000201e2563c73b158e427a936c20324d30c5c18786950609470e0bc80830351439e22d90e6a37b1b4438886352379464e27084570a853b3622f8543096e12ec2198509039925ae0f9896a92071b4c48141fd9d9a07f2871c4d721c5463626b918c8dfb135c37e509b89ae464a804c52723851be626b86f89ccb00fc73249df8db24022096c5110259203e1e589de88f7135c40743e989ae426a09ec47b02790e1e1c383e89aaf166c6ab52678a3e49a2931c17724dd19d61f9867481a70294069526181560a128d9c4e321dd07fe0c191b283db07b40ff418b899a14440c54e9d89b23a7292fc4e524cd15160f08544826b148409a50b989b642e2450c17b114148c631a92310e71496e3fd88210ce1495e37386e3208e40943a34fad88fa3eb2921c317061e1a5436146f98da60d1c37c4f298892102c79488cea473075c0bb81af203a01ea91ac47f071613ac36e84c8850f1c4414351f787120e2c2af855709b647da919c6b50e5148ae2af855720b6175290ec4d90a3a40e28ffc3890716157c2ab84e108e247de1e883d3012e17528dbc4671e01456e1c485670aae137c24a903902ba1b12883c7210a19440e04c9006a1b3193421b506984d20842832c50b0e59416e2398f00a00f0e241c584e907ad1f5e16e838088db11b43eb4fb989d20e241c585d11e693bb63748eec9f17114c3eb4f67887215323ebc389071a1f5a79ec51308760f7c91988ce9e531f3c3fd4f0187120e2c04a84e907a53bfe1c4838d0a4e184c20e454d87120e2c2a64ef989d6442a779c26b21b537161358dc49de3137424a4eef89d611fc1c586e11ddb05ec2644eeb83060cfa760c20305ae09ea757c6b509d643ba751c2990e513a86101831081c7038c1f984328bcb217431085e50e853a7e22c8f8e9d3b147424a4e9b8b3617ac2b64e9389c61b748fc4e7f8e9247dc3a24e7d899e123a73dc099035d39e626b88cb101d0e8e02485890745398e035810e9c9f09ac1084e4d988a18ec6124e458bea15b271ec05f0135376605282849b8b16146cfc047042136262d082289af316141368041042135263b0878e9677030c0134b318b4e08a2595c063044d17f62ec85fc92d716844b54add80be08aa54bc05f044d28fe02f89d78b4208aa4b5c22b003615b2488c6550d092386131805f0b4e08aa46ac05f004d182e305856c918317bc460424b8d72092a467c4cd23fd23062d38654917f169c7cf432389d61c2a190c32309620c82459c02f1e5122c67c885fc915718ec39c48a58c72110421448a189ca079c0d54111807a0444921485d8bc6188242dc4dd0a4a1acc81c469b8c860ecc218467581d23d9a311c527236d092e275815d049612622fdc4e720d115be2478f6121f5143e2bf85870e05) (ReplayFast.packedGroup 6 0x154c2ea50dda772074a50dc17b0dc2079c766921b064613e41de4a19944a171e86e8a2313ba282c9e88a270e22497c50f84d30da214543bb93cb1432149c2e392231435171e505886d10d61104510901105be171c875522394164f44513871124be287c26986d10a2a1ddc9e58a190c3e10e4436886b07d6106c06580c313da4fcc0a9802701d6488a9f9c17703b233129e5ca0b03b2497c50f844714420e0416f89dca1bb4374425882114164eec51381d92796288431b89ed246643f41c085f70b5e0b3433553cb90d621b485789eca1bb282c9dd8a2709d621b4435900f223642644fd8a210d9e05ec88590dd06d64f2c0ec81d2a15f13ac85753f18c2a48ca9f6c1db09ca4fb49cc53ef80ce08aa9f6c0a9039d4fae6839150a7d346743fa459d8e561c14383859d22594f9e0bc80831ed94f960b8834703254f8e35b93e18afe1c129efc0c30196009a87fc43b249a43fc3fa51df870a477a9eec6dd0e91391623f84810a02140c722521b89ca15226d6c34f06aa381a15bc2b71c22486c6d742b79b5a0adc1608dfa9b5b36b415a8da8a7b70054006809a8bfb196c2fe4037806e00ec6f55245a48a04441e953d983064e6c9ebc50b03a94f560ef8ffca7a713a47db802701060f4a9e8c36f000501ee073846100f54f3e0d981cca79b060c3748da5067e19247cf53cb86d6060c93181d9036602a497184b91f3e0cec2ae83029d9b079c843445f88be3b32072c17903ae03940e6435b86b638a202cc05900e94f262739054a78f0ebc1eb53c5802e007407653c38cba198c79151c1887a47029e0c6352339235e26988d6a77f078c3eb53bda7463836451810a9be738346f953bb83b205dc36e9048a77313ac054c1af0356016c01f80a8a76f0104109c58504252b7e5c6821915bd0b0e1aa82c2a76b120c23e81669dcf3b843798ee69e170764844469586ce18dc78541378d2a0bfa03dc177203a073409b81b300f54b6e18692daa76715c42cc86610b714ec6055828aa75f077c29f53ad88f609541f44ac989be2b22028c4db00a14eae269853aa33b435480a919ca3f30db437484dd23f14ea610c82c88b8b1b7c36d856d1ff21712983d01521aa18ec98387349de313ac38346c58d963bc43624e499c92394c11f8e3e9be737cc6fa82531bed38367068249048e3882706ce0d049a382a9d3c717205d4e960bb81d91ed93e3e2278f8ea747144c2248538a1ff14b42899100a1870f7c21f80dd085243fc86153a1828205829cfc47d09021b2a9cec37327314e6e374874aa33b10ac21484ad23393b360738ecd03be13ec27f8433098a07329ccc17703b6074a9cbd13113bd3fde275817b22d6406c37091171fee3f1c1378a3f067942ae85581b324714e560ec817b1eda023c419491f923e49de0bd86e124e1470e2e691169fbf17242df90469f6b10f493b4ecd83be3b324f0c4cd13c1122e266848a8be713a48e140af8be602ba7d8c32d1f623ed414549db868e3f7a07cc0f913b515be28c856e9df711f477d4339868e0ce20c0c17d03014e4e2df8702a7231acc81d538d89ba4e329c7c3090d2a1b2a9c6c6b31fed4e2e2df83af07a14b2615192c9053d4e2636f870aa70f16fc3855325871a0e2420e46a5a64a1a92918c73b095a48c2835c06b20d54e161a18810a70301c49c05383889a474a898d13110994e061a181968b8b1714382530788764c1a99dca0b15e60b5499d5303a6062992998c69f26614df62d186ec81c7116c07145c78b8e16f48964d5f8b8e4df2078c0f11abd4dfe167810ca6fb16f42b6537b833e09e2731c0b31cc54de62d2864ea193184c86453778c26119420a527b83ee49ea9baca1320c6282a9b9c0831edd4dc630f872e9e6b13a479a448b8a22122a9b7c48309020c125f7c44d08862fba9b6c4db07a14dae2e883d087430e8424a536986920bc29b3c06b1d814d961f59363889e469a9b0c6e906da1d2237cc5af0df14d7e1f58802810f021c2475059898205e482c535d85a206621d9c3b30991470631a91c122ed4d6e02683d2a6b31c4403b533b985a4cec5795289888e4a2256ac4b915a94d5e2db8acaa6ab0e3c0a3848ca1a31c5c86090d10e854d4e0a7848ea6a3187c064932aa69f053c5cd534d8022008c0b0534b8a423dfa886c7172219461e0a39186a693051c3be534787f201da09cc09705b204e28cfc52708ce025c81d83950d5a0f542e1919f0b95495e92b87448b1316247d1534594ca0d2456c53438096059a8bac27922ea09c2421c6d110854c7e29380c90c3e4c7a11bcd431bf208dc7015341828e206299fc4e902b6014299ec1f703e60d0299dc5b70cdd4ce635f8fc4a66f083414f526f844249ba99ac12f1f4504e62338138a12f1afc84b50c18e2e4302999c6511c6d4cc637a86d117494cbe2c4858720714cb60228162a657080c16c82a688ab135c1a386d30f850f1622a83c486b70d6c70d42c78c720b1a994c05b004d1e26274846707b1087e3c4821ea64f02340ac81a6a64b153c4135323a5a24c8610c8e02a63f0fac22a841a8aeb15d41004ac5a432033a028c39d158a486491e80508273032409c4b2988e23e322a1c4e50a850e7e1cf921c895312a428384fd16520e7c2c3841491b7134c46d51b1894646c27e6c4951f9a40f2461c3a51185109e1ef8426a49f026492751658dd6)) (q (ReplayFast.packedGroup 6 0x79c0c4506f805607840c4506d93ca41bc5b04ffda02a435431a8445246106260c4802b1ffa497c4f291691ffa034492f906d16c106c604c81b0a83718d42529194a37b05dc1b981ce894b46f425288468313062401550678db21cea0c4d41b031213847fa8b7e8313506ca1793d50a8a13847fa8b8722d203444f280bb0896419c22b8b670c6a0622a17c4e11fea45a45b0520b89c641e423785cd2032147438284c3241550b61b892aea70b147c766520b87a24ffc2c6920a9fc70b8c1c04dff867a099c51f45db8a4e176a6f8cdff049a37c22ddc6df0b761c2a345c6df0db61a348f2868a9c9f05c49c245e78a4a11f442d86b320be1c147f183890b0601349a686df0db64e842b6912d0bcd003e40b8305062e003c7274ef39de60c426f2c7191f52379269fcd3f152e37f233fc6b50cfd509635a9424a85715743758303067550a60508f26a84f149426e86b3217d509633f8380a847078c8404f5f868e3d7a2fac63d0be950861b6833e9fbf1b742738fdf0e15092674482491cd95076233841aa3f71b749ee91fb0e8939ae59892d10a062d3a730ce6106aa39aaa0dc53f20f214740b6541389aa4e060b89380a80b08a459885a90e9150061148b310dce45ea7b9c1d303a2131c2859004844f08a459582270abe002c7b953e98c4e4e4622c91a6a50f11248e952518fb606528d2c1dd03fd461e26a8071059e110c06e810d0ece1dac86a87fb24a14476237917e8e4f18ec86145e78bce1c9a854d05f16e541a626f90389c5712247154f53808241a27a8c093036130260bb8f6c96af054c5ab49db82e2276a603c4e108ae3d4c8d34c0589ce42a25fec4e70dc247725fac1ff0a1636925f7c6c709911b3631d86cc97cf1c4439c4bdba7d2233a5c7c7a521892d0e24191508d3b1c6434e47558eaa495253dc521221d03fe5ed80ff168527fe38b907481ff03fc498c2dd0f1524be38b8fa88f1707741c047838a324d4a07fc78308721e2c07f8bfd17b6302460340ffa80a29ec60284d70f0610e407f89ff125e24c428a928708922fbc82e8be707d60eb49b287f71ed24d4c5fa84db0a460e5490f93f71f1e0f4c20b8d57010a02840ab8b8e8f171e0c07f89ff280a29ec3c58bfd0a2a1354224905d17ce1fdc7b4935317ea4e44603478b8f0610e409a8c068f072f6c3c18f470f0603fca028a7b13fe2f9c2b7941b17e915be0a784d10add1e0e5c780ff280a29ec5fe851509aa458c3fb8f6926a62fd43c18be7207603fca028a7b17fa145426a91630fee3da49a98bf50d7e301a3c1c0ff280a29ec5fe851509aa458c3fb8f6926a62fd48c389fe891f14640a781ba81ff27fca098bf5091e1e0c07f8c0708723d443c58bfc9ea3501453d814f223a14648d24783891e10e4a028a7b28262fd4268814f0a3227fc5ed8c070f062ff4604c52103c2151a3c1d3d1181210e42248bef17ce0fac8d385270c4e501453d94010e220d9c3bf8783202a413c7a8873ca833138c0f08548a82b1b747e0448f891e2ff4270941917b5123e24794138d3e27fca0e8bfd282a1124a09541f83c23fd2a0ecbdb28371364a0cc1e11fea301aa0bc51b01764c22247cbf5280a29ec0a7851509aa14d43fb852b17b6123c5a154158d3e504c8c3d415280a29ec28a84d50a6a1fdc3c08b8f21f6461c60354158a4a301aa09d03b17cd50460ab903ca81f1494286540d8c7638daa04cf39246542ae27590aaa80b2f6ca028493925e24c46038b8f1686124c60284eb1fd248cc36f86db1e714d6604681aca50f11245f78f4f17cd124e28a94091812134c9438492891f3da4247848d0d3e4d6250fc6b3143d502e0a390faa8132f6c9e88c06a80f383429c540597fa497c603540389ce4542063c50909fe119c1cc80c7082d50060dd80b3180e106c30f8b42a2f30d9c8bc53598f020e3c0dd8c07016641cc9e88be718120fe49ac50738a4e187c83953ff89ce0f629fec42d0ca14fb60bb93eca5b7163c96d53fb89920efc0d753f983ee07cc19b53f78a460e5420a4f6d81323db29fac2cf27514fce168863905914f2e0ba815320454de691a8962a25344a429b47b98b6e1ee2970d03b08ed483e9198705070217dc90740a38146033a96ec019003e03b291cc481060541661aa8d129f6705dc0e64a27940e0b5460b4a25899217b49bc4a2382ea4162510c5d50dc23eca50fc4dd0a4a16721c3c0e7051102d60dd90fb016a0e1a02ac177035e48e408c8054943302649d24a0b836a07324f6c36b06091d9638b92dc8c1b18343b2463f8c7e469a4eec1db2435272e27591dc936f435480a9177095a1cd2436c6e1067521ae0bd833a90870da477e45c790d6288c2e389dd13964fcc513871106ce286442145c7941627744e585c7143e16dc29f8a20908726dc1a484d7108521ae4f685c7143e21b44358a249417171c50f81e1141528969e58a2493bb282c2e38a1f03c2282c97089dca7e7171c50f854514154f2e271852124661ad49f1859c8b8f4f2c2e38a2706de282a9e5ca0b0b8e289c0018a24a7730dbc0ec817724c6074c82489fb897202a22e3c5c713f60d94807884d206e417450c89b68b8f282c2e38a21277226dc1b5905d0fea40545128a0b13da1c448728a2306ce45f29dccf0b1415171e2e38a24a47f139c88545c786ce446c2e3884d247e26da911c59b0c9a) (ReplayFast.packedGroup 6 0x110c84188a7a262403a2a6c54d1dde24822a6c54d0132174c803462f8042006c0ec817701da074a2a6d05b22b618bc43088a712ee24b4104854d08ca248c06e8adaa2b713ac4bb915b20ae24b28add05b03b208242b280210abe006c777849310c24eec32580ed0c7203746d7505b92ee082482d90db812a078c2758840a107145428c9082a0b70e244a5895f10b6250c28891b720b624e44a983df050e258c757890092ef25dc86d81db22b5436e4bb84e303ce486c76684ff1acf008400d81771082073408d80ec92ef138c1048d6712ee436ca0f8984a1b708246b381e10412359c8e884e31fea15148a4905707be14b403b884721b6267c4d489350c6a0d9436c873ca3a308246b38f4709c6507c4b74d679ace24e44af91b188c604d26b3c977128611e4444814f0a32138c82b80250ace0c1400981630a5a00841fa83df2362219c06780bb21f6359c85b877ea363077c8add00312bd452638889a8870f075c1c34f6788823d9c438513f871225fc42d899ea1b711bc2a6446989c611a2854c4730a99423638886350e71420e1c4899910b625f24bcc3711fd525de1c48013004a3a7490e86b902c125d626e86e124e525ce26e86b9093124ee35c89068413082449d49258c9e36922b5c51d22b508264bb820911ce25ca104c209124a15ac4ba93d120a625e2104c56b12ea08244b9851512ee2b4c4bc87558da21d52483c4df28651d4636887508ad715ac483426d84da4eda832c36f06f515ae832906d12ee0b9e0128567060a004c2b586b52466242c189816303b20e0414c82e6a0db1b842739016801f0774844800ea0cb0e2442d8976a0af1b8480bc18324e53f8e28184c89f6f22dc1a4889a9ea313fc8324deb8c7230a2178c51505e212c44144d959bd606dc6ca4e838b1e4e3a5edc90b0ac64aac84a4b8781ae3cea5c1c6b5241d2dfe793829e96f30284913921296e3051c85a4b6982ba42325b3c71122fa405c92a4b61a84e0e2442d4b5ba0ba1fe470987cd209e4eb2007c6b524661f5c840838127c61c146f282e3001e0cae87990da82432274090831916c2077411393208243227410c8b4703ba0d841b7812106860d145308a4d14ba1b64807884910961e943d08b5b065605ac1c082cd05d2296c31b82c901ae073427f850b21a601ba5adc89d168e0dbc090834314c2403c42587a104320dbc53081dd07020d8416682e914b618dc1aa82c485cf1ad4919870527c63bcc1c0412186de0b9c0ee812085cf0d8444e8219168e077418c86d9201e21243d28321065205ac0b8901d050a0b9c52e8b5b1656073428284e725a12d6e1798b5a85cf077444e82190db20d8480788490f4a0ca45a38171218a1f349ab82e714b52d8644e81f503e607dc5adc2191d060d547344b4782ee07748414b35a59e4d5a0b7c27102de09ea52fc2e306ed0e1e0bb8f5085d7405c82e42e7a10200aa090c06f02422e04175802b05ce0e02175d08105d504868378b7b00de04845a4838714c2297c44e8fe30055297e28a90bd1206051c0a790a917090e1e0bb90828243195c015836b05120e1c3288b6906ee18e422081211c5d2796220863517b523ae27f905691d31c4498348e78a42078446848df87b20f541cc8fb691b7138c88546a5846a3b2a34ec6af0d3915ee3c1908b0af61a922cbc69f0f050f8e9fe8e3680df00ac0378b4701122de4104c1e1211102fe2848414811300ac0378b4701121b849188a5f20ba2cd40c187f5202a23b4474836b017e2dfc88d8b8723f205b482440bf80de2d1c370923111da23a41a68fe5170e05b45ad4089a462297c82e87f5202a2e0c04491eb170d022601583e300de2d1c9188b3506e2236c04489e5041205b42cb806f168e1ba40c1923114be417405f88df0c724a4c5b348df80de2d1c0c187f521aa4a4c7d68b67074a4802104c06f168e060c3749048811301bc5a383712462297c82e87fb104223b447481dd070e0b8c89e8bf5254a2d9c10480890c4e2dfc22091fd04f5236e1f1806f168e0dc4166914900de2d1c1b889e505a6165e9048b7e87c701bc5a383710dd22e0c0c1889d00560cfc1f184f183ba0a2445f8bf487c748c452f8515069241743fc904f0f9a13544f2807121c644a48d8814f0d3e2dc481d906c83130db43748fdf0e8901be0378b34817f1134223844113ca2d848308b6680df01bc05f81dd005502fe037923114be06242788b7920ba1fd480a80bf005506260c484f107c62de2278cb5903110f8e0af923114be136c1ce84990d3e1ae48eb8b82831348c452f817116e213440a7818916f21edc85e91d1068e227434f913f170502fe47688e9249650c2037c06f170648c452f906f16f213544f281710a2a41743fb87f91ed2413ca09889d017e2dc40a7908b26a606441c7869f20d502fe0378b832462297c8378b7920ba1fd480a84dd0d7243bca18406fa462297c8378b7909aa14ac4f2817111d6239c3698347017e2dc419c84db16c2144c795844911be1fd43fb88d70a66236c0a387c900de01b434f8499071e02eca0b8149080a13c41f185970fc502fe9188a5f20de02fa918c02b28722d1c9188b79286a23b44748f310fea405480793b9170d50e601588ed11d24e52a1bd3fb0e1150d65b8802b02ee137c0ec81ab02ba2cd2a19c15d093150c68078b86a85f142481f52318056))) (q (q (ReplayFast.packedGroup 6 0x157c00d922b08e622241a4895f08da454c49c8921045a10ec74340938bbe219c04983891a41024e082809312bd041616585df10ce041444481e512ae254c4a584d31115024e2ef8867020a222404988bb097248ec8bd48bb83ae21020f2c4e503ca3fd44af41058bbe219c1c481051a42254a452c8a5127111d623a81df1f192296236895e8a231c44368863b0e6904162ef88670596255c082851112421b4c1a386570596255c10491ff1296110428a88d68a230b2c4ab84d70bbe219c288888b84120b2c32b91ff129611042b289570abe258c32587110c6a465478d884d08ce40dc92689388a23195c2b2855f12be1c5c49241058cae177c43382cb12ae08241c485650716157c2d791ff012e252c1eb83d50882136c23389431272144446783df0fea0a1c86a8963020a248432788a501ae18a61b893d8820b05c41a381048bbf18a442985df10fa257c38b819390a6222416589571116135c1c49113124205c41a3847b10721dec8e481932602250a445c88901de0e24009838b004216bc27083d71e8e01ac49c80cf0176444c4458921243a1a7c8c6488b9112004c012894302c6053c6b5487da19e257a2efc62910a608244a984450596255c4a585df111221f444585af2205222e49086d309a6145429a87f90f9a00ac2b386f512021a7c101890a90fb11fc1c584e91dd9177e1658957129618a442980ef030e177c4a584d30412254c22285150a6a1fe482787cd01de0e241c591d7239211ec34f89430b5e4b849b648538412254c22282cb12ae258c3888635232a213481b88532756252a429c2090596255c4a989630c6a1c448ca88470aca157c32580ef0a5a004c0108f471272033c1ef80bb0a3632e43e3462985960824314895712c61b44388867d1296110c2698515251519f61c4838b0cf918a6314894b0eef2b344af467d89c211bc9b546299f721454104844307120e2c44491730c521fd403590d50ba20f5c1ea84b908ca24e41ef895f0e2e1d0c31380dd085118a64448209088603bc165895722e61fe482783e90bbf24842988021003603b41b8818303d6074a173c3712226060c9eb42cb85960b9c4af452980e2108e06e937e85cf0b9c36e842306de1d22211c2e70dba406491d440989ce4772165c2e712ee0b2c2ef894a85970b9c1658423041210242ef844316a2189c4448f2b1ae61fd2204c20908862d441c4885b0bbe222449c8943119e1fdc3c0848f247602cc77f42e78eee102421182e71132222c919861f10f90b9e104897708460b2c31488bb0886135429d87f5202a403c3bb85290712004c012867d10b61ad448282e702c63fcc18b88530e0a1b841b58261067d19f683689348c4b187c919452992be22ec21182cb0412110c4bb86290712216c4a188cf0fea4054807906d1241102645d82090596110c2898423081222248b987f512ee23a43144409917608244bb8423059618a428983df050e110c388852d081222448b987f700ee44fa204c777041225dc21182cb117603bc48284090aca0e24009838b0abe006c27385cd07ae026c172891088130f7c1fa84430aca155c31282df07020de420486b908fe07042949106881317dc28980ef0026006c8d18705013619f46b093a323e61fdc0598408920b0e2442d93f102da509245dc777041225dc21182cb0c5203bc2b380250aae252c4cc92330d6a22ec4b4843f120a264487293f1234627b41954905841215942af86570c6a192c23b8f1a9177187c46e48819b5a385a43fc0ef04121594010855f0036037431d865501da08bc6da477792ee243448d842310fe082416589772106110c1c4885b121245cc3fb8f690f0213542478783029e43ec05988bb0d3e41cc48246299136266c22184d50712458c3fb891d0f02220487d881912e226a405988f50d6a41ca165c2cb0eee18a443c891d001e26a2440c389028e053c4b9898c90a711fc1c5855f0aae3fcc51087048c531ddc42985650abe0dbc9ee86290c9d217e1b7862890a74f4443a47778596219c4b190a912be48ec5a8454d8932250a165c42312ee082438882cb1296222443384d520da248436c83652106479c854895285971ccc21182090aca157c31d86550a9a1ddc42980d720da18ec1b38567004a157c00d8305110208bc36c917910961e84165887d05ba217c1aa8e8090bf0aa4762831d1d9d0b2e2b2802105160b2c42f8ea490a71594010828b0ace00942af801b05120c14440822f1b6a214c7528e6710bf0c74756485385760ab443e82dd1ce91dde399855f0aca195410489770c760d9c0ee877706d6389a3bbc1dd0c76159c012855f00360c1411787771c46386418e8e008eef0d9c388892d05d622aa2a6c4230e66157c2b28655041218ec1b3854d10a6004c012818306d625d42e38163029e379a2a6c97710de108c429820910c21b648bc884d206e08247b39162884725dc104852d071215942b380250042157c00d84eb20b6153418c83051246420c9dd817724e61b3c6e1886f10f21c441b28dcb0e7a211c42f893b0b8e11e426687c7045e03b432a8db508461dda6e5d3bb10f218ec1044dc3924607649dd80250ace153418c830520b608242b280210abe006c145822f01da195406e8db51b560af46d44db59b86372c18e8db495b738241aa8e1a924708244bb854d20b6219c0bb93791296) (ReplayFast.packedGroup 6 0x2c72250c55522b111b627581d9108102e628c80b902a206ea212c20316990e0e1a3910885e31b4c0b887e285970f7c29680768513147c0ef8f7a8413051c85e41058876144c25084ad0a6a23248bb409389ce0f5a044c14f1bd9006e1798326800f08241658093000e006c044899d27a2269c388863505e22654220810510e60a2444a85150a72229c27487f51266405c80a86cf0e690a2622093d1134e18d438888510706135479687f50fee435480a89b7233a3ff47b4900f0e6a25b406b8361126612b436b86d50a4e060c21281d509da0f94285857b122a23944c086bf26e1041610482cb000e02244ce82f1132a1104049801b27a2269c31a8105112a135429d87f5202a467480780d7051224ca178c09311ce006a044c0070596024c044893306d64a3c47240898596001c049801b27a2269c2b3802506320c1404481dd10fe21ca044d2c311c9006e16589a5000f0824049801b09a6004c01285150112110429a87f50fee40547b480d508da001c2a6855702c614440a787830d3e4f4448e88f5062e080c45b8fb705e1155e23685df000d15369e8889a8a234f444c6400788da006c04482cb0026009400381630ace155c3618899130a246c0a788ed062e080c2cb40078412006c0498007011211b416585110a9a226428a84d3088214d448d85570aca18843fc87cd0712004c01088ed09b6192c0a384990d3e475c37e8935116a0db496582d706ee033c09391f68c97134c40c80b32596165e45a856b86920bc22a6c89909b60ce449a86e9202d144628a84d3088214d43fa901501aa26a2236c2090036022428a84d3088214d43fa901501aa11b44d4846d00361454104809309a6022422085350ff21f3423f838b09d23bb449a9357143222d2236c09327a20824003801b0112145426984410a6a1fd480a80d5020a21e447a88010eda14c416580250abe155c23584770a4e187c99280b30f6a051c48e846d0baa22dc8a0900688db4c5c936446b89d20e241c583d107a602649744105968e024a06ac711235d022600d85150412024c00384d301120354082884d206e14d421c8f010a9904169e885111345035600380930412006c04493d113461b44448859720b90226003899e8037022400380930036035492f899e81ab001c00d80930412004c2b280250abe22444cf846b0a8a25fc0b1864b1346053c31d8dee803708240498105000e15942af87770c96006c4c6863503c238da00dc7770412024c08282cb0ad611b426b83890042006c90e846b0d3e26a48a4863501aa07841a38349126a22d41b5818303a6297c07647778a8a024a2b5d25f0ad62612236c88d08d62262082c013090a00940828163000e024c2368899029e151410485650abe192c4d486351bdd11b64738092820b1464049925f03ce11e4104852d0a8a26a48a491af108e1f1c1ef916912dd02264cc808901264f44082897d20c62432082c51908f20224003899101260824296899b0e2218d48d7884710961f1c41083df12d246dc43784450f7228644574089800e264404982090712223c26b808913324f444cd8711235e211c3c08f690bbe25f43c1869f11ba41cc059848e811326444b483df087a146c044899b27a22662044c52d0e22506a003c10501120e241c6800712d226640f4c52726ed001e044810508da21bc0f4888f0126082429683df0a3602ec4cc93d10bbe266c4be871108f2001c247446d820a02244cc809303d20414044820908da25a49e8899b0da21c441ef852d0bbe25f403b884722f1022604980890c5f077484040898126082404488750a2a4f4443c86d124aa165e3fa901522f102260f48093041218bc42987770a2a134c22185350fee3da404493d111ea26342cb8f5c90a71454221877710a602264d4808906de0b7c487928d116a474c49a4853a7a223d448e86bf1eb91dde44d93d1113118be28a8209088607922efc4db097314941c48013004a12e424a41e983d2508c049437f86d60dfa0f4c10503d2177c43741e983d2177e04981d90bbe18bc04981d904121594010855f00360dac06e822f051603b432a8da91b560af46d7462f8c5e024a0f4c09303b2177c43c8515100e07a443045df8042006c2ef467d86de498a2efc36f01da3dca0f4c36b0c5d041608280931d9a13fc0f3921b09ca359a082c0930a7e07a4082454d8886110443841058712004c1c5801b09c219f423781048973058481c445582e21152235c3890026009474e921d02c31afc0b0419383be11aa082c09b07a5024e08282cb12ae08240c9894b012612e44b1452988ca185c9fb44b990ce110c9d587f5202a1442049c2cb12ae064c4a584d3041204144338443012622a428a853510021db425c8529111112e60828867012622a410482cb12ae064c4a584d30886145429a87f90f9a1fdc1c4847f071613a4776892115964d5c89b85af12a60f4423289390d3e1f243c0838921f6505c0a384890a99064e43e84b9020a219c4af8717159a064a25cc10510ce1ddc4294105859604144a5877723fd04161658209020a177c28a84b88bbf110421d88a512a512e64ab822d92c60796368871109a64a2a082c2cb12ae134c04988a904120e2c0828953088216dc28a85350ff21f349ab892103061ba40f281d711120d248828fad128507962b2855f0c9e2fd2082c8a912ae)) (q (ReplayFast.packedGroup 6 0xce01982dd05be0b5c0f789d5163e2bb409d85471c62147c2258b0483df389401982df05ae091c0f78e370c76301c58341ef81fe07bc0fd8a45083e0d1c58d424780660b7c31b8e370ca2087e22b84e10a9107ee22b865083df486c84393fd09fe3eca019cd5506f60d8416e82df05ae00cc4e789ab13aa27144e686d9108a213481b8f310b8e072e0bb8b6880670b7c16b8033163e2bb458c844d1c6204ee7128d5506f60b7c16b813b1c6e072c7018b2b0fe636c415f8e08839738dc67382c1057a36c470481cb05220a349d882470aa6156c2b185d512161bfc1de413b9aa62cc49fe8e031b620c7415d8e1b1c1227b400e865280670dec16e82df05ae04ec07f83e30c6e36c471b80db1662380c15d8e09051a0a3c29d8df91aea38cc019821f03f504ee16b82df0276189c31d8637160e2c4c9b28b011a6e35aa09dc37b05ae0b7c71286d919ca33a41b082dd1c6e1cec3288d531662211c42684211c061e0481b81ef063a086c70d89ed102e007409d817d0366194c0e68e0927fa38c413f8b131e62272490f8b0c84ff0b7c16b844b089a2bfc456921f06b209fc1408b0b0a3202e43b887e49b6b11349028f2c9b5f11347068f2c97eb2fd445f81d29b5b11343384aff9a6e112c57f4dab8ca222943d54d738c72430a4e8c0dd1f6926ae16e82d713560b5c16e8d7313a227326d4ccd9109127466d489d12006274a6d4d0891c4a0d1c4e24d7389aa0b7416b82df139e145429b87f5202a446c83289d4822700740894d6b8a26229a6b3c50b09fe46026adc0e91ead09b696d826d0e0935561bd836f06d60b7c16b8ae515c218dc56b8e251c6e2cc4701831d1c360bfc6a9c55d1f4d354640d866c9a93149c9b849c99a6e273c22389c89a6f11342248b008a2347540c181d30a2250ac7cf4d3183123f621f1c0ff138a2ba4576844d0c6e0f8c7184d2f8dba06243a24d2d9aea06dc6ed417982f24dca366c0dd0d9934a60ec817721ba45ba690c523238904de17f81370d323bc268dc14f214241c268ac6530541344e0ef900299e30e3c8394ced82ee06b266cd04f0f26334e0a3888c874315dc1d08034997305943f583109937149497d4c9989ce1b748af4a9582ae487a52fc4bf0bda41324dbc1db02ee408a4d4c4eb1fd1269e18492a2806b15dc01a8392934b2904573834715f1267e33c867b07b126762c582991ea6103c14c8f9304d60f624c0c61f11d1246e293841a923314848c949178a4e105a440c72d0a4e033a407c36f03ba4a121e5c80f079613342688ab28e3b1c7438f9025242d00261a380088eef032420d46c5a5b61b1239fc223067d10ae006919081cb03948ae43e58572380a0c4c7170a161c3c48b8ba3123624644c092630a8a29c45e18515110227d439f86e90306075406b899d0c4e06245e6899f1766110c8b187f50fee43543bb87811ed210ac21483a5074e0f947d68bbb01721b5c43e86a10d46477a4cfc71717462604440873f0a16498c5388545178627d40c181d5133a1ba42838803085a4a4c5e4816517761134044499da6c21cfe38b89f50a16498c53885451786145438e84fd17261cfc9ee899d209e1fe47959173175a110c9b28bb2933b2f3444691c913391cfe38b8b9306c61cfc38b850b24c629c44d281d50976246448d899f179a39fc7f949a58e2e142c9318a710e3a0bfc48c891b23b63f7c5e692df1d523ba24cfd2df1df9220638b89811746142c38e871f03ba46940e88b9305fe4ec41b18880933b051c5dd84db1f99260638b836f174525fe0bb81db039d1b167ce858f0d8925de45f92ae92e70a7c03748b1840e0a7c150861d019d22be241923887ff0ffc4578d2e8ccb15e445887ee8cbf197c32d86651a61197e69b865f1a5d25c615a8d1292df140423e84f91f0a0f0420d496d836e334a4b4c23b04a633c223fc48108fe47d21ffc3fd07fd24d61aa8d149267120423f91e4924b0ab466049238552326248acd1b057a33b2488c2af1a3524260cf8cd8920b08ec18e8ae691db11f4241934291d3010c2c448d78b36120423f857f23c522ee2f1864e916b00f423f848301424ca2459cccf031a326a457c4011a5122962a885530c990ffe1ff8d2c913713a404c900a805f00bc0fd8d4900e921763ab86008fe3147c290885c8fd7050c0b14595a3962d422b8c5710b2a1fc43f585b89123077492541ed90a2434201dc03b03d9223626b93e48beb1c7c2fa488b8a264a1a43fc36f1ee521f6268908a8f0715e47dd46d789a21e0a31fc3f10c7d06160c286d690eb43640034853852e3712428cf8b000d205699d8c2c8f2705c494e4087899e021a3bbc52d25e51cd62898f2880fb037403e46d7810a49ba36ac52120a11a9623290128c9711249de457d8bba0e863c988150c0107b62be91bb03d9092672982451c7d091e71b8e350cb238ca120c523074108fe11f82411e82094c1288d50848308fc6a78e6d04aa3a2211fc241048e08f411f8d5a848f09046a982451d95090611d824304823552119c2470466392411d82431c95091e3258249048e0934739464b9c7e38ec1298e40846708cc11c86a48b2f26d44dc8ab108962a522a6d2610a9915ee2bc88b28aaf13a404781a88a9b07440da82848a77166c2f781f506de194c32a8fdb001a00840da80e90cee06040e6451183064b8a276c0ff0432) (q (ReplayFast.packedGroup 6 0x78e63e8bf90a2a229c2268c7480ab13ac0f1900108da00fc02a927720ae129202ac46d200200fc1c384eb277e0154090892680ab078c0b383810046009402a45bb83da14545a385c703b242242dd8b6d16e611344538b3e8b7740040ec908902ee149c312861f1ace40d439681cd15b61c6c9d841ed83da07642a4d2c300dd07b6800846d007e13ac2dd852710a2312c9da8167004606cc85f89ab0d621522039c21100e607b43a68c3110562a1c82e8c2d06e2060c5cd87fb10421fe43e686e90a2a14c438b8feb0e9630bc313883d0b8e07ac22682d31fc2074c01588150ca6035c30f8203280e02cc152483d8a4e00ac30f93510e5e4bf4579482b950e1d8682e87f5202a30b488d8c328e9b01cc0f682110e9a20ac3b0883d115a1ba41b6818306760beca108217267a4174400876d0ff21e54569898518f222442e3844d05a601bc49e8b0f04060b5c111894101664b2c4b985e90c3a15b24a0c7b5021e051c03584251d8124f61a485b723d922b603981ed0e9a2b4c63a483d95a62eea415c36d0dd24f743a2850b030607fc0ea9421117e243c0b6476195a62ab23a6c211097641743fa90150a6e1d344138c7718f631f482e88010eda1fe43e6851516e60dac0c1861f0ec2142c81081d503ba035c2e3844d05a60434a03807101664b2c5884827a23642643688c728ec32634293836b27f2060c30f872f0d3e1bf458893512596171c05980cb05a636bc06b81851ee91d3682e87f5202a48fc353cc75223631f229bcbbd22362eda25dc5150a622aa4557911b109a40dc25d83cb0a6d12ee534923f155907b6039821105ee12ec5cd86e9127e07b461845d786e21c7488944bb897616d628a821b0b3330cc5b38c2e89772e6c1088c31043b1b84293885104390f9e28a836716ce2dba17bc36b21124a3c0b642818a2a2ef43aa8bb8843b442c34e86b5097649c441e421b86ce30ca039c515042208742cc8bd7150e41740b887f50ff241fc3e6904f127a25046168363115a30bc8eb83470da611ec1f4888d12060c9419485b50b6200b40a482f704361a9c28a85310a56209c415854f0e9a1d842eb82810e2a02741f3807305161ec407781eb19a922b6108821d0b322f5c5439237173630cc4568c308b33295c5558dc914ae2aac6f8905d0ff20d8c9e8836f0b32336463c45998b322ee26f8d3d115592aae3f68aab1bcf41743fa90151bce03fc88d8bfa9bcf41743fc923718f6372e1b18cd8955729dc55790531555295e52b8a7701fe41743fa901522362fec6e4d3d117f1295e52b86dd1b9222b436e8dc9160224a26e4c1892009295e3f68a57246e31f43128b7294af295c3128aac9253261436e8fdf200922b6293871721a516e6293861f25310876108821d17ae16e454388ad042230bc8eb869f218230c22dcc9290b722e6a494cbd7115b2a1c404d23718651fb64568bbc8b7330c435a90c0843b195c28a8531042218bc2e38929079614dc3fa87f920fe40543e6904f1a9e44645fc8531079614542e385370ff2413c3e687f520fe2ab40b8941318f2475c1a386d308f615cc1b1832506520bdc10e85b910121fb43534d4f9a9e2fec8f58bf69a9f403c5578c7b02e2504c1b183470da62c4419482e5252d313e5c588ad177a2ee41b783630b33166477e4929989e24a4694c6dd203124a61088c4b17f2312c4948c4d16e5313e4568bbb27a22ef2626c61705be1a92625c6132465312616f837c982748dc63e4929a46e2ab2456c8ad14d109c696d8246811b023413849279252249c8554be3886e001a5d3c219068a3a2a343c4650d0d2a4e06593368d171a2c382483d907a1c12258d0e309624da24b3c50b2225224644880c723491bee36983470df5259622693968aff448c79642119826313410881d91526353c624857f17c641743fa9015174e3724627923f23d6312a2bfcd4f189208440ec8dcb152508464b38de715262594108939517c508466e48c4f0422312c6a7905318910846626896712ca379c5498d2906d64004236803f174e26a487e83810d6a48cc36d86df0afe09bca0482111215379e6f3908917c5379e6a78c491b97372491b8c4e9b93304c9e88c4c9a9f3134270941f182522860ed84e5236a20cc01f88a09187109c4618f58847308e46a74dc5854e0a7c99792c6894b0dac89e40d581aa0f7c25241a989ca076c0bb81a89b873b4c0e38dbe8427011c1094db1a69e29926b5cff90e5135566e48ecb055a3aaa69fc61505c211843444d3789aa44a24e2d3451741202e10c83208d231a44376459997160d1c534405780ae166440542b9831a3602158c38d13890aae6c482a91d3239dc15c8ed485530aa474682ab1cd10aa615482b11d6110c61c5838d0862001a674c6890b361a32586c5250e321ab439549c5871627140034b07803a149426d922c96030044011816324f52bfe2398688948b141c34d912c93db11f4a0749cf86ce27261b18c02938b118421949ab89d616ec7fc85c51de1245e8268706915b48dc5c54285850a49843b8c0ad0399126e292849a8ebf03b490983ef122d17562f186731f91158e370833e8a930fb4311453b8a4a01420bfc55102fd0f8e2c285d48523476c1ad427f8b422b743af4247848e37c46fe4247848e388411a8df6848f08e41218df483f701c41a18d3e83df419409dc37b06d6) (ReplayFast.packedGroup 6 0x4b2c063d241054100ce063862f0b8e00cc0f6821101760764317878e818f069c0f193d118ee00cc92f8c6b03b207b4108851b018e171c2249089114e124a0f1cc75034f00cc0f68211018e171c0f1925f089607640d38323211240040a3836d05223d6c87d436d97e6403c5da884b10422e0a191c1a724be112c0ec81770b7631b41b68bf3201e212c41086370f721d320d3d3d124be112c05d81d918e20a443fb88010f021db487d8147034e01ac169810e83c7031c01985750e6607b410885c7017600cc0ec817703c60c8ca0c8f7b08da13fc0e6863702224ff46d1432388960c8c0ec817718f22fe4807884b104218dc3dc8f6d161d0c8e4c2832283c71ccc2e381d90bca4004236803f130a260c637883303c517962e385bb18dd15d60ec906518f9031e5a380338066239c0634537908e212c3e387d525e100ce06381e10a7e2ab406381e10a8a14dc7bd84ff20422fe48378e2507020d0c0194537818e151429b8c7917f231f426b900f177621243e6904f0e8d14de06381e106d642142a2910f0b8e31f406381ed04220ddc8c982cd0e4e317225dc6dd0a1e17921f3c0bb0c9503e69408476818f031c53480c701f212ec55681ed04224f44557851b001e48fc2e38a770892229a063c4bb01f207b4108905d0fea405406393d107ce1fb4596836b251e14da1f3d3d109aa1ad4919800f0b8e02ec85a8147062e48fc1f393f105320a742ba82d31b0d031e4c180c712521e4a063d05d00de1fd480a836b018e4a3c353467d89f6141c39544bb81f231bc0f682110a364f4463884bb17e6403c5da884710961ad4919800f0f02208438285f70b8e16bc05d8b6b03764fc40a38c6b25b2112c95c8670897703e491f8bb485ef139c7f44281a7024834727403d819e002c01e816e81f319f407c8bbb05ee29a45dc8b2d0c2a1ca434f91d717162b4c14042f785ee1fb425d905d0fea405429b42f795a6313a07cc0f903da084433e875305ee18bc2e393a30fea1fe483f90150f9a413c6a74793955a304c5fc475381f24f443a9478f9aea4b0c0684753930a260c1b7806f09460b7c38ac5530c22083c84a40f98cfa0f2c0f6821101f22aa492487f5202a37c488d8aae81f319f438a80f91bcd15d607f923718ed0f9e59f923716e503e638a905d0fea405407c8c73223631ea07cc1ed042241743fa901507960f9c0c1836b1262171c07c91eb18ed03e685a905d0fea40548f58447029a052405d905d0ff62084400876d0a26261c4c582d3280e364406b80dd01b603640c6807103aa317c3a98b110a121e3c10183ad01f215d472a4715a0ba1fe482787cd07961c549e8874798f231d40378bf908f64d5c1f485af26ce2c3a38ac1ed04224174400876d0ff21e5456986e918f231d40378447030624c4a1085c7042e02ec8f782d312822c3a33ecc6f0cfa31ac6368aa727a231c438a8bf3119a1a7c7ae8b6a8e2b19f463587150e3919f65da8c6d03da08445b593d118e219f43a385c70896446c1b382d3109606643b585af0b6e36449b38b0a8e8f0b740ee837e87cf0f9c5b9461986c24a3a2ccc5270d6a48cc30c859c88a7114c2ed812f148907b67a381ed07ea0154635859903b20e0438ac2df16d516661fa80550b321c545b5459987ea0154553859918e207b46358c6d16d60b7c637911f0d3e23345f9871d86d60de22cccf4703da0fd402a8c6b223231ba251c71d24ad0c8e1b593f9114107b60f6906f03da0fd402a8b6a83db07b49c283f500aa07b42cc874706462fcc63681d918e2403c42487cd0f4a31c45f9817709461d367b68b0a89470d149ab84a310211d1e1fa80550e2b2ed43128c6e8b330fd402a81ed06db25f44bd939483db3d1c1fa805503da0c8e2dc8c6e83db0fd402a832303da31c2191c3f500aa0c8c2cc836d03da19f65538c6d07962fcc1a38e79201e21ec1b285af0b6e212434f8b0b04063b043c98091197116667a3836d07ea01545538c6d18e20f2c1b5890f161616dc1a48a3c86db3d1c191862507ea0154637432387ea01545da81ed83c245a2099c17b09d645ac370901b06461c1c7e38dfe818f060c1b686e927ba444ca10890f0a1601ce45f81d480ab08440398055026607b461880c700550a1e4b381fe843b1b8477840c7843a1c5c6d2862706e23fac617861f0a4e30b43ff87fb1042031c2e3844d102a3fb498b8fc70e5d031e1b88943127e075c89e80c703fd08766168c332246145414882870b8d07b61088055026630c488c8c330a2a30c45cd821d06ce1662099c055005607b402a8073042230c46168bd70b7204ca1d4c4f30e2a35640b983a90fc504ce4a1893f02ee30cc8078b9b109a40dc14885c70192075c80e90d7012a119c0ac8153227604ca148c5150fb10a1e30f80c9263e119c48d8c1f07ba0a1a0f6c055042230c40158bd70a2a07b46178807223230ca0f6d3f1173501560398055027705dc0ec836f0cfa21fc82491d50a161ba4371830505221d1a02ac21100e601540f681d9168e171c2dd898d13122dcc9ca8c7b18ee14545fd890302760e022ddc5150eaa1454639844d0a721fd480a882683db0844039805503b216ec78581ec8b772dcc16f84a583b20e020f6c51503da2fdc5b3836118922cfa0f6c515100e4b0c5b7405589d607b42dd80550b8e078c93b81d9200211b482b803f1065)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2a6d1caf7059e283a6c3c5851f4135ce36381d49ab3168c32a427384e6169c95b4d51808238f26a7c7a306791d0e25f85030e851be60ed86f89a433e141e0917e99ab162c14c8f528bd317a414f4c7d97b2086457a4c7b885a3de263ccaf505a230d21dac0af086e0ed497646f982ee1be22f8c5f1276117a62f480af1f9e0a2a513ca2715dd20b6057882c92f7146c60d44f788f219044bd84f698ef13940bb913498eb429439d40a98152074a639d05f1735029e23e80a6947b135c2db8a3c81ab10f406a4c71837e3d22637c6370c76308a636c3eb27ed31ae1b0873e98bf053c0194c5d88ae0eb47aa92451b3505a60b48032989f04fc9164c49a01e276c4244c1385a24ea25fdc37705ae1442108c3450421217622c885d25252b1e31d843f01ba2b1a5fcc0b3225d2fde05d8aee8e7f1bac39f416982ca05a25f9d0b909b645945554be38ca60a8a5dec20305b609d25ddc6d1108a41f49ab4bb9842e09ca5dbc1590aad0ac600380e7056221d205bc15305f202da5dac69f1a912e2e45f808f1ee9034606885231df52e0e05985af1a424c5224dc38f09352dce3048f390b964f1a5b7c38f0c811d1e31c874691bf172c23191e911bd1be637c90cc955744b45554b6d8faa45da2b8c6590ae12d2e0eb8b4a90fb09149d94035880200d2234c4692415190628c887c82b7137c0ad463f88b218fa31ec6410c7a1914003856c96d713a49fd4b4786e24f32178c4d705e1089e0f98226967f37943944b2d83a63f840764b118a3a136415382a1014a2b12587c6eb10b9029e0538ac4876f1bac1db485d89861b948cc46c190ba1e421cfc6c1073d2c2e896909695b71afc3944ad78c2611941f793f687671bac1d943ef87de487c1ca846502aa4f4a557c38b071a2f8a556c6bf25b12aae79c90969553039c97c4aa7812e410a3f8c6dd09c6143c3f849d19d4235240fb912c84831ae44e8415b82b609024e8cff313a129de9e28f3e94d30e3c9844a5789ba1ae4a0847938c761e4a4e8c6b902ba24ec46383c90e09082e26e86b902ba082c49d48c981ba431a21dc43b119242c224cc39d093126ae3708708931b11f49978f9a9193232429c498b8e2e43b24c4c433000d261e3708fe4930b119c9c5497b871e25ea4c1c711105525f6296910092f70f7420a49738d3e23aa34dc4590c7e1a6c989487b90f60c424b3c4e9249d250e0ac820d061d25068078ad69253086474241ed85b607b2493cc0304322c62473c06b10b1233667d92d11cd921ae370886a915b20f419e47eb809a1faa450c0c920e5014e9968045003a033a017c053005d22462d28f7684ff053c536426784ce09fa440ca0b004d1066117841908360e5c8d0487f888a18d47fe8d5090f7437c187483d899216ac9f7482b91560b2c4234827844609ca30ec1892225182e32290a6845f1874305408d8c2a080c16d8b3d16be425405288810ab6002c117808c8ebb05649ac463183be0a1a2a7c6310a9e1d72228c51f08a2458240ac69f113d20460f582868fb7146483887db10f91fb60739221207d1f8e37483711dd51f668bd860920f51dc632991db0ee11e4e06e93f484270a8410982a28f1f0a8497782a28ec3148494c4759843239da3a9d047169d1d367c887828e8f037422282c9021a19bc10b806b25fd1c0e28281cc8df313fc0e6464b89ce1c0a1e2c0e7078916d635a91b28aeb103407580268a6700cc08285b50aea30ac02a8a870a2a30bc618915317ae05c4369834717360d8c32585c708923cac44585330fea2bcc015806b20fe174416d82030eb1192e1b183470da605c428a84d7221a307c21d92a70a661fd43fc806b20fe1f341948217043200ac5798f5d05c2080c34f86f904e916d601985750b6a30aa2bac10500662b346184105820a00cc616453787be10f428d86370a5e446c3888536820b04140198c2e8437147c8664211843243149ab4105820a00cc2f2821b18661b442ba852121f2171c0ed916904220d9c422884b0faa24644e88c1e8aeb00cc10d8c33185615d402a421b8bca041486785e5020a00cc6158055088e134c92488010eda086c2e382d30176042c06b80dd183e05dc2698515128624fc85a802b028e2e6c3258bd712062d4c579464b8e2e0dc46d2869d0c95086e0bb805509a649243fc87cd0fea435438b803303ae086c5eb935715e6075c604421b86e236940e9862701ae039c8588c1e820b04140198c2d0bca086c53d80330b8e14849858c1f0d4f0b4c6b9421b9e8e0842082c033185e2a1c0828bd7068e1b4c0b88c2d1856145482e91d7120620a43fa869f15e62e6c0a3907f0056080c18a82f306c60c92082c033185e17940828521006630b48a98c331e8e084428d910f0b8e112c06a8c1f2236086c169884b03321dac2d78dab1e990356388852f01a904160198c2f150e17946158761006630ac02a8a8720ba1fdc01587c917361454616818306e204142e381eb05a602ec0e980d71b5d041638b8da50c4e0dc40c186e90d3a30b42238943127e1a9c60f810507be4da4579820305b20cfc8b691108d4f1c5c073864b8c92191c0ea8f39262643a2214c639088a03743368429021617dc8a645e5806630c22ddc5d90cc915d62898493888e07921b6c25515950c8e372833a853716dc9ae41ed8b9e080c95b41e39c6a0a6c6ba41a78406) (ReplayFast.packedGroup 6 0x449424387b50f1628e4169844d127a2c8c10182d705d63dcc31c8dc10fce26f4633478ba0ba1fec41090fd24661f642d785f70c121e2c43c887705ef413417b47b5970a41743fd882121fa48cc2d785f713ce1e2e1698dac890f4174400876d247e0dac0c1871d14720b342268b85121e2c8c038810d1b22035c62c8d6703a90b8e16e851513a2121c3c582e31382113414887f710021fec3c0876d10421f7454089031496298416b820305d63dcc31c8dc10f6a2a944dec2bf0582005c74c8e77015e4bb23eec2910ff62084226836b030629844878a4b0b6e1ee433886270c7217dc5528f510fba3d9a3c5d1230ffd121e4e882dd137a121c56082e3138243f4919844d052216bc2fb925a890f14543c586370d6a43f491985af0baa17dc7928f5b0c4a165c78d86690782209442d8f15206e00cc2438534937b48fc4de8ecb1581274616e800f1ea5259628a905d0ff2413c258844d10021db43fb878112ca00cc35f8525153a0b5c1018aad1ee6242c0a388750aaa157444690fb13a22faa54ecaed09b6276a4b2d05d0ff2413c3fb8f690f0247240a7889f0c82123c87d869f071e02cc8398bea91eb41743fc8dcb169123ce50288b7911a47244b2462d8a2a41743fc904f096222dc31688ef806618ce23e869d17e518b682e87f71ed21e040a7889f0c82123c87d869f071e02cc8398b04826341743fc83490b6e15ac8828964816b0dac0c184d5153a1cfc4f382d3089a23cc47781310c5a18e431980b50d7e40ec5b1854d96e21df205ac03302da02d42a6835906a6381a098c8f506d64fe409885f718ca42e45854c65806605b444f90210d3e44aa54ed05d0ff2413c28a89e709622272175c44d05d51f9e1019269028e206487d80b318b2187c96540b5a0ba1fdc3c085150a5611e40a7889f0d461a843e380b50fcd205640a803294fb27b40194965828e1df401947b5840649a40a390fb0f6a2a74059861f11a51e2e28a89bd12ca29f2175c2d31cc50b7616e82cd05d62aec647871d246e03fa175c2dd059a1c743c58f7705a60bac780478b859a1e2a62ac2d3137d0b8e16989c085bb31a455d8c8f00de3e2451984d50a2a3bc482e87f5202a0b748f58c8a85bb41743fa90150f5e1fdc28a852b06d6060c43682f30e220d9c84c835f0e7222ac25382bf0c4e31943e383e707ba4d8c62a412185ba0b8c0904c6980de3e247bb905d0fea1fe440087fb202a1db44108c691e0211346da890f05ae080c1b08e631ee63de46e08c0f05820afc66c8e771d3232447d88f2d062136d682e87f5202a3c0477f8aeb1b6a303a634d05d0ff2413c3fa90150a2a0dac634890f2236324451d84b116493e260ee82dd1c253de6226905d0ff62084400876d0fea405431b89df1b6a2bac16b82031cc536d682e844d0fea40544ef863710021db403891871b6a36445f880d71e8131a64988f7720ba3cb43fa9015223628ec7e1844d20ba20043b68b2500e2108c6da8d9118d2035c7a78c5a9eef2b0c76589be927b1134a098071181a36d43dc82c112793dce06b8ff11f55398e337866d0b5e17dc13d8e63054d3d9e1f3936515393d6e4d68965149d3d5e8518c129ea7077484483810fae0b8c090889d149e4af45a24f4d8c6e2f9a7a0cf4f17d13cb634f86b91e53227c0194f019406277c51d4eff8a2a3bfc82e87f5202a277c51d938316493bfe4df896515851916322860b038e42ca739c4e91ce50b1e06e82c69df703fc8e48c3c9de339c407f4ea9a4923aa2776c3eb2721099e133833c910305dc9e58880815305dc054916e9dd3297491b8b449d9f001c076806313f53b3631d931111550bd640389bc827b0bd409e49fba7f227ec19f4ecba2460a42754cea915053b161a490ba80e714140398da4860314e422383009d5b11f426e883c9d5740fc07184fb14ad3aa61488535136611048308a849d4b50147424e898d7213744d540e19eea009c07081eb1fc11e663cc883a84571ba40bb84e9262e05e441e822b0a06169c6d242458da60d8c1f4817108f60d1c03583290b5e085c1228afb04060b6413a44c5868a3c1a24cc4db09310f1607383c5098a074a740c6d7006539fe5cc80dd13d539d65c48ba1111a2992739c17b02b2023c0d64ad5879a2b52734cafb06862f7a733c6e106e538e60a78a649c57376c7158e389ca70b3c57e4e4b983a460c60c4e49983a403c5e948d5a4e223546a74e418b5e26aa71fc5f71f3138f64fc9357138d38ee96f8a709c472a2c1a380fe9c434c0c5d04e19830e3e241a18bdc9c2f403c53a4deb89ca2102637cc6f1bd5383636991569c0311149e04dff9f1226926ecc447140d31ee14c82ec967f178c7e846ed95ba16a402f89d70dd9245e273891693132a241a38bd88c971b7432549179ff2245a0bec17d279d0e2e1c5838d131121f63548b3e8fb3161c9f046038c361f62032c2610b0a01946c4429385263762033c367187501962d089d700ce01922ffc67718f5152e2ff854b0c051fa618e89e88af715ec3f4887c98f7166c63d406180ba01826fec041254537de357863c8e031bfc380914e817f13fc05f4df59f3a1afc7c24df189fa3e926f3c17703a937960f581d080cb019451046ed89ce1c2a17fc90b05fd06962f791be8027004c0d246978d2e1bb20d2c02110a2033a0cec1a5033a13226e4c59b0b46)) (q (ReplayFast.packedGroup 6 0x3c00182df0e2a0a7c947836106d60dbc5928c0f043218bc51d941311161dcc62d907f0c2e1a944058c90853f2b0c44b889906de128a0cbc611212900b60168003001e3d7414f800f000600b416f871d251e0d847ae86bf006611e49f887450e66145416093f10a623d7435f83cb0d5e1454295871116ce224c44a8a47059e065c54c927d11921fd455087b107ba1a6a0cbd18f21d61c6c6af402d8e8a000c00785150d020d841b588cf09aa2d9c278802d038e4b0a016c711005a274c57586d9189a2c0c79587f5202a45e439e88b7161100b626a802d076a01c414082cf11463d045f8402d940600b40b886d906861e9c3d2877b1092065c8bc84e70b9a01ac42c8a1c919f1a041b583610e8a000c0078a49137e20fc53f8711059e1b6496181c7189a2a6c22488c91546239446780330b9a412a472c7f5202a1cf445bc627214d22c65988d890d0920fe28a8755157d1d16317800e8d03000c947800e816b41743fc904f0fea41fc26a90f5016a20fa278cc0b146e0a04590402d93a6393c5014003801e000c01682cd05d24274278806f0f264f4414f89e70e5201c430988a316c500b6001800f005a13c4411889d0c5e0d244f3867f859e3b42278c06f27a22982016d09d0007000c016837506d6003c3a2806f0f2619fc9038e24805b000c1b7836b001e00b4278806f113a2d244788b85217a2d8462f44f186de2982016c00306d6003c278806f113a183482e83810fea05b483f802d1c9e2d12278c00306d6003c28a806f149e297431788a7189626b42248a528007003c278806f000643945c244f1801e0de434084f11dd11a0600783790e8a4fe4458806f0f26183491f9089053e23940b68729076a41d43408a4516c9228e79588a3024122c6174806f247e278a3a2c00f14ba13c633f806e89db2c8c6068a3904320b3c038888b23a6353462c84390886185c6338f4f23564b021dac63b230d0db605d844909a60f9c1b6810685eb22dc51c42eb85ca080c15092cb014a1a1c2e890e11d810b064d882f5138104c67b48781091e2fe432041218892364205ac1472535003e007836f000602d4487806e816b003c1b78003016a2aec58e88f501fe13b41b183431d4902d605a82d3001e0dbc001812109e20b5c05a813104060a443fa879b10021db43fd8821058213542268f731cc63cfc93481470c720bac37d8bf1216a3d02175c4d5016a13c4007836f05221fe482782d70e8a11340018c0b02e20d8c0c891c71b790b0622680ef18aa29fc1b182eb1ee636f43a3862705820afc5518e6f076a3a52098c36f05221fec41088010eda080c16b88f306de060c39f86e906760bec9fc820305ae03bc001889903f20bac2a986270c7242543148aa30b0e3e0c0748045116104863a280b5089a003c1b780030a2a23d409091630ff2413c09894131b962c82090c12114fd23d63ca800e91e70b4c2268e630c4e4e6c314871f01ae4ec49868dae8f2b0dbc3f1897705cd1d1605a844d001e0dbc00186dd1fce1d145808033119e1fdc7b487950dae1a7c461c4e721dd1e5644c8fde816b13c400780b506de243a0fcc56d208e4e6c2f785e3054102d600780b509e2230c479836f000614540fc8a371406240c4e941f9a0ba1fe43ca87cd06de000c3f1821713a607e451b48f38dba3cb481648c386de49aa37dd05d09aa1b4c8eb869f118509660b886fa83f315ac2db83490dfa051c34f831703f20b4412c44f1801e0dbc001806e816b003c1b78003016a24c44df40b5801e13c4479836f000614544df9211016913c61b78003137e1f8c1b7921109e123ce36e8fe502da4192477cb1b100e2c7a461c7f90f9a0d1c23d85af23b122de8078a00801f14c400742c785a60b1a1f7c65718dd0e361c683ee8c5b2144316445388a640420c0c38b030121de1c5922490170d1c70647e789ce261216ec37105b91f760ed8dea84bf097c6a84793913a0b9401543a98a5a0ea2214c2d308511e2e21f88c283f70c640fd43ef82b60fba316c15b15ad114e42884528c4b1b7c878407b83ae01ea289c3690f2510ee289843a890f26747c243a188020e8216ec18317e90a7e34f86bf1e5104c660584b115d501161068317008a0a7a090cabf1206292205aca5d113a240c527400f85ba02d4007848680af187c94a918e805b1ad4586852509ba12e448581f10b39003e82e87f9209e003c01680ff00ae48dc45b8c8c80af03fc82e87f70f0248cc3ec80570c4a48dc4d089a3146a315c50f80bb0261015e07f9237170100b6007923f06d6060c9fc802d121e1f7458f8c8d0f1628d2016cb81247e41743fa90150c59003e82e87f9209e1f343fa907f01de0774007908901fe48dc646847b07d23ccc446834706c604842b9802d1c1a2d6c02b478b934641743fc904f0f16215a3eed05d0fea40548f5905d0fea40543d78a310e220d9c84c873911561b3c3138c6306760bcc1af82af057e0f9c9b28c528f6b3ce495a8aaa8f17053c477462d86ce460c5be4487816a2af416e851513a2121c07f8a5b0a2a414c4538ab90c4a26d2243d23f0eaa2ae2171c345101502d616e82e313a202d2098c48f006502d682e87f9209e121c89280b5026223cc169896482630dac0c193f9121e18b409889d4816b121c89280b511e9121e82e87fb104220043b687f9209e1e543fb878109aa) (ReplayFast.packedGroup 6 0xd340018885001e07b405e8a8b0c2a0b8438a8f5d0d5e18f457f40bd801e0d3438b8003007a2a34269811d14ea07b428a8ea90ff21f349ab8a4104064d4416c8a83088e02f4543847d0d7e149484b85e901bf02cc9a09184817b000c0f6834d023a29d401e8a8d09a6145475487f90f9a4d5c520935115060b6410187f70f921fd4369852b02d614540f6844709ea444438990d50006221c44180af207e2a1431c8fb5118a037c25783a7027a02f42fb85f9054e0ea40598151103102f638984f509de100c05e8391075104f60a5813c82d701dc16583dd207e2a120afd0fb1c91003e0e7811d007a07b4001853106e6057c1808615001e07ac17391d50a661afc84b88eb0e321c6c0e8830527620d6a007c1cf03da000c01e811d02be0c0430a905d0fee1e041b9851504aa0b8429986bf0a4a425c475871b212a080c8c28147037602cc15185f103aa05ac0078828860341743fc904f06462f8462282b1a39222349a4853282bf00f40af41cf807a000c180834c823f24e487d8866823b04748a9811d03da047c30a8183007a000c298815f056207ac17385330d7e425c475870f039e0d84190896112c618ca190d05d0fea405428a8737076a1b3c94942e7a0ba1fdc7b487810fea14542958479113e053c24786410d3e02cc1c7907306420b9c60e42b1807a047408f815f03da18540c1800305620b8412a8533212e1c6c84a81f10c650ed65b38e4d0e710956170905d0fee3da43c087f90fea185428a852b08f2227c0a7848f0c821a7c059838f054e22841018321188a307457e83fd08020d248828d3708e6095476c4321a02a1c443d883f905530d9c725415f8006145454687551521047e01e80030a6204740c181ed0a2a14ac08f905d02be1fd43fb88eb0e5240543c0861f055207ac0e78ce5039a0d847c18e4b1c120d643d883210efa051c0dd90fb07ee28441abc1e514290c8682e87f70f0214cc190814f05cf43ec50a42a98a2a000c0f6811f02be1ca430f835705620b9c154435792c224dc4aa8493129d0b9e15881830c650aa60af87290d3a14cc190814f18822584622856b1e722bf42e1820305b2209a08fc515151a2a4454584d322463aa208ec34d007a000c180811d03da000c298881112be1ba40c18371267a0b8438a85d6823b000c01e834d06020dc4298942d22260a1c173871f0be207ac073811f023a30fc3278c270b4e11041548edc860341743fa90150263310c8f58c4681c330fc88d8c46807b07b4001803d01c204c4180435384061ad41a941318d6a4fc4098905f13fe051c1918be1217a2bf410183539d42242c34c8fc0864741743fa9015246e446c07f41318d6a4fc419081310d6a230a098d05d0ff2413c3fb8f6909aa04c45f0814f0c8205c485e8191071e41ac57e430181c200f435a81ed27e2000c28a8a8b06463aa42668301150d0c8e9f88a8b0d6a1fd43fd90151042385c548871716a235249198627150617dc22391670cd1038601e818301c21b8423e885b07723a22070c1ed27e225e40c186e124e20384001905d0ff620843fb8f690f021ad49f88321188230cc247864101660e3c8398c1d088e10041918fc315f90c8e16883b4864341743fa90150642446c61643218e2241743fb8f690f021fd480a85150a5611e424786410f8e02cc1c783f920e6446c60b40e1830607b4001851511122a2c548911b109a40dc75484cd0c662a1a01ec34d01c20c84001803c826320245eb403d807a1ae45ef92371932311a01ecbdf026200f2190c0e1069a000c4af8323188e1c4482e87f5202a1454295909906ce129c16ec73911561ec43138c2707ba4e42070c003069a03845ef9237188e30fc0f6851502621ae416e8a132706505457d42dda0ba1ae45ef9237188e1b743fa907f05ba306c190820305b22f6a190c4dd08fa2f7c1b1817112be256c26a8e6915f608641948321094e0d5c81890ff1d56309a16ec6b9207504c65ef81711862227c3db869f282a39a2070c183069a41743fb8f690f021fd480a84d503da000c28a85310a5630fc88d8c4706e21f8c0708c31113e053c246848f0d3e0d4c60d813103d63f0c16e4353986211e43f1837103061b84938840107f21ec42738fc30e1e0d4c4d5883d1b4a235c69241319ed214540a784d5091a0e3c016895f0dc249c423387e7045e04c21dac67109ce3902070c7e30dc2060c0708eac869b000c547432386e2261c580834c85f70bcc17142e597a6472460c415f8d3e1afc44f810481c343dc17c87e304420dc4370818324e225d474486b901c209840af8316853f2b9c2b58bdc83db000c015403da46e311a007ce191349000e007800305ca0bec10181ed0c5e2d7c59e871d014a015c01e41ed80060bec00782e510460c8c1da8ac3181e07b414f43b586460bec007800303da0ed4007800305f60c8c41f81ed83da1b7c20443b5a0ba1fd480a91eb246e302a191c36b001e4a3c17dc00f00060b94411806f0f7a1c741bc836105f60c8c5a486fb17090c8e172837906c21ef491b851516ce2d1217dca610a2a2d9c52e429f8df63242016c2fb0645000e007800305be00b414f93d10c5e18549f88f5d0e3a1a7c35f803311620ed428a814f0dae13b43f0875b23922bb442b8a04876b0b7c30a88b127e218bc52589c115822a0416782c184320d14736429f805a))) (q (q (ReplayFast.packedGroup 6 0x299482e87f5007a14c40f5851522422e7c00487551741002653288fd1746036c6ed8b6102c90016002905d0ff2413c001801b06de34bc0c4803d013a3f64004920906f20b7c44e9413164d00264f4800913e50276002905d0ff2413c001801b06de34bc9e8803d0a2a27d404e814d00de037c16b8ae281bf41745c981710ff2413c3e687f520fe2f3457192df0da6096410b880b069e0c9a04ec0031a62006e002811d0292135401e80030a2a073c00d80df013a054428a8b670c3205aa06fc0df2346179c40a40dfa0ba1fe482784d50a2a07440b588f70c2a2d8440a8728813b41743fc904f179e2e548e480de80371454001800509aa047401e816b003641743fa90150ff2413c0e7819105ae145482e87f5202a1fe482781910f9a41fc04e8bcf172a0d8c12c8217101506460a689410321006e0a485150006001426a811d007a05ac0e7801b05ae179c1c08379006605940e3814f1bc6369c16980fb1796229c07f401b8a2a13540e7905d0ff2413c00d81d189aa39c4a098ae481bf00cc26d80de839f27dc73889e882d72c9c7388b36823b0dac08e9209000600140a4816b023a060c1b581cf0c2a0b7c3948f510d3e1e3c0ea889f0be202bc53e41cf966e41743fa901523d62cca08ec11d000a05240b5818306d600f400181cf0e7e4fe482e87f70f02135428a809d17962474169844d166e0b5c0e881bb216a02cc5d785270c3e234c1518207015e44b420e8d49071e062c0198491243d074648e8147029e00cc29284db243e42e45d7912d0176228c05382b8839f0474002814902d641743fc904f0006145404e819197962f3c2588ae4813b41743fa9015223602720b5d38d0066485444f41519ce22e420a6d41301fe12c45c84149800605245e88003000a41743fa90150f5e135428a8e710e220d9c5c9806f16ce1ce41b5818305be2f344368ed505e60abc1af4149823a000c5e48005000615fc5e8411d800a41743fa9015007a000c4fb911b13e102f64eb8704816b3ab419f4005800602d40028033007a000c4d780bd14e6298c38885150a56403c73888a7109a127422684490fca29b45338a4d07ba14a205ec00314e6145405e875514dd02f6001800500664e3453840058006001453180b5099a494a002c003016a000c539836b00062934002928f14d900f605e800314ca41743fc904f007a2e8408e8b891cea475c8e481470d3e2e6c26d903d0a4a2e8a01ec0bd0006299401e813d97461b744bc80db13162e245cd90bd15b2227c34f8fc0817b00f405e942f101d02f609e811d0006077401e836f23aa0bf405e905d0fee34bc9e88bb30a2a14ac5e68bad1c760f7c70a8e1d19b60d743e3413d800600f442f93d11792077401e836f078a000c08e8d2f27a22f345d98e3b0882119c70f411d8006187401e40b5a7a229c201ec13d0006047405a8ba520ba1fd480a803d0e220d9c455873900562e643138d3e827b04740018ba2816b02d408ec62f0079037e29289da81b7051c0a78c72807b000c01e80db173e44945d240db807a02d60018a64807b000c05a80bd01b600f407f40db817a000c0ee91250fae2cda05ec00303ba1f5c52640b583ba422204ed05d0fea40548f58bc680db0da45ae403da46e2f2a00dc0ff224a2e52007c02709062fba001c11d007a07b4001800f017a41743fc904f003601b405a82b10e2e41743fb87c909aa25544ab8a11013a14cc35f909722aa35242fb8c3d1832113485a80bb028e126c20340b58e2e13544fc809d0a661afc6a4854d17a5027682e87f9209e1fdc3c0889f029e1a7c87d8d4905c901b6007801b017a41743fc904f023a00f40f6800300da027429980b52692223205ac1ed001e006c01e8003023a02f4036809d0a661afc7ae87171a92425c292847d09aa2f4c07f844701be02d49a4829e813b1c5c82e87f9209e1fdc7b487c90f02145444f814f0c82123c8e4869f016635245e983fd07f23d7477d829f04060b6499591110c12053c14f8097051600540b7406d801e006c38b80bd09aa047401e81ed000625544ab806d08fa1afc2929155212e352461e8c19088e037c04e80b584060b642f4409d97ba2be4104877c80db2f740b8905d0ff2413c26a8533113e053c34f90bd03222be403592d904060b6479b816e803702f482e87f9209e1f343fa907f023a00f40f680030a62036c299813d03d6310c0368bdf02e22234369834723ae11ec1f481470d3e16bc035801b016a2bea036d05d0ff2413c3e687f50a6214ac672895912ba2f7c5098c3f111a475c23d83e905e211342d88147029205340db869f00da38c46ba8339093211dc0678421013a1dba09ec03d0006047405e905d0ff2413c3e687f520fe07b4621824517bd006e5de8203042e006c18a40dba0ba1fe4827814f17be223462140bd801e00f40f68003151a134c1a68717017a26cc06d86bf1a92153454140db800600f45468531017a1ffc3fc87cd03d60d3408e8a750da6134c442800f03da04f406d8f5d0c1a38d434f86af0dea44dc31e85711c6d036e01e8533000602f44d98a8d09a614540f6811d001e0d343ff87f702a242d40a58781017220043b68a75110e220c545890301b30b4c1f3812101b603643a7807482a316e4541413d800602f44d9853103d60d340f685f70c2a187c5458a8301760b4c0f18e12817b) (ReplayFast.packedGroup 6 0x6760bb83710dd250b47f6833f117e075427f81b50c4e1c5c3378669059a00ac2fb872f0612345200dc00900362e840ce800901b6006c5088c3d05221fdc3c0802b089a000c0f6814702ba43ec0f141ed800613a40ce800901b6006c4ab895502ee2d4c0e781ed097e2f7461e8a1115f20b5417792d10eb107b60018009003625544ab819d039e05dc5a9800900362f7461e80db14222be416a800309d20a443fa879b089a05dc1778363043233fc0f6844f184a03749f941ed800613a40bb853127d611da0e7c4e902ee0dc4374942d067e05e40e741e3985e310c60c812d0e2e2ed20cec00901b6006c5088c3d05221fd480a911b1889006e06d819d003507462218c22833b07440ce86dd000613ac00489cb1cd60bbc4f58b9f17122b64169875883a3000c0bb86dd09d60024757820b03a2051c6188c3f14261334798880d089a1fec34f881903162084a0a870915f616bc16a866f03bb19c42ec83a083a3000c0bb8eaf0dba082c00488c716a601ac6188afb187e284c79882d5089a20043b68d91021a306c06b8f4f0846309a0e7c177262e2e2c0d6419d833a00244bc8ba2833b000c275927702ee48d41b880090fc63fb4016822b1f8e0c1ca0a89ab00560bbc2e485bf03f1006e06d801b033906c65d28e71171106be34f838f016641cc5cb419d801227ac5cf8ecb1749057e88d8ba4827700245d1401b81b6006c09d41518012000c0a880a9109a40dc798937521f60152054c15f015105463bf8781202a1fdc05493a31c91006e0018151003600241b9819d028e067c01583530d6a418c275817705de06bc475872903aa3e0c15541af8e1217ec25f84c3071e4b441ec823f0872062c57941ab83ee43ca0cec6b5000613ac0bb88c724f60c5c189936f0c4a06ac1df83cd1af2067491986db0baa10c4a0441ab800605dc27586b506264dbc31288c7011e01ac18b927b00120dcc28a870909861b6c18280251e7e035c015820f1e7244b43978d4902520f4421c85390fea200480a876d01524514724413b81b605440018009027609040b5c51517be0774618415180063be40a840c7818e0a9a0a8c003049600240bb821d222e2ff434f85bf05de05444638147101a30c20a8c70115ba33d468f8d0704762bea09bc515037600ac05990fb1c9201547b290728153285480789f88037000c0bb8009036205dc811813709d6006c40b8373029a0474275891f124202a209dc009188d04de2758177035e1b8410e91171f8e099a06fc0250712216c0b34009801204ec00140098006076406f92c3035614540048755166d0026001800901be06ac09b8bcf0006002406f816b0356073c09b851513e605444898b91099a229c01984490c5a2eaa0e7c0030012037c0d581370a2a2f345c9880717a104de0ec8177026e386c961828506aa38220d5c00303b2037c0bb8b6900661334004851503560e0471292c306f61e4c1b081cf068a2d9c5a441cf970a39c45a241ab83b250942a4416b81be0ba40e740df8006286406f411d9c4a386c18e8e0281bf05ac06f80ef0012000c0ec8177274a2a5c08e82ed03de38947018ce70486078c719411d8012145400180df02d607649d28a9700d6047407f87d111dd05ae001817703b20024275814d08da01ac80080df01de05ac0bf811d01fe1f44570411d800607640bb8291089a0b4c400811d240505fe1768e251c0609b46fc823503dd05ae0bb81d909d605342369001028e2da400d803d00663cc440688010d3e1db4485816b01fe4c8458e416b83e211b40359001007e076422682d3021a035c43a80831101047606b8dfb056e0aec3b88e0481bf000c0ec81771eda05ac001800902fe036c08e89c301be07640bb81d1152e023c27481ab276a078c0f68dfd19aa1ca20f6c00303b2091a0f1c4a113762daa0b5c003001205fc06d811d03b205dc0d784cb138627c40b589e883a3000c0bf80db138627c40ec82d11c2505ae0b589f7177627ca0e7c4a5000505fe08e80db0a2a000c00480df03b205dc5b48033039e07440bf8a3501fe07762668e7082ff07640bb8f6d03b22a5c0f681ef02fe28145d38a3882ff13340bf81d902ee08241b081e3108e3da4041808f09d233140a3815303ba27844b981cc841305dc8ea81d300b633140a381a302b2077488d41ed952e07641bb836103da27545028a3905a20b020f6c4cd02fe05dc041808f09d233140a3815303c6211c42681dd1ed240dc0e689e12492142c0da869f1a9221a401341e385ea238c42241dd81ae27942668847109a3da481b848d0a6a49241c7843903ba15d41d692e507a107763af8a1683a3000c0bb81d91eda036c00181d905da0e020e7d3a5000506461868ea282ff21e4430836510f221c44308873177621520b5c36713ed0536595870325a105260fb855903e215a43618310827b15740bf890a823b0024001900103b213ac23680df007a40d40bb8ce71c4a189486d8e1b24fe1fa470140df81be036c4fa40df81b6000c00481d902ee2da40198f310fea40547808a328037120400d40dba22a000a04ec0af0a1900f61c08fe924661ad436d8cd51215006e27586ab0db650da004cf0b000500160ec8177176d000e0018005007a006c29881eb00123884712400980120014001813d14c9006e0028531007a07ac1438009800600145d280050006)) (q (ReplayFast.packedGroup 6 0x24001801b003a23f40ae927a803b006c00184e9000200240bb801d00b2149499f8ba12172149423e85cd20be1acc31280df159e449a02cc13b003b006c06c80db00020024001817720c605745a9921f18861734744820b0d7224ec46386db09320c4c1e18305066600740678c1b017611246c58d971af6090c57d401b800613a400080090a2a006c4aa893f0b9a247c2668e712056258200dc0010012006c02c810d17462e844809026821b14545cd84cd0361016600d80d901b6000400480030a2a01643078957185e2f742668e71188a446438b8c1900564bdc0468f5d09f62be434d82cf1192309202cc01b000200240018177021a0164621410d801205ac623401b80020024001801b23862e8200dc003001200040bb801b00b2454c621401b8006002400d80010a2a14ac08690af185e311423c8f310e221fd480a87b107ba3114388836717ce4fa41da410d8012000428a852b1862311c23c8f310e221fd41b3901505b9036606d8009000603649ba89ea81b3036c0048a1110ca00040018515099a04344fc8e7113d6036450a410d8002470c00140e181b612140049375000503664338835142100b61b8802d04060b6c39f871503f102e65ef9053188d02a606d8009142501d67f091cd03a5016691a883480373bbc4ab4001801200045cf85150036134c00180090dde036c05480590a6a1fe43e687f70f0201d4000817713d62e24369935700562b6404c80b9172e42d40a38f6e817323f4274921f072a40ec0ad814702aa1a7c5d181bb0dea187c5c140a980ea036c000801b09a61bbc0048003030e04144f582910fee1fe440088ff11f62e243c087cd0eda4d5c05c80a901b22e5a054c0030002006c37781050012036c03a89eb05221fe43e684d317124d5c56c80990fee3da428a81b103122e8c01584e902ee06b40a38bb513c101d606d80010036134c37780090006145403a810500b214d43fa901501524c5c0a389eb216a2e5c88d903b174a3f1c87b40a98152145400d84d30006002437780db00ea041402c85350ff620843fc87cd000227ac56c8b970b6e1ee485a86271746051ca169331092d02a628a801b09a6000c00486ef01b601d408280590a6a1fec41084e902ee11f48b28001072a40ec7e98f8f13d62b645cc86390f71016622681ed243e056c0aa805880eb000400d84d30012000c28a80750522113401587f50fee1fec5d18781104202a431387b915b24c5c0a390b5037604b40d7818a81534054a16815e80eb036c000803b801227aa000c01b09a61bbc004800302ee036c0008a0f0ffe1fd43fb90150f023da40158c3f20c6041403a8147007603fc8298c410e2e02a45a98af6815330fc01587ff0ff21f343fb87c912a225342698acb226e15cc2d9869f0d4212246a48c1701763cbc39a83e10e6101d628a90b5101a06ec2468c170d3e02cc678403b92a6253c0e791eb1881000606d800309d2006c26986ef001205dc0c385150a6200ec831810500ea051c070823101321ffc40687f50fee1fec015869f0d421a8c86a90150f023da441082031d4206ac0dd848d01660e141c7907303da047c82a85af021a242c9b780a90dc645441de84c91ac20e9400090b501fa3044338866f0c560e82000c863140e282400088c50c56153a086c69d16e61ca2070c00300ea054c0ac814700361bbc01d9063020a036c26980090a2a043402c80e10a6a3fbc71e410d89a60a4422690b5101a20640c5802b0ff61a7c059838f104241cc5778a270b6e078a070c00300ea054c0ac801b0dde00ec06d84d3001214544e385b700b214d43fd8821033a0d5a02cc865088207b402c8a0901d63d3a06cd0b50296036203ac075000605dc5a9801b0dde00ec831810501b613a426980091ede01ac3ff87f70ff220047b487cd0eda38f401580e10b5e16dc573905315fa077438b844d1a921a7c245838f1f1e2bc416980dd02190386004801b09a6036c001817716a601d43ff87f90f9a38f401587fb104220043b687f71ed23dbc03586ef0076418c08280e10e2e04dc34f8d4902e607761078aee82e71ffc400876d0ff21f34269935705aa04845e94137889a134c24586f50da62b9c3dc82d503ba043a070c7ff0ff21f343fb8f690f021fd480a86ef020a134c93a86f50d3e0c5c09b8729053a12244c08d9480eb000c0bb8b5301b6006c37780090a2a02dc739817924f6016403a85b71152073c0f28afc80eb000c004801b0dde036c05b8e7302f249ec02c84e90ffe1fec41088010eda1fe43e6931900d605dc5a9803b09a6067403a802b01c205cc01382090d3e1bd43688c1d041f0b4c0904209862e1ca414a829d0bee19d41f7866882e722a449c82d5024103868c7861f0a061c6c394916526263f4c1c48f8f000d01d6004851506ad016621c844d088207b42358a09004e03a47a7403b81b6006c26986ef0012000c0bb81870a2a14ac070823101322d4c3d981470ffe041401587f70ff2284c23c880d04061e047b490b50d4602e4246839300761eec3df8e551a961eb43b186f10696016403a81730f89038606d801b09a61bbc004800301c2051c0ae810514262bec148844d05aa16dc40c818b0ff620840f1c1dd0f71038600d80e103c507b62268dd883c7002428a8afb12062f7a070c003003600243ff87f5202a49ec4af81cf01c1) (q (ReplayFast.packedGroup 6 0x3c1c9118f08833b2ac408e8a7881c30384004801903b228b455a8c8121361e54600414ba3b64d92070c2df10450066844801881530d2451e401980e603840ce8019140601c40dd8e250692302a00cc19d0152038400c81b1035e052a0cec01914fe02a407092c3003206bc0ce8aba835f3dec27181ae833b067455f41bb883e138c7128ce71a864b4470183cd048638ca0cecac3023b0d1410c89df06d22cd45c788488153038400c8b5900660474054814f140601c46ed8d431e6e432a08eca7f1c4a0d145388abf09c646cc735811d06120672070c0e102bd00761b48637003903860708019000238941a18ab4836308640fd4199956a336452a8c8881c3000460040a98686389200cc073003202a450d80a90032107c7bd84f909d64b4463b87dd01c20f3413840e189d61c1c56a8704815300640cc92c300022f0c07080a919ae406c370817b09d620f44568b6b060e08ca0ccc019000230049618c8117864eec64486d91332265c31b836920020564388873d10961e8460980d727ce220200cd08900e6066460581b1033205dc272854525ce00641b092c3192228dc64586d90e2218dc39e884b0f424fd406b86f8833306c427292c302ee1514973801906c205340dd80ff0b6e0b446078a030332112c8b48be883770d1492e401982ee25fc9f693991fc213fc00c919301d906c60af8001180200046428345000206c4516836f059e08645e181cb0066322426784e9166a233416f8c8083630d14000811f0432089c74241af89f24c8a0cece031bf208d471241979fba43820c5c503225a16945f741798c123ce4826939282e7154c103819682d71e94108412184320b44090415f80022c5a0adc0011785054623e84dd0a4a1acc82f8b0d09721ca4916934d1e7204fc312414b9476280c51b89bf1cf216dc51981e10a7d04ee0b88d1a826f007c00881f103ea102c0678617054104860908e7682630da44e4412d8f3247ba090c7f316622cac74c8ee5057e370208fc363180104360f7837c81cb138477b40e1859e0b4451440df958a3712051c0a3131902d637080b481b708c41a2821928023a2a012cef90d6a26a436d890b0dbe3fcc0d58313118e0c146bc80252811036635a90fd24660c5c1c0826b18f503462ea80b99fb60a8202cc45900b102a605483751fed02a60bd86e110d60cfc0548fc7043902a60bd86ed118d02361a2867e80e707bc1c04059a0321734345405586c20dea01dc5b7098900be30482f6805b4d9429385db07d6184c32183970d36462200ecf5713bd006e0bb81d701c9000e27585cd10b2023c041802701d20fcc8dc4001801200b447e802d003a006c2698001001200ac5d1852500064bdc28a81b080070074004801b005a000c00080db0dde00bc01d8ba3217214943ff87f70f921e0423e84e902ee14548b29153172e02ec22490fb045a051c42e849514d22e6201dc0db005a00ea017c4e90c5a1194291839520760e3420b84a90a520342016c01d0006057490f817716a6418c00d84d30002002401687ff0fee1fe440087c90f9a1db401780b918362f7c57d913706da1a7c06b89070c160e3ca0b8c26805f000c0bb801d02ba2d4c23e84e9005e1ba441e87e2805f006c3ff87f5202a007400190630dde0024098402d81c2007600d84d30012145400e81f703e224fc3ff87f711fa3da443d401d8036134c06d80010012000c0bb801d005a00bc4f587ff174604343fb87f917362e5c5c487810f9a02ec87d86d30056051c30a8cc50e52191434f8b991cfe44dc37a843b0ae23cf2017c02d003a00040048ba322320432016c01d003600245d191530ffe1fd43a88ba4803b006c26980db000200240018187003a016403987ff0ff220043e6876d0056185402a802d0e2e4bdc7ae860d011a13ec34f86af100618f4003917b0d9e41ec37b86f50bea16bc34282cd051e0a3405480bb02420f9c6bb8257005d02a65e9913715dd00b600d87ff0fea405400184e901b60004004817702a239240a38b53017649d43ff88010eda1fe43e687f5202a134c28a80d920a62bf4167802d1596048461485af11cd015600480730a2a006c3ff87f70f0200ac7b48059003a134c000800302ee0fd402a80a9016606ec0a38b53223249d428a87ff00561fe43e687f5202a03648298afd2232214423284d3226e1a7c01690091a9230a41cb8a4481b342645f040a988ca18548648df1071e462c6a4407380b2007400d84d301b6000400480030a2a27e43ff8e710ff228543e6871700563d74046869f226e271a02cc01d0036134c377800309d2036c000800902ee145405b8e7322a601643ff87f50fee200480a87811ed21db40158073015202ec22490fb028e2d4c98c817900d6364408380d7045a3dd41b08b671ca502a61548c1c80e714541fa846510a20154039801502f24d549e9407390a2185459d846510a23ebc48d4059a2a61d5450a401d8036134c0008009000605dc05487ff0fea1fdc3fc88010f3641fc3c087c90f9a1db4015801d18622f7c05c8059183643ec0a38b5315f644dc1b6848901ae505c3058c2680b3185c02c8afb0ba2080c16d82730d0d01669af8c2706c6086416780dd05860b8a016c443059e0374a03401d8012006c3ff802b0fea4054377800309d200040bb895f02621ba41b887e3005a20f428180728037) (ReplayFast.packedGroup 6 0x4fe400c8183000a07649508d1f02d2149458685df09b642e48b280b9a25a48ba014c03d0012028c1b593f900324a3c0c1800503b22b4c55b888f15624ac431b836714d61a7401482d70e7e080c7698f39017100a600c8ad303b22adc1b3836b251e2ac49fc80bd0536165c2228a9f07d63d3c9b28029117e0be419b40a380322b4c51786d106d64a3c514800510de07644dc93f9030627bc34e911b108e21247b487cd011a00ec4e682d70e7e015e10187b50089015626f8f9d247a4a8c834403d800a078402b803d00122ffa01ec057007a04b4086801927a2036436880092132211c7b480550c2a1ca434f86d700661afc5c640558da2426442588210f421dac4e780ff02be015431b8ae905ae2e341018e630e8e112c5f68be50c3e028a096c00113f904360008a7881b3002460140a9a082242a046c69f0d7e3a0202bc00503c202340b98019015203640048c8700ae1854394869f201e2f0442386bf1ed23a0202bcc8718fe277c16986371092212c3d2876b1042393c58a82d71782080c02b8e630896314206cc001145502a6002808d02e600641a380d900120434002812d01520d1c8f88375108504b61a38c8305a6426c76882d71631043616f8615251e3b4439481c70d3e373407b918c81b302340b98009145e0da452a8cd913dd023601e808d01a30024559408d807a01cc0b9801901b2034416f8615011a00245218a6b04064b2c59e80a50ca60baa06cc0050032195c0048ab72562067488d8637017a212c53582d70ed6208410180570b2e398a068c009156101ce00489b8807b0764002c37b06d6006400283812006002401e82d700e603444f78b8d036229aa068c01921120e0496186b5246603640d581910c361824047c90b0aba159c48b403d8032001409984eb07020b5c9618177200211b40a6803d02fd015604785b70462300c55b8927025a11ea01dc4d71d89003e11887650075001600480192586003c0028b3918fd0016007801927a200240b792c3000a03444ca8c871566264c02a863706d60ddc0868bc106ce0b5c0388e271a8222947d088e11066083412340d19672006202acc8715662ffc31b82d313be21243d28e4f03de2c547088bc1040609cc2cd80d0800b003c00c800902de497c0bb899513262f0400280551eda2c5202ad3d1190e2ffc88d884b10420b4c31b801d01ae07347a88d670bee3144225866c801f422402a800f00324f4400492c3167203fc6418ab101530da405a8bbe80ab003c00c800902de4b0c92f8991131e01541b5800517f501569e892c324be320c368909910961e8442487a50f9a0d9c07f8bbf20c600cc2678073131e26440bb82e30a2644dc1798c610d3e4f9c189894316ad003e844800e8053223c1b3829b087211142cb8a9f0c3e246c0659246801f00640148055258600240078029011e01ca051cf4f02960a82047c0a9033900a6007801927a200240b78b39156e028c601400f80324f4400492c324be003c1b593f906ee043416b85b70a2200142af856513364ba40148694801f0064961816f00124f4492f81a700e605dc08e892d12560d9c14d844508964e9427493e717da2f940479365075a10346a9937d001d069e92f93d118064c74267807305a616dc1a29357043220dc3cb825b00d64e92002c18306d63f840e991d5000a40820ccc44f18d9001676780050ae905be00c8b390012066400c92c3145621bc514863706ce460c424884b0f9a1e84410816f06d6060c810837f021a074c16685b701ae19ac16485f7042e44ac4fd869f0dfa26e20b7c199001228ac1b3918310921e943e689ef258628a44fe821103de27341018c09137239e440585af1771015602a816e833305cc00c8009167228ba0b9d3d1003105be2558439053601ca0adc369158d04f61298d628147426c1a382d303de382a00cc01901462ff4051801902b6080c16b85d3035e4ada051c15b00320b5c0cc813d0376243c051911d02e6080c0d38f4724864afc0f140a3803204f40ad890f0376066410182d7014607740d3413d8332056c0b7911d027905be0ad8199027a06640b7815a837706ec0ccc19900320b5c38e41998032056c0f3890f06c200041b78c850332300205ac7110169079e00c82d70949056e00c82d702b607841c041e5905a0a2a0f1cfd505162dfa0eec01905ae080c95f90951e8e4a7a022c20305ae0c5c0708fd519724cb402292c52595069e18b831119720cc4197832d007e45d20b7c01905ae028e1018f47014504f600c8203027a0b5c1c081e7256e109479b816f007e17447a3801904060b5c0d392ab253e242a06fc6dd0811028e28e84d90146003406f41cf8b824e22051c51d1622028c6e241cb810a0ec20ddc01905ae079c1c0415f85a603fa08fc2d3177d038618b8143062102d66d4917c803300640f080b502bd02f60ec8009148502d600c81e101c2047c1b581830dc20cfc43680090032076405a8033145a06ec0a780710dda34f479b8fc7017906ee00481d91569047e004801903b206ec08f82df145a2ad460082cf06863b4208fc00903b2322455a8c01023e320472787a91e9906ee004801903b20dbca028c01156a047c1a18928835f1b7c273938681c3002464280e1001200640ec8a2d19122ad41a484d705020b3c600836b035e0b7c1b38ec6835f322464085b70c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b32123ca0b004d09160fc8708848316841f1401b8bde01ba003c007003500be003802e8027001c00940b9800e02e211fc007083105e600381788317001c0c54235800e4f7a119c007248d00b6003802c8007001c0014231800e2352117c0071a9d08b60038bee8457001c6b94229800e1d4a113c007161d08760038aaa841f001c46f420b800e08ba104c00714ad07ee003860283f3001c82641ef800e297a0f3c0071529078e003859480f7001c03d41e1800e47ea0eec00722a90766003931283a7001c36341c9800e42aa0ddc007144506c60038a1e835f001c6af41a7800e467a0cec0070c09066600392d28323001c948417f800e1de2060c007018105ee00387a282e7001c74d416f800e3a4a0b6c0070c4505a6003922882bf001c2e5415b800e472a0abc007225905460038156829b001c83d414b800e411a09bc0071ee904ce00386068263001c79c406f800e15b2013c007004d00160378005187104b62758708824333f48a58cce823f0f94714410f807e4d6a086c6dd1ccd041e39481018c2a002207dc6e903e607dc1b88183068103e66b3800881e700cc47e40db8066251a06cc2a10011034636c815a817b00cc5cf40b589fa4782051c00703ea1f0204fc0331739009600387290fb21484271859c800f001c019895e800f00cc0038025011f1484985408da3b600aa019c005001100ae1518008804b00044a5400f854a00268378009001e000446c802500de0e240978a1e804b41bc0008b2f11b2003c004802b00de04bc91990fd0d6a0e8c012816d070234b43f58ef2804b43f41c484eb004a1664568400fa0de0004597802b001e39440048033247e01ba019c00f006600ac000906f00122364037923321fa1ad4a12838110fa38ac3ec88171de5003e004885b00dd0026000800920de2cba004d06f001200045bb400980de002483780011682003c52c802b27a22dec1b480b4801f41bc004800f00022d02007d06f001200040078a190055003e007803320c601ba007c89d099e01bc0468b75001e4d5c4658b7a811b2274037808d01b62dea046c89d00de1834267900f06ca21243e687a5226e1a7c17d832a801341bc0158f0b005600245bb9089011a05b200dc1d70036072489e408d80022cbc23e84db011a060c8b2800111b2237403790b9225a41d2046c0010056076452c8b4100de136c4ff852518922dea019c033005501ce000894680b33e443f7405780022e7201ec03d01e603ec6c5403d9b8e04046b2402989be11f40bd9164800b24c400240219ed21e0424793470c8100661ca8467154d004e29292f4800b00140f080190052001401086e100260b5c1ba923f03060cfc19d88af09ce20f2017c5030b3e44b2010c0190052004c01086b5246606ac30d86090532023a010c00500260dd416b8173005206bc114807306ce3a340008ade802700640028379038e00bc30a803d0042004c5f18aae807b0064014800502e60de40e3802f026e027c21c803d03b24fc40a8803300e602349f8861506f20d8480c80590b9a1b3c2e286850bde189c59e82a30e763e14059884b109a30143b5903700d6015a04fc6150e524fc4344838b19d21a346b585cf0bde1e3a046c6150d49015e0838f3101ba2ec2017c00502e600640148379038e21d404f8057011a48cc30d802e811b006404f8057000a05cc0148379038e21d4051808d0c361824392904d2059023605184fb09f20064014803d02e60de400281d902a201cc0198165013e071c0e283610e521a7c05e80d109ce11dc07c862522a2189c7ed810d0d9e1bfc1518f850e764154059884b109a01ac04640bd8b2e00242b78ba881470064014817306f2001404f8057038e028c30d860910ea02f40d78ff881a33b746f682d304fd02f643a84e70b39028e43a87290e5a1ac40d7912c813f00140b9801900520de40e388750c3e463c394871b0e321ac484a81f1035e15b2046c76b206e043c798811e80e700045e24057803e0044067840a808b0b4c6f1403d800a078400c8029007a48fc02b403d803200a4022803d27e2015e00489ee808b00140ec8073025a00649e882d706ea002409883ab139900f600281d900324f440148379038e21d401e86b310b6149426e8151035604bc2ce403d803200a4096800503b2000451489ef0d6a011409089cc805300140f0800503b200a4068803d06d64fe400c928f03062b4c0048c87132a31fc31b8bc106ce446c4238f69011a1ca478892d3167e0cfa014c009007a0dac9fc8019251e060c00281d915a600a404f899119060d9c388917d108e3da405182d70e7e2efc34e808d00ad028e58983491df9027e014803d0012028c1b593f90032060c00281d915a602f434e809f0e7e0b4c94782d70406043406c863706ce3b4a086cfdb0c9a182415040d984060b5c4cd8f39259642540598553155600cc022848f1ec2023204fc0bd005200f400c836b251e2b4c06c809f06ce446c5ae8847114a3da47d0808d1e1a1bcc78940d9803200f41b5928f001200a4051818315a62c6403883490b6e357468f8f0724ca0f3c8b240bd805200f400480a306d64fe400c928f030600140ec8ad3017a0b5c39f8bc501b21494169890d0c6e0d9c76986511aa622947ed84db1e7244b41518199014d03660198165029e047c1b38de0817b00a401e800906d6) (ReplayFast.packedGroup 6 0x10042be80348037081c07b830900d2006c67b803903e222d41aa80c1855a330a01cc20701ee0c2400d8cf712da01e200dc06912da03dc2c780d3195e329c00d8295196d006e6588039040e120425e84b50aee080c06083d11966006c1fd8cbb0726104c2fe40c180660f3465a866304a62bdc23780a180022bd2034c20712da14142818501098213e47b7806901a632bc653831b04a206340198203148101a610380f7061233dc4b6806900f30d546564069840e33dc1068203006603dc18484c11ede12d425e83d307ae163c0f88483097e0a7410a806900f20284190822f1246030408ac3551a110306128833b15ee1ad416a4079840e33dc14e82030a0613e43968ca5006612f425f84c1096a0ab41bd807880d3080c01981f1090612f426080c1022a049c03485a107c6325c66e86b506f503de09080f71a0a081c101803319a2130411e8ca31ede3474128818d148108f609080f7070a034c67b8d0503e222d41c04121852e0e1207bc38501ee04841c440f7870a034c67b8047040e07c428184f901ee00cc14e82030e5e0ab411e8cc685ab284c16a8afa847b120c45a8321193e08f467740f7870a034c67b8047040e07c428184f900660a74101838d0e5e12241af80f7116a249207bc483192a284c07b8cc10642333411ec23d15f50d7e24184bd096a0e2c1e9812706bd034e01880d2871b0e141c4c50309f20a743978388871701fc0604389806611f46184385806611f41c28389186213e4281872a871325b465384891961046e2828501090601fc08d80b1004d081e476820706f10e1666881b71979085633b85bd1c89081e01982150a0613e41c48207070a1cb49cf4389842a4bbc1c2c50309f21cbc5d14381855a33221bfcd3506eb094c57d403186ea00cc231850109f200c420e829105c10df666781b719550de64b68cbe80630fd40f88483098208d41bc80831ede00cc1498cf7052e0a74281847d090612f425f84c109f212d492c830d060e080c397837d00623c1464f837b1a2d00c62bb803086fb340c68c8ca106f7094457d403185d6204c7ca839300620d5464e437980660dd4231846706ef07ac67343758a0213e420a829d082d0dbe72a8e5f0de6396a1b6c0e106b90dae18392d486cb36743798da086bf337c665848919c50186030809a86bb00cc02b8acd17450c9e0f9832686031c7c180416d8aa605b2122c1ab0489099613280d886b702543c4416981e605a2190c1f30641006e0fa801a835706ac0794357a4f603ca1a9c2d30e8d083e270820e869b167c7df407787ba01da1a5c0dd184d0cee6ff833b1349089e3218f4322a242441cb82270d2d0d0657d8a8f0692310a19dce1915190cde0198c26866700cc5668c4286632b340198a12865f00cc547432b8a3e41e20a4c14901e50c9e9e28320864703d422e832281eb00cc5d1403d807a36046dd80f51d9108161028286864746a425b9197276210cc28382a8823309bc08c82ee864302840318026863b000461b431b9926143200dc59b00350c5e35a8316862b00045ec430580022832180c5ed169d0bf60cf81ea85f70d9c50a411f823e382217cce471cba0af472141ed83da0bde17b8a0d0896096217bc449088e283a0f6c2f703a24d940f68c1683a30bd40e88a0e85ef096460a936505e90bc632b82f085eb0bd4610844514190bd6226844114110bc6944844118210bb60c9803305ce0b82175c5771f750ba6148872885cf0a4406482c10e52141c293872328390b960008c2a82db156c1f6816c85c3000461c42df82a62d5216ec0331515099e36d86df02ae04c4397425580662e7c099c00104aa30f4620825904ce04cc61f93390d7e051c3689099108e1e0487d903b182d09564a7800104b204cc0bc8c3e8013095400442db8eee0022009c01300110b666c78008846b08d400440c7818e002216bc5b900110b2e5de8008843b0874004420b84160022164cea1001107ee0fd80088427084c00442c38f1e0022160d18f00110aee549800885734c7c00442b7a5b20022158c52900110abe839800885574b24004413982720022154c6d5001106660cc80088183030400442a786360022098c13100110a963048008853b0a74004429985320022102c205001108361068008852f0a5c00440cb8196002214ac29500110a361468008851f0a3c004428385060022061c0c30011080e101800885470b8400442a185b6002214fc61700110a1e1538008850b186c0044207840e002213fc611001108fe16c8008818b03140044133806630fc0198c2d04b209fc1338285188214bc54591b1050e30f405e869d029e147c4a7846303061c4414f885715ee04cc3c3848f001202cc30f8451047e0ebc2e18651206504ce38885190a5e213c3f084f7230631ac099429f8a321dd43ad8f6909ee0a4630f8008850f2a2c07f817108f230f477d8e230ee61d6c3ed82f110760e3c1d2847b0b5e138423183d0850b433c12c427f806630b412c8c41187e305c05e90cf04fe30f454586d10a5e1c4401092ba84ff253c138c6b50049095638c872304a905e628e84d90d662c34138902f0e521c6c0bc839a84e7060c8b240b981720022138c12f0d764872136cb6f2085099e0198a0f04b609640ef934b04b10326064800884b700cc61f4259806630d212ac61b02f1092e21f8ac7095a)) (q (ReplayFast.packedGroup 6 0x1b22032c6e10205011e12182571a89003601993d5001a34a408a82ee801b4f548d980691a521b74271803301fa1d8405284f909fa147c28e8b4f001a1aac35b815b01ee3a0c1868a130e160694032802b008e2de40678203136e444c9ed80790a7a2bec1a58a8f00e234ea006c0a509fa2d3c07e91b30182045495182c3001a194a08ac4e30dba4772060c0fd014a13f407b8b4e814b03f406080f701fa030406c8287014a2d3c38f828a8183138c36e80c10e15034e0c480a68183174c06091b30b1e01a4271854101fa1d8469486c50426157411481a50bfe3d52060d1b300d2163c35584e301fa3dec069811500de07842cd80c0822b07840e0830081a746cc0348743022a11fc00d80d2822b1b74081c4e30e1503f607e84e30dba143c8d980691a52499c25d86a903c503f607e84e302063dec36e850f00d21c2c0b78115029607142cf411589c61b743858d29169e3ffc45d41039a5213f43f88b4e81fb138c8d980690e86372449940f784ca034e2f785e301b103060e282650b3e16141144079987e00c473080791836112c74b83551d8501e64fc8219138d01a607985b500bf00cc4ad404b806626ca01cc033183500c650982d3187d006e23e801b1f0a16440f885010902130427c84b5006200e41e483c10066012c36586c3061a16fc4638f4504160b6c1bb404b803611f47c28503058100e6018801b009e11f47c281f10a02120c25e84bf098212d401c83d9009600cc148891b052608d40618cf70396020c97789a70d6a08c419d8114809712d4018801b08fa164424084bf009500e6018847d0036164424084bf096a00e4025c70b0d8500e623e801b1f0a103c28190ac8063012c02f80390062140c27c872f006611f400d8f8503e2140424183c3083622d414b8235030a020c034868d187d01a628184f90e5e12fc25a8709068207f2025c039097e12d438480310a0613e43978d1f194a34d469c82570de62c841018bcc806300c40258203115d012e23e801b074600c47ce830706f100e602f803108fa006c7c281f10a06120424184b507920dac18193190072235c0198fa90406012c1058cf70b4216fc1a089148073006c4b788530a0613e439784b5090600c4240805f060611f41e4836b26320f047c28501097e00cc10182db00d240a401c8cfb11662a3a034c01b12de214c01984b5090600c4240805f060611f41e4836b26323e1427c83c10a020b6c10185030e5e01a42de859b187e197c1a08cfa80d3080c019847d1f0a0f8c195837680bf4dbc018404b85260a544b7403597be0d1c5474031806a0a5467b8115097a12d400d847d1f0a00d42078031059a012c02f83d9097e1c242818fa90066034c01982030132388202fc29519ee11f400d8f8503e2120410588d70b4203da025c47d00363e1401a829f03e2120410585031f5200cc018804f090612f425f84c1067a16841118f9d062600e41ad816280730b546d1403588fa006c7c285031f5200cc018850109f200d4a0e841b0786329465f80fd142500d623e801b1f0a140c7d480330062013c24184110526032467b8a1306aa2e8c68683130206058c4848c9c8063006c018803519f20484681403588fa12f425a8487051a01e468840319a3e17dc019850309f21cbc00d803119f200d4034896e806b341425f84b50e1234043798c4280630a3449a8cf6803700c4103801b060e00cc01a804b0072017c67e8cf9183610046558069852601e202fc031040e006c1838203009600e402f803300d20a4c67b8afb0066094c1288c1b06aa342c6878c9d07f60f3468640698bee306c57d825304a201a46588d2b193e0f341ff406987f610046598cb5079a324a02fc0331a2e34241aa8cf7052632bc2008c1a8097081c00d8307061a140c27c872f052a33dc08a820700360c3428184f90e5e0a5467b8035060e01a4281820700360c1c18684f90e5e0a5467b829d03e2040401a8203009600c402f80c10476049a060c4bf09820cf467b818d006612f425f84b507ae0f44384811b0676067c4e38a2715f202ec67086f31979017e281820700360c1c18684f90e5e0a5467b829d03e212040988101040600cc02584bd096a16842d383d707a2046c12f819f19c2094c57b865d20b100e601a8207040600cc00d8307097e130401c833d00be33dc14a8d031a322bec12982511a6628fc650405f897e1304103801b060e00e419e80350406012c0f8827d1a0e030468c829d00be235c48840c1840e006c1838039040600cc1aa80c106ea343a060c4bf09820cf42d08f9f018100e6103801b060e085467b820d053a00e210ac035040e080c019801b060e0a546818d191a2208544828cf2842b12f425a8d89152e0f5a106c035040e080c00d8307009607c413e820d042a362402fc4bd096a0f5c1e8811b00be399466e421583e2081c00d8307040600d41068033042a36241bf4215840e00d400d830700d10836019820d022a01a44b48afa841b09f4015818d91ae03da093c35519d503de1aa8cf912e233aa01ac20700360c1c14b828d053200d467b40d398862bec1a28bde8037081c10180f700360c2409380d31b3e01a467b41278036049c146837c824f081c07b801b061233dc03482990069048614a807986aa33da034c35519f100d603c803506aa342a01ac03500730d5468840358aee) (ReplayFast.packedGroup 6 0x6843398c06834309fc0d041a38066311a0d0c45d22fe0cac3d5405b88ba45fc195805b0b261eaa02dc32b00863d54088805b001e028c0708322809700cc02541918c1e0d72039c03300e5062e0198001187505a60198f6a82cf37dc083415f89f6141c39641558dd2060c8a840478e2e4d940238fa880a700cc0aa8053142229ec019831c82ab00cc621408b8066025404b8a9701420cec743408989b6022c8cd4051821e0142029c033063a00cc1998c3d00a60554353816680a73d1c04480bb02be076c0b480ef08ae014a0c2c3ad08ae13847a48f4b1fba14041f8864d0b46166c1168dab021e14ea0b4c033066630f422581679e8e02220b0d07909fa444a0afc16102be05520b0c1610a7e00cc05d83f501de30f422584e12326115c1d684fb1ae24914219415f82be05868b4808882bf00cc353853f187905560198c24811300cc60c405380662a348bf8d9b185e014c044414380660c541a3811a828300cc6f38de4827f00cc38b91130142500408a82d11ced04be38b907501e6077201bc033006d043611f8286820b162c31040f98406003a065c03306e5032601981ea806b00cc01a40a1806602840198afb011e00cc5668af70192271c5788445019618d439980f915de118c07ec03305de0b4c3288eda81f30fd401980cb15e218d406480fd0cae271c39982ef05a6194406e8d8516f236fa064ca7b0191032e01980cb15de2bf457d85210ec22b34985910f0bee2bdc578807d138d032e0198afd00660b5c57d40c980662bea061c03305c102d60198001182902060ba8153035901960f881f5002d011e323864903b100de0008c20802f149c148872d0e321ca407c82d7006e005c00780cb01860fd40238351008e03647238ddf1d7a15e43f787910eae152c300834f0bb23a9c75f81f702d23aec3308065037608aa02cc03307dd011e6f48e571d62011c78740379e8e005c148800f019200cc1fa803703d638246ed8df9008e38d201bc03305ae00dc1b98017262d00de148800f01b2005c01b805900660324177405986ae114a01bc52705221cb438d82d7002e003c06580c30192036401983f5006e356432a86510aa215842cd85a70cf6062c05a84e9078e07ac03282371a86380c6fc8e350af638ca01bc291001e02042088017019603241fa810500b20afc15e800f025e00dc17c83271b6500de01b810c825f3a441938dd4821b15e43c188130f1a080202cc41105220fd478a8e5d1e4637bc02c82ea820b3afc148800f0822005c1fa8e471bbe3acc75e87ef0aee176436040818a4e0a4439687190e360b5c00b800f0192036401983f5016a04bc03282f504aa0a84341896b05f202046ef8ebf0b763af2040c0811e4637bc2ee86648103178415e8ddd0cca3a42032ceb91cb23c646f680478e9a1fba00bc033008e0a44007801700ae032c7de807102cd011e00b8291001e011c04082350186032c0e990cf02c2058c1888065073e08741db82fe810f041428c808681030a440238017001e032c0d5821b02c1011e174830b0d7e0a4400780470c1e051c059803300020c746158519099e3d8c43d4047802e0a4406c800f05d20b5c01980730a4e0a44019872d0e36140c07c80cb02c205dc18580c3019208d40ec82ef0102089413b859f034206448de40179e8e0b5c0a08143027e120c01180170522036400780c3019200cc293816d021a057c1508185034603b453b817d06e607ac0d088ad06da054c0aa83350dca1b242c0804715b1068e29380330522003c06480c302820364011848302da114c0af4185827e05042418023002e0bf40d1817d08ca484c1138eec82bf050c01182ef0e5a1ca434981e123aa0dcc0af826304de061437581d900ad057e177815f0e5209dc0e88056821b0a4400780c9006604340f0c1eb02a6015a086c483027e005c148800f019200cc0be91d524260434a01416182c2058a0e8c1f3044607620e7c3630629068e01f81a3013506ee33d93fc819b137c90c81ba808f011c06681cf0472351a0e7c24f0491069611f827a831b000412c41898d0a09540c48f211e3e196c7704189a7863b8c32c86631dc901962ae855502ae3ea2012c06513b200920c2c22f007e09da0b9c51f0a8d05bea01850121cd05a62c0817282971ab435d806e824f0a2c3298d98808f033412680468243074417a8258823700045444115800231f2081c261048103160628204817b0d7405e40fd97ee271a05cc30f017902b601380ad1f0d002639480090e55009629084e3039e009435480b881ab07c40fa80d881830b74542843d150502961d287c280f3178c0a6404b860a012c0ed84e51fea284a025c04b00f20c12025c04b060a284c0068a11219e0302025c04b014a2852025c0fd0e660c1428e89f9201e27ac42487cd01aa040c564804a8207147434f86b914223ccc866804a81fb1ccc18289eb01aa012c0ed908e814b029418240d5830e01e2052ca13274e1afc4f54079942614844688a15009607ac0528a1100f227aa052c9eb10ca09c45094079814a171c03c884705f6460a060c5c7060a012c9d3869f1ebe454c4fc40a58d7e02945668a0e814b0c1481d8a070a36195c43281791422149406a930b141101e67b487810e2214bc010848f0dae190450380b30d3e0e3c15740718a3a4332034c30f06b900a634981690052))) (q (q (ReplayFast.packedGroup 6 0x1fc01e80a30182096408bc19903063eb2060c6b30489028e080917f002a3c0a030cc4f230900f6025829d053207c410180612582028c01e407f81160a5414e810105320a947c284db0086164409483c303e20f2404b807f1bea0aac8c2830702a209140cb80a101c6014c2db8127022e04dc6aa80530692030209bceb506aa3bd2093c0e31efe04f4716408b811609a407e408b8116025c07ecdf50e51022e1e18f85079245fc346801500eb03247184039837a00e202fcfb3023500e60df81c1026d00d6222844b044d00c6061807504b6022c01c8031066e00d402ec6a7009500d603a80350062096c19b8651011600e421e81a30c6a11c40ef8e2e8063301c22b808b00ea00c4271803500be229407e8fdd1e9213ec280850907e207bc32694030b7e3efc02e8dab041203d207ec03500ea229422b83ad011600c4271805f01fa36ac23e851d1f1a01440df81ef01d208b207ec0d700ea0eb412d8031006a068c2e985bf014222fc00e822f01fa464c27c8183144103f601881c70386158a045c0750062138c01a805f0a3e118c0b9808b26ca3d3c45281bf038607bc0ae848304660e647c785d52265022e045804b08c6147c03a825b0062138c01a81a3066e18d422282d301ba194407e93c11ba6174c0e5881b01da484c71f866c81170a24018407588d200c601a81a30002001403a81df221e00c41b08369210a08ba018c03503460004002803104aa0cac01c807508ea179402d8983066d01d60258001000a00d40188255065600e402d8337087e02ec12481a300ea0e3c045930880eb00d40d18001000a00c412a805b066e0cac01c804b024e10fc74e814721f601d43bf412780960004002803500620954195803900b60cdc12481a300a61b442f2847908de049c197814f21f61dfc388897c824f073c27f897f06c22b1a045c7cb00eb43549544031806a068c32b808b0062012c000800500ea0cdc7a38039089602ec2708c5c80eb1c9c03a408b806a195c0008005034618dc0ef845f266500d606180350096064c0938035009611c4270800d00a600e40ef845f0c6244545948337045e0cbc2f2852d087a18e4369817109ae11e404581f9048e0e3c1d28641201a3da42d7883108f5049e01a804b275e065a03acf47007100d601a822f02c2096c0c1837100ea00e423181270c523d3c0ea8337036a111406e86531b9e0d446dc412780ea00e401a822f09c2451c231851f00be03d40b0825b03061ba41b880ef024e06fc0be8337088a18e41068a251e220d4475b417d8dd20dc409384e102aa4d9407480eb09061204323820f004e08d415d4075806a08bc0b0825b0dd20dc4270844b0d4e0cdc0aa84570a0208340938f48806b0c6401a821b00ea05f201ac32f02e20c640068053006a3d1c01c82511a361792128cf470072147488e930b04b61a9c19b42478a5a2db425941f987aa0f4c2d783a508a906a66c18edf08023b5a0aec4c922a222420a9c4d124a2123209ec27b042610f40fa410982b610da082c2510279028e0fc810503320ab203ac6f901ea076c0bb8f6d014245a401c815d0bca146423c815902a6017c06b80070466012ca14833701760b3c21f87dd00d601d408480530ece00344be8711034501d6025843f07be14b416780d702ee076c270806b010601d408480a306c21d9c83f90d512fa42dc213835905c635fc1d28cf7256608ba0bec0c303b605dc01c805f035217cc2ab817d022208bc06181db02ee3db405084e1017632a497582191ad905f60be824684ff1b84a01427599a60c4a106ccf706a2348a0f9c015024208cc0924127824e0a0c9d84063840609d200ac27f042608342268214801707cc005801500c608aa0e9c36303a506868a986310185059e0cb93af000201cc23980bd000a1834151810102ce1a220cbc18d14f6096a03cc761274e161c83b8079216504967a7812080b7016c22f833081cb0364092800e80b711744ee805a811b13841d69245032d016e07780e5011a068419582bf27b64384143805b0cf2301a02dc1a1011a0cac072930f09c20eb422e83d10f56163402d42bf81de039404681a10656024415080c681cb0394987808d0342117419583ad09c24c1477b899f00920a1a072c0e50c7e4ec485340e588ba45fc04681a1001e1174195930500920eb4072408d857e0cac83c851d1f0a13ec0d0845d075a13848dc939107a219e404642bf865641e428e8f8509f646e40889304839f076c2a140338066073a033c03300cd04560198114823700cc08d42bd806636c2060c033018100c60198030823300cc08c42af80660c52156c03306750a4e01989c4851700cc1724133806604ca02bc03300ad09fe01982f684f700cc178412180660482137c03305e907b601981ec84c700cc5ec4261806638e212cc0331c41095e019893684a700cc4c4424f806631e2124c03312f5090e0198c7c848300cc9ce423d80662bd211cc033129108de0198944846b00cc177423180662212117c03317bd08a60198c1c844f00cc608422580662e5a10ec03317a508560198c16842700cc60a420d8066281a105c033183d081e0198b98840b00cc6114201806630a20fec033150907de0198bd483eb00cc61041eb806630aa0f1c033150507860198a8883bb00cc54841d380662e220e8c03314c906b60198c3a8343) (ReplayFast.packedGroup 6 0x7aa031c0390032014c000865700c6005409e80e721ce142402f8f330d3e01fe33e800480bf046c0eb805e80c7015400c8053000200e432b80630b5e16dc050807f000a4a6439485250d3e3ccc08d809f02ee13a404c875d222a1af47d1905480ff006402980630b6e02842d78055000201cc01c86570bee19b4169804b012e44540f08f330d3e015c02c800503f619f42d3903f117501a600c80530b6e02842d7865702ee13a404c911516a64154568870d0aaa242a031c01900a6000401c865708f619bc08d82d3049e13a45a5804a80ab015405a851b0072062c4ef884b104221243d2904f0f9a211c7b4801900a6047405083690c6e195c031817709d2026402b91150f662d4c02580150516051c169866f099e4c6c246406380a61b4c00081e1028605c479983250d3e0bcc02b800103c209d40294061812e016611f806280ab00e40c589df109620843d0876b1092413c3e688471ed20064029811d01420da4000805700aa07840a181711e661a7c81d9071051501560c5863700e6195c0bb84e90132015402582d30eba02040f991fd00b101560eb81388033000401c865700aa062c4ef863706d2212442587a50ed61e844108019047a093c08a8e4f003a0b1408d80d704fa05dc275816903ae012c11a8513006e3d3c0258657016a0054337866d1b2200c42d785f700d6415400480d8803300e402a818b13be212c3d0876b108e0da436c8f690f92062c0008061070e025c0f08069016a0064233826d051501a678e81f5012e174c1fa851b087a47041ef83a5012608fc1c78f59080602cc2fb800500120a1a030c5d309ce3da432b804b05a6016405a80151b2200c403593c9001229440a3831700ad016602582d30316000432b805903ea048406e887f058e042c2fb827d0166003c101805680b300042278f8f11360e3c1ca81e10c820a2a02ac6dd081201540008657046a04fc002405580e601540e4805680ab01544c5803080ab00040f0805503ea18e40f580610872119c05a8059012e174c0348093074a45dc3e98f690dae1a7c325406987be14641c78f850c821f7c3e78f59080602cc2fb810c80b3000408a803903c208f41a1807f00b1018600081e103d6053c28c803902e2037c11e811506860184034807f9b123a2a034c4e727fe0f44035838f02a5018608a8f711d150166273902a80ab139c36e800100e6039c22d83ad207e3c7497c816f09f604545988177030201440f0810f03d6053c6ee404f8432304c9f9862726ca07d2021c69f125e00c201cc2af006214848878f47009600c410e86a7011e07da017cd9301e23742004cf85001200bc6fa859103e200e2004c02f0b223e140f880091f3a00e62e180128013080c7c284db014200bc1e08039009e164409481f100123484395867d020e040c6c387170266469c09e8edd1e0608ec747402f807200bc7c284db009e164409481f10052010c00980550e521cac080871700b2080c0998053014216dc78381051dc101667c284db00363e7413c80610b5501562c88f8503e2004c027812909b6010c01c802f005237d435f8279044616a42d3825922f6015408092ad04a901568bd818880871acc133870880733e142c881f103620a6407e802f1f0a013c2c88129003600a411f82a104d60974101828d052e0a640f88038807b016412a403989b63d4494c815f002600e48b282590196074c77e403989b63efc1d784c70b5a06ec32880b1228605ec06480cb023d00be0148f85005e136c67640358dce1322017c02f059a00d40cd8f8520c6013c2c8812900aa136c00d81f100720f049bd85ab002500e67c281f10b2200d40cd801b0052136c1a68012805f00d40cd8f850e1a013c2c8812909b607c401c802f0e5500e6386804f0b2204a40f8803904ce04b201cc03905321ca201cc0531dce3b4201acf8509b62104014c043006a00a42c88f850252418c04c8054805300d41e4804300fe1c342c681291f46025404c83c3078e02840148039020245fc00a803d1cb100a682f805320c6028401491ad22fe01a405c80150b6e3c5a01cd06301e6020c01c8cc508fa03340ba80ad001d00e604a906301e611f404180a700720274007407f806a0f2439482a5050a0404474849709be025404c83c3033e02840608f8d00a600541b7803d9e06093478b403580864cd403f803d079200d4050808501ca022c091828f1be5022e01e807f010a00d404583c9050e0a8c09581970e520284359805305264b5a042c035011601fc01e8043018e0d7411a403580fe010c01e8097018e0a8429283c3010a0eec1e3804b011602a400780a701a60444089850704aa10cc9168805006a145a054c52508fa03cc05780a90e1a02ac01381b303c902ae356804b015645c421980b9006a45fc03a40a98a4a11f4895903d08560792051c1e5001d022e021933515b601fe474807f0d7e0eec0218285025200f40d581170d7e02a203fc3bb0786010c142812911d20a941e480f300fe1acc0a5917f011609647818f07017a199c7128ed102560322045c4db08fa09ca03fc4db050a0a9403580c100fe0964045804b207a051c0e8818f21420892045c28509b60a94060903d028e040404b81970142014c0e8856b221e027a03fc0f303323eb4583817a807b0f2402181f10b22006c7c283c309b60eec04582a50202)) (q (ReplayFast.packedGroup 6 0xeb422c80730316005c36c836900960b3c01380b5003e02ec02985cd27fe000c54b81131af9009e9b280330c4e31d200fc6ef002601cc0bb863f09d200c4080801f0b7a06bc24091510d221ca200fce9f0052216200ec019003a200c27d8073033a030a00ec019006d005e151807a8027003400b801d04aa03fc16e80310026011a00ec019002f005c006818d0316000408d82af02e200140c8812f0202014c39481eb04a622e200bc001001a14bc3998255002e0074157811b00e600dc0b886d906d2007c02580e700620644080805304a6135c01388490e761cdc31384f3054e10d42d780a4804f003439982550202118407382a30f4a393c05080c5004d007e00e80ef0192046c15783690db205c40008239046e0034399825500620644080805304a6020c26b87730eb60a0483f90151076028440583250e761bdc23d82a10d1e0ad418f8e0e803b0034399801904a9005e006873304aa005c08d8019959a00c200bc00d0e660954000801704c600c4195821d0ffa0aa4025870f06ce092a00bc63b001a1ccc12a86d906d21cec42487cd006204040c8805321263cca009c761274e161c2708ff508fa1afc0798079002607141d78034801b00e400b80190062195c00e800d0096007c017807100860772017d3a7219e1afc0e8401f80a6136429082d313b6212440f833913be013c9d3876123524c2c35f85f7087223e4103400d89b21484025800d02f2216c985801f00ca4b74065836300522b14017401d802e00c400c80390cae0074023805513be212482787a51c9e028402c81350ba6118c6d580cb00d901660c38053239214ca02ac04b008e3d1c027c2290d4e023c100404782e2061c9d3800d0d3e014c1c18532803b005c00c804b0062007486781dd05ae1d840f1808f0bee01f40fe401d802e00e400c803109c21ccc021817703b6090406b801d1cf60282021c9df109620843b587d50e66148402582d30cae08c4021804703fa3d1c0f1818508962e1a023c2d30e4e10a40f1404388c6115c0f180d103f9009e065887680334f5400bc0390cae006402a8027002e010c88a800103c205c402984d70286119c0398f33106220e47b4877b0dae07ac26d921f072a40ec0a3819500d644e40d38030802f009c02a801900a6000401c801703c2050c0b8833903d6010c8844017804e012c019801900a6000401c8363009e028404c8039000200640298055004e012c0198363009e0284023807302ee016400b804a80b3014c3ce8f69000a06dc0dc87171f52027c34f87b31cfa07aa027c04f0f3e1f340b5404780e6006402a802700c200e4023805880c313a432b843904de04940f683ad0c8e01847c783d3013204646ab8d8704c901860f6864709d205dc1cc839703e605345a1404786c6012c019800100e61d9c3cd804f0142005e018809f008e080c0fa801704fa0b1a02cc02700964114019c0d701ba3d3c01b40278032014c0008039016a009c40d881d104a207c83f87810ef61f3402c804b00c2046c0bb803300c6084411e4063a8162d4a030c0530002020c0024059804e207c3e688250ef6206c83f801900a6000401c806300b2039c87380810a120d8402f8211101611ec05082170b5e018404f40598c4e207c3e6881b21aa02d4029800103ea04f48bb849f26ae028402c91150235016604b881f0f9a206c83f847b0b5e0004019880b00b2027a031c027103e1f3440d90d520fe02d400c8053000200e455481f5027a18e48bb849f26ae00cc0508097013e44540f0847b101616bc02cc21700b1009e03186270c7200dc55480630c7200dc05a80550032014c0008073009602ec01384db00d2050c06480310e2e14940538d6e80d300140bb847d09b60eb401a90b90025009e05a804b01760b4c32b801500c6189c31c8037075a356c00c8053000200e40f5809f00d205dc04280270009021627486710b5e16dc0508f350eba2d4c2c480cf0e1a0d946c64069809600040f081430275009e00c8053000200e432c802703c211ec7eb8082804f19642fb800103d602d402580bb05a6195c00a862700aa18e401b83ad1ab6146c01c801900a61b4c274802700d2026401490e1046a06a2013c00100a607ac04f84cf075a01cc013807f82be10da013c4e902ee1c5c1d68d5b01ae03ac013874b0992071c2418bb70465009e0bb80530da6195c37380270d3e3f4c043814716a5009e274817702161da43e693570142080c3ae80e1004d01a632c85f7075a0f5c1c79093239d018e05a851b00aa0064029800100e600e432b8063106220e43e4877b00fe012c00a82d301761ee433780a10b5e0014041811b02ee13a404c9055071e0024202941707ba00dc042806900ad02161d6871713da42e4949839d03661b8c1198108810722348e4814703d61df404f407f80c620e43bd88311ed2015400c8053000201cc01c807f0d3e44540f086d7010a07ac07383ad01c6116c040847d09b6022497c8741045901fe031882f21aa41fc05a800100fe07d409e8083213d021609e8063105e435405a800103ea45dc257909f20fe00e400c80530da60d1c04280330651021610b81150566025c11f92790cdd020e06b801900a600e4019803111d61ca402f85f710160acc336407f8002039c03f90e68103039c873850900be116c07183ad000201cc11580892392) (q (ReplayFast.packedGroup 6 0xf0413b81a5065a08845964007800e0002006cf470001002600580010006002401886bf0d3a060c7be8adb035604c2004c0010012000c00588db006100260008f4700060004005800d001e14cc28c805300260054018845f00b6060c270845722864c1410f92830b5e0e3c0048011009a01240c281c705b208d47e582b7067e1a7c36791ce802b060c37480fb09c20eb48a1930502aa3f8c2c1848102b63692009c00d0016000c00981450002003c22f818306ae005400b86e906e21f8c27083ad03aa097c7f180e9169a05fc5a3401780b63d546038233114a36ac0488fa0802b003400580030026051400091530052117c02d84e1075a115c046818507a208cc08c804105b1004e001800100160034007845f03063f5479b8f27007e026c27083ad02c6008c241822d07661b9401885210262080c051400f830613940ed80b71ff6423c0e68159046649dc8678148801b000428484ff18e2464a005c0010006060c079800d01ea1484007847d09b23df40058fc51936052c0ab83f100261432005c00303060004006800f1efa136423e80f50a42002c07983ad08ae4a4c85c80510dca01bc0ab93a12599004e6388918801f0004005800d00b6117c02580030c3a095416980f5001e14cc0b2826100b6095422f804b01e613841d684571e8e061492282250176112c6b4400f81e6000c0bc8013057a059411a8de2801b0014103400b800a081c00081db123203d2000c001000600140fa80730186002c02b86e906e21d24324864703061fb434e81d9026244ac0a081ff002e0322005c0c3000a00040fa80030306062c297800b001a064402986d100ae1c4484c8847001e005483181eb08f214643e383dd23710056080801d1e9e02d2007c18b018600340c880530da20004001800503ea002c02b9099108e1e04388804b0a5e01cc00781e1005a084c87d8021028e1df40f5400f80e6005a006c057001e00340c5818d0002030c001911b1096208442387810e22002c02582d30c6e14bc00281f503063d3c1098015117a19b42fb801d00c6028411a85b701ee014c00d827e803b00040f080c9004207340f586bf2255003e006818b031a000406180032236211c3c0800b00e600140fa80e901d610b4217801703c2003c00a82911236079c059848f03d5005e05b8e730465003e0058074801b062c0c680012236212c3b5800b00960b4c00281f503da003406b800126ca3cec109400d8316063400080c32236212c41086370016012c16981ed0cda17dc00281f5075a01fa005c005000207d45548001000600140fa80670316189c5f388470186039c02b8f690316000438882b9042614bc039818300160664949903f00ee07aa005c0011ea21ca456d805f0d3e1b5c0f5400580160d840138025003a012c006800103161c4412580b505820012005c00b004a007402580dd001a00040338dd080170034012801d0842062c007800b037e032431d80010006060c96e8027002e012c03387111a4e092c00280b509d23ea41ae816d22ca0762007c00d004a0074210818b0c7600040018183002e012c80f8fe10a12019c076871117ce092c42380b51ed20a7c23282b1017e07ac1c7864127ce0782005c01d084200940df802f1f02002c45f88c1242600ac12e800e805f007421081bf001a00940c580010006060c96e804b005e19540338711049602d419f84bf02da0012017c1830dd60cfa013c0250842000c01385eb0caa35642d38eeb06c2009c21080250bd619542d2855d1ab2141c3878017003a012c0068003030600040c58fe31156092c3908847016a3da427482b103d207845b781ea804f00940068027005e071ca06818a805f009400e804b01ba00346eb863b0315009e012800d0002062c31d80671e21007e8a98030802f000c210801d003e003401380c909d2005a013c00d003a007c0c6863900960b4c210812101ba062c700881b0cda17dc3b3810b01661944000806700ae1c447668dc304fa03e411a401f8842007c01e9332803f007c00680c2803b000400e8197001a00c401281ad0a6e0b9c10940258062007e8a98002803b000c0d082a3001a00c408080d5003a00041768213001a040400180670e2220ac0f5847d09b642e41398157212e0d7200ec00d0315005e0c186e9285a444c27e85030a162892006c031000600348a98acd04a90036290800d221e0172009c02511b603ca006cf47000600c48a9822900320854018852104ae003402986d1044a0d9c846884910961f343b587a11042004c0f181db039e10e4604829b0141004e290803b0142080c1a9910f009500360018d1302f2400c13880250096076c15e8165046a0112001c0130006001e27281db1fea00c2001c001055e000c009800d035a0da400f884b0f42001c0508513222a012a003c00d002605dc06d8017003a012c0eb816906ba0b7c9938006803b000c157800d035a005c00980d1016a119404c85d11f2e0f6c1658056801b000c00681670096037400984e902ee005c00e80b50a3602ec01380990ba2018c3bf878521aa1f3c3c54027801a059c0258017003a02d405d800301ba10841218005280235f45bc8db6803f18ec833401da23200c200bc00d031a003400990cf04b5000e00b800d0006004c102845713b9005e006818d0007006400e8037055e004c4b380a10432) (ReplayFast.packedGroup 2 0x50012000400180190409000e00280090006001c00f8200800f0014004800703fa0034113800b0002000c29783670e2218dc5f3884710921e043e6803111b6014c368803b0142080c010820b26721afc0a3921d059200a400781df21f6012a007c1831f1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32997 : (runProg 6 (evenMask 217) (s32997,get4 s32997 0) p32997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h78 h79 h87 h92 h93 h100 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u32 := (R u30 (R u29 (R u14 Z1522 14) 29) 30)
  have u26 := (R u30 (R u29 (R u14 Z1525 14) 29) 30)
  have u22 := (R u30 (R u29 (R u14 Z1527 14) 29) 30)
  have u62 := (R u30 (R u29 (R u14 Z1529 14) 29) 30)
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32997 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z908 u22 22) u26 26),Z4846,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1962,(R Z5700 u62 62),Z1962,Z1962⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7317 u16 16),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z175,Z4076,Z175,Z175⟩,⟨(R u29 (R u23 Z1057 23) 29),Z5001,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5864 u62 62),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2882,Z7519,Z2882,Z2882⟩⟩,⟨⟨Z369,(R (R Z4432 u26 26) u32 32),Z369,Z369⟩,⟨Z1304,Z5393,Z1304,Z1304⟩,⟨(R u109 Z2322 109),Z6474,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3092,(R Z7755 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4684,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z5505 u22 22),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2550 113),(R Z6972 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z4890,Z970,Z970⟩,⟨Z1996,(R Z5769 u32 32),Z1996,Z1996⟩,⟨Z2781,(R (R Z7357 u16 16) u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z221 65),(R Z4262 u26 26),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u94 94),Z5039,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u43 Z2213 43),Z6014,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2949,Z7583,Z2949,Z2949⟩⟩,⟨⟨Z389,(R Z4476 u32 32),Z389,Z389⟩,⟨Z1381,(R Z5415 u62 62),Z1381,Z1381⟩,⟨(R u109 Z2358 109),(R (R (R Z6567 u64 64) u92 92) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3153 u93 93),(R (R Z7847 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z604,Z4718,Z604,Z604⟩,⟨Z1775,(R (R Z5614 u26 26) u32 32),Z1775,Z1775⟩,⟨(R u113 Z2605 113),Z7032,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z4942 u32 32),Z997,Z997⟩,⟨Z2057,(R Z5785 u32 32),Z2057,Z2057⟩,⟨Z2818,Z7406,Z2818,Z2818⟩⟩,⟨⟨Z276,(R Z4324 u22 22),Z276,Z276⟩,⟨(R u23 Z1167 23),Z5055,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2234 107),Z6102,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2992,Z7635,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),(R Z4567 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,(R Z5449 u22 22),Z1412,Z1412⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6771 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3255⟩,⟨⟨(R u79 Z753 79),Z4750,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1875 100),(R Z5644 u26 26),(R u100 Z1875 100),(R u100 Z1875 100)⟩,⟨Z2663,(R (R Z7117 u64 64) u128 128),Z2663,Z2663⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1019,(R Z4965 u22 22),Z1019,Z1019⟩,⟨Z2085,Z5843,Z2085,Z2085⟩,⟨Z2852,Z7489,Z2852,Z2852⟩⟩,⟨⟨(R u79 Z328 79),(R Z4356 u22 22),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1243,(R Z5348 u26 26),Z1243,Z1243⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z6274 u16 16),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨(R u107 Z3035 107),(R (R Z7681 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4586 u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1572,(R (R Z5486 u22 22) u62 62),Z1572,Z1572⟩,⟨(R u113 Z2514 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3357⟩,⟨⟨(R u79 Z813 79),(R Z4809 u22 22),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u45 Z1898 45),(R Z5671 u32 32),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2694 49),Z7230,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,(R Z4861 u32 32),Z923,Z923⟩,⟨Z1967,Z5704,Z1967,Z1967⟩,⟨Z2769,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z179,(R Z4084 u32 32),Z179,Z179⟩,⟨(R Z1091 u87 87),(R Z5016 u32 32),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2175,(R Z5868 u62 62),Z2175,Z2175⟩,⟨(R Z2890 u128 128),(R Z7526 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z376,(R Z4448 u26 26),Z376,Z376⟩,⟨Z1342,(R Z5401 u62 62),Z1342,Z1342⟩,⟨(R u109 Z2326 109),(R Z6494 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3102 u92 92),(R (R (R Z7767 u64 64) u92 92) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z567,Z4690,Z567,Z567⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5588 u26 26) u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z6984,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3843,Z35,Z35⟩,⟨(R Z984 u87 87),Z4894,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2020,(R Z5773 u32 32),Z2020,Z2020⟩,⟨Z2789,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z231 65),(R Z4276 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1149 23),Z5043,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2218 43),(R Z6038 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2973,(R Z7589 u92 92),Z2973,Z2973⟩⟩,⟨⟨Z395,Z4492,Z395,Z395⟩,⟨Z1385,(R (R (R Z5433 u22 22) u26 26) u32 32),Z1385,Z1385⟩,⟨(R Z2381 u78 78),Z6630,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z613,(R Z4732 u62 62),Z613,Z613⟩,⟨(R u43 Z1802 43),(R Z5627 u26 26),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2616 113),(R Z7054 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,(R Z4950 u62 62),Z1002,Z1002⟩,⟨Z2064,Z5823,Z2064,Z2064⟩,⟨Z2830,(R Z7424 u92 92),Z2830,Z2830⟩⟩,⟨⟨Z289,(R (R Z4332 u22 22) u32 32),Z289,Z289⟩,⟨(R u23 Z1173 23),(R (R Z5317 u22 22) u32 32),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6162,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2996,(R Z7646 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u14 Z460 14),(R Z4571 u32 32),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1433,(R Z5453 u22 22),Z1433,Z1433⟩,⟨(R (R Z2486 u111 111) u128 128),Z6788,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u79 Z764 79),Z4791,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R u100 Z1879 100),(R (R Z5648 u26 26) u62 62),(R u100 Z1879 100),(R u100 Z1879 100)⟩,⟨(R u100 Z2668 100),(R Z7132 u92 92),(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3670⟩⟩,⟨⟨⟨Z139,Z4018,Z139,Z139⟩,⟨Z1027,(R Z4985 u26 26),Z1027,Z1027⟩,⟨Z2089,(R Z5852 u62 62),Z2089,Z2089⟩,⟨(R Z2861 u64 64),(R (R Z7500 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4362 u22 22) u62 62),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1247,Z5358,Z1247,Z1247⟩,⟨(R u107 (R u100 Z2277 100) 107),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨(R u107 Z3044 107),(R Z7689 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z511 u78 78),Z4632,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u23 Z1590 23),(R Z5493 u22 22),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2519 113),Z6911,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3394⟩,⟨⟨Z823,(R Z4826 u26 26),Z823,Z823⟩,⟨Z1913,(R Z5685 u62 62),Z1913,Z1913⟩,⟨(R u113 Z2714 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z4865 u32 32),Z932,Z932⟩,⟨Z1982,(R Z5761 u32 32),Z1982,Z1982⟩,⟨Z2773,(R Z7340 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u100 Z183 100),Z4108,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1125,(R Z5020 u32 32),Z1125,Z1125⟩,⟨Z2201,(R Z5872 u62 62),Z2201,Z2201⟩,⟨(R u113 Z2921 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,(R Z4456 u26 26),Z380,Z380⟩,⟨(R (R Z1355 u92 92) u94 94),Z5407,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2330 45),Z6518,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7816 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z587 u16 16),Z4696,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1748,(R Z5595 u26 26),Z1748,Z1748⟩,⟨(R u113 Z2558 113),Z7011,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z4898,Z989,Z989⟩,⟨(R Z2043 u111 111),(R (R Z5777 u32 32) u62 62),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2793,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨Z244,Z4300,Z244,Z244⟩,⟨(R u23 Z1153 23),Z5047,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2224 43),Z6074,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2983,(R (R Z7611 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z399,Z4500,Z399,Z399⟩,⟨Z1399,(R (R Z5439 u22 22) u26 26),Z1399,Z1399⟩,⟨Z2435,Z6662,Z2435,Z2435⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R Z617 u92 92),Z4739,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u107 (R u100 Z1819 100) 107),(R Z5633 u26 26),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,⟨Z2633,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2633,Z2633⟩,Z3613⟩⟩,⟨⟨⟨Z87,Z3962,Z87,Z87⟩,⟨Z1006,(R (R Z4956 u22 22) u32 32),Z1006,Z1006⟩,⟨Z2077,Z5829,Z2077,Z2077⟩,⟨(R Z2837 u87 87),(R Z7445 u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4341 u22 22),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1208 23),(R Z5324 u22 22),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2246 43),Z6226,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3005 43),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4575 u32 32),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u30 (R u29 Z1468 29) 30),(R (R Z5468 u22 22) u32 32),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u113 Z2506 113),Z6801,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3322⟩,⟨⟨(R (R u79 Z774 79) u111 111),Z4796,(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R u100 Z1884 100),(R (R Z5652 u26 26) u62 62),(R u100 Z1884 100),(R u100 Z1884 100)⟩,⟨(R u100 Z2673 100),(R (R Z7151 u64 64) u128 128),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3680⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,⟨(R Z1036 u92 92),(R (R Z4989 u26 26) u62 62),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u100 Z2093 100),Z5856,(R u100 Z2093 100),(R u100 Z2093 100)⟩,⟨(R Z2866 u64 64),Z7506,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z354,(R Z4366 u22 22),Z354,Z354⟩,⟨Z1253,(R Z5375 u32 32),Z1253,Z1253⟩,⟨(R u45 Z2306 45),Z6382,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3056,Z7708,Z3056,Z3056⟩⟩,⟨⟨(R u43 Z522 43),Z4648,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u79 Z1617 79),(R (R Z5497 u22 22) u62 62),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u49 Z2523 49),(R Z6926 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3405⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4834 u26 26),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),(R Z5691 u62 62),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z7293 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z941 23),Z4877,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1992,(R Z5765 u32 32),Z1992,Z1992⟩,⟨Z2777,(R Z7350 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u100 Z187 100),(R Z4116 u62 62),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1134,Z5033,Z1134,Z1134⟩,⟨Z2205,Z5974,Z2205,Z2205⟩,⟨(R u113 Z2934 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z385,(R (R Z4462 u26 26) u62 62),Z385,Z385⟩,⟨Z1360,Z5411,Z1360,Z1360⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6554 u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 Z3137 109),(R (R Z7839 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4704 u62 62),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u100 Z1770 100),(R (R Z5610 u26 26) u32 32),(R u100 Z1770 100),(R u100 Z1770 100)⟩,⟨(R u49 Z2579 49),Z7025,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z4902,Z993,Z993⟩,⟨Z2049,(R (R Z5781 u32 32) u62 62),Z2049,Z2049⟩,⟨(R u23 Z2797 23),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4318 u22 22) u26 26),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u23 Z1159 23),Z5051,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2229 107),Z6089,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2988,(R (R Z7622 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z405,(R Z4560 u32 32),Z405,Z405⟩,⟨(R Z1408 u92 92),(R (R Z5444 u22 22) u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6710 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u30 (R u14 Z691 14) 30),Z4746,(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨(R u100 Z1866 100),(R Z5640 u26 26),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2651 u36 36),Z7101,(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3990 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1011,(R Z4961 u22 22),Z1011,Z1011⟩,⟨(R u100 Z2081 100),Z5836,(R u100 Z2081 100),(R u100 Z2081 100)⟩,⟨Z2841,(R (R Z7478 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u23 Z303 23),(R Z4350 u22 22),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1239,(R (R Z5342 u26 26) u32 32),Z1239,Z1239⟩,⟨(R u107 Z2269 107),(R Z6250 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3018 43),Z7674,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z499,(R (R Z4581 u32 32) u62 62),Z499,Z499⟩,⟨(R u30 (R u29 Z1475 29) 30),(R (R Z5472 u22 22) u32 32),(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u113 Z2510 113),(R Z6842 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3337⟩,⟨⟨(R u79 Z809 79),(R Z4801 u22 22),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u100 Z1888 100),(R Z5667 u32 32),(R u100 Z1888 100),(R u100 Z1888 100)⟩,⟨(R u49 Z2682 49),(R Z7177 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3707⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4048,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1040 u92 92),Z4997,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5860 u62 62),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2873,(R Z7512 u92 92),Z2873,Z2873⟩⟩,⟨⟨Z360,(R Z4424 u26 26),Z360,Z360⟩,⟨Z1283,(R Z5379 u32 32),Z1283,Z1283⟩,⟨(R u109 Z2314 109),Z6450,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3076,(R (R Z7726 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z547 107),Z4672,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z5501 u22 22) u62 62),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2529 49),(R Z6949 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3436⟩,⟨⟨Z883,(R Z4839 u32 32),Z883,Z883⟩,⟨Z1950,(R Z5696 u62 62),Z1950,Z1950⟩,⟨Z2746,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2746,Z2746⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z920,(R Z4847 u62 62),Z920,Z920⟩,⟨Z1964,Z5701,Z1964,Z1964⟩,⟨(R (R Z2760 u22 22) u62 62),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4081 u32 32),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1078,(R Z5013 u32 32),Z1078,Z1078⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5865,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2887 u128 128),(R (R Z7521 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z372,(R Z4438 u26 26),Z372,Z372⟩,⟨(R Z1305 u93 93),(R Z5395 u62 62),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2323 109),Z6478,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z4686 u62 62),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1678,(R (R Z5506 u22 22) u62 62),Z1678,Z1678⟩,⟨(R u113 Z2551 113),Z6977,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z4891,Z971,Z971⟩,⟨Z2000,(R Z5770 u32 32),Z2000,Z2000⟩,⟨Z2783,(R (R Z7359 u16 16) u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z225 65),(R Z4264 u26 26),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1145 u94 94),(R Z5040 u62 62),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u43 Z2214 43),Z6022,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2960,Z7584,Z2960,Z2960⟩⟩,⟨⟨Z390,Z4484,Z390,Z390⟩,⟨Z1382,Z5416,Z1382,Z1382⟩,⟨(R u109 Z2360 109),Z6606,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3189,(R (R Z7850 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z606,Z4720,Z606,Z606⟩,⟨Z1782,(R (R (R Z5615 u26 26) u32 32) u62 62),Z1782,Z1782⟩,⟨(R u113 Z2612 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z4947,Z998,Z998⟩,⟨Z2058,(R (R Z5786 u32 32) u62 62),Z2058,Z2058⟩,⟨Z2819,(R (R Z7410 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z283,(R (R Z4329 u22 22) u32 32),Z283,Z283⟩,⟨(R u23 Z1169 23),(R Z5056 u62 62),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u107 Z2238 107),Z6126,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2993,Z7637,Z2993,Z2993⟩⟩,⟨⟨(R u65 Z440 65),(R Z4568 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,(R Z5450 u22 22),Z1421,Z1421⟩,⟨(R Z2483 u111 111),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u79 Z755 79),(R Z4786 u26 26),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1876 100),(R (R Z5645 u26 26) u62 62),(R u100 Z1876 100),(R u100 Z1876 100)⟩,⟨(R u100 Z2664 100),Z7125,(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4009 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,(R Z4979 u26 26),Z1021,Z1021⟩,⟨(R u100 Z2086 100),Z5847,(R u100 Z2086 100),(R u100 Z2086 100)⟩,⟨Z2853,Z7490,Z2853,Z2853⟩⟩,⟨⟨Z330,(R Z4357 u22 22),Z330,Z330⟩,⟨Z1244,(R (R Z5350 u26 26) u62 62),Z1244,Z1244⟩,⟨(R u107 Z2274 107),(R Z6286 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3037 107),(R (R Z7684 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4588 u32 32),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z5487 u22 22),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u113 Z2515 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩,⟨⟨Z820,(R Z4810 u22 22),Z820,Z820⟩,⟨(R u45 Z1899 45),Z5681,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z4862 u32 32),Z924,Z924⟩,⟨Z1969,(R Z5705 u62 62),Z1969,Z1969⟩,⟨Z2770,(R (R Z7333 u16 16) u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u100 Z180 100),Z4092,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5017 u32 32),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2176,(R Z5869 u62 62),Z2176,Z2176⟩,⟨(R Z2891 u128 128),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4450 u26 26),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1343,Z5403,Z1343,Z1343⟩,⟨(R u109 Z2327 109),Z6506,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7809,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z573,Z4691,Z573,Z573⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5592 u26 26),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6995 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z985 u87 87),Z4895,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2021,(R Z5774 u32 32),Z2021,Z2021⟩,⟨Z2790,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),Z4284,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1150 23),Z5044,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u43 Z2221 43),Z6054,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2976,(R Z7592 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z396,Z4494,Z396,Z396⟩,⟨Z1386,(R (R Z5435 u22 22) u26 26),Z1386,Z1386⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6634,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z614 u92 92),Z4735,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1807 u36 36),(R Z5629 u26 26),(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R u113 Z2617 113),(R Z7055 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z4951,Z1003,Z1003⟩,⟨Z2065,Z5825,Z2065,Z2065⟩,⟨Z2834,Z7429,Z2834,Z2834⟩⟩,⟨⟨Z292,(R Z4337 u22 22),Z292,Z292⟩,⟨(R u23 Z1174 23),(R Z5321 u22 22),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2242,(R Z6170 u16 16),Z2242,Z2242⟩,⟨Z2997,(R Z7647 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z466 14),(R Z4572 u32 32),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1434 u26 26) u32 32),(R (R Z5465 u22 22) u32 32),(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u49 Z2491 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u79 Z767 79),Z4793,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u100 Z1880 100),(R Z5649 u26 26),(R u100 Z1880 100),(R u100 Z1880 100)⟩,⟨(R u100 Z2670 100),(R Z7134 u92 92),(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3671⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,⟨Z1028,(R Z4986 u26 26),Z1028,Z1028⟩,⟨Z2090,Z5853,Z2090,Z2090⟩,⟨(R Z2862 u64 64),Z7501,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4363 u22 22) u62 62),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1248 u87 87),(R Z5361 u62 62),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2278 107),Z6358,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3045 107),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z512,Z4636,Z512,Z512⟩,⟨(R u79 Z1604 79),(R Z5494 u22 22),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u113 Z2520 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3395⟩,⟨⟨(R Z829 u78 78),(R (R Z4828 u26 26) u32 32),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u109 Z1918 109),Z5686,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R (R Z4866 u32 32) u62 62),Z933,Z933⟩,⟨Z1988,(R Z5762 u32 32),Z1988,Z1988⟩,⟨Z2774,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z184,Z4110,Z184,Z184⟩,⟨Z1127,Z5030,Z1127,Z1127⟩,⟨Z2202,Z5954,Z2202,Z2202⟩,⟨(R u113 Z2924 113),Z7567,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z382,(R Z4458 u26 26),Z382,Z382⟩,⟨(R (R Z1356 u92 92) u94 94),Z5408,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2331 45),Z6522,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7817 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z588 u16 16),Z4698,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1754 u36 36),(R (R Z5596 u26 26) u62 62),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨Z2574,(R (R Z7015 u64 64) u128 128),Z2574,Z2574⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R Z4899 u62 62),Z990,Z990⟩,⟨(R Z2044 u111 111),(R Z5778 u32 32),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u23 Z2794 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨Z247,Z4304,Z247,Z247⟩,⟨(R u23 Z1154 23),Z5048,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2225 43),Z6078,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2984,(R (R Z7617 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z401,Z4504,Z401,Z401⟩,⟨Z1401,(R (R Z5440 u22 22) u26 26),Z1401,Z1401⟩,⟨(R Z2456 u64 64),Z6674,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3211⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z4741 u32 32),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u107 Z1827 107),(R (R Z5636 u26 26) u62 62),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2637,(R (R Z7081 u64 64) u128 128),Z2637,Z2637⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3976,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1007,(R Z4958 u22 22),Z1007,Z1007⟩,⟨Z2078,Z5832,Z2078,Z2078⟩,⟨(R Z2838 u87 87),(R Z7448 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4346 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1211 23),(R (R Z5325 u22 22) u62 62),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u43 Z2248 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3009 43),Z7664,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z488,(R Z4576 u32 32),Z488,Z488⟩,⟨(R u30 (R u29 Z1470 29) 30),(R (R Z5469 u22 22) u32 32),(R u30 (R u29 Z1470 29) 30),(R u30 (R u29 Z1470 29) 30)⟩,⟨(R u113 Z2507 113),(R Z6819 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨(R (R u79 Z775 79) u111 111),(R Z4797 u62 62),(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R u100 Z1885 100),(R Z5664 u32 32),(R u100 Z1885 100),(R u100 Z1885 100)⟩,⟨(R u100 Z2674 100),Z7160,(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3682⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4040,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1037 u92 92),(R Z4990 u26 26),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u100 Z2094 100),Z5857,(R u100 Z2094 100),(R u100 Z2094 100)⟩,⟨Z2867,Z7507,Z2867,Z2867⟩⟩,⟨⟨Z356,(R Z4367 u22 22),Z356,Z356⟩,⟨Z1254,(R Z5376 u32 32),Z1254,Z1254⟩,⟨(R u45 Z2307 45),Z6386,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3067,(R (R Z7711 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u43 Z532 43),Z4656,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5498 u22 22),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2524 49),(R Z6929 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4835 u26 26),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),Z5693,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z7295 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z953 23),Z4883,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1993,(R (R Z5766 u32 32) u62 62),Z1993,Z1993⟩,⟨Z2778,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z188,Z4120,Z188,Z188⟩,⟨Z1137,(R Z5034 u62 62),Z1137,Z1137⟩,⟨Z2206,Z5982,Z2206,Z2206⟩,⟨(R u113 Z2937 113),(R Z7578 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z386,(R (R Z4464 u26 26) u62 62),Z386,Z386⟩,⟨Z1361,Z5412,Z1361,Z1361⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6558 u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 Z3139 109),(R (R Z7841 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z592,Z4708,Z592,Z592⟩,⟨(R u100 Z1771 100),(R (R Z5611 u26 26) u32 32),(R u100 Z1771 100),(R u100 Z1771 100)⟩,⟨(R u113 Z2602 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,(R Z4903 u62 62),Z994,Z994⟩,⟨Z2051,(R Z5782 u32 32),Z2051,Z2051⟩,⟨(R u23 Z2807 23),Z7399,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4320 u22 22) u26 26),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u23 Z1160 23),(R Z5052 u62 62),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2230 107),Z6090,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2989,(R (R Z7626 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z406,(R Z4564 u32 32),Z406,Z406⟩,⟨(R Z1409 u92 92),(R Z5446 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6732 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4747,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u100 Z1867 100),(R (R Z5641 u26 26) u62 62),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2659,(R Z7108 u92 92),Z2659,Z2659⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3992 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1014,(R Z4962 u22 22),Z1014,Z1014⟩,⟨(R u100 Z2082 100),(R Z5837 u62 62),(R u100 Z2082 100),(R u100 Z2082 100)⟩,⟨Z2844,(R (R Z7482 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u23 Z306 23),(R Z4351 u22 22),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1240,(R Z5344 u26 26),Z1240,Z1240⟩,⟨(R u107 (R u100 Z2270 100) 107),(R (R Z6253 u16 16) u92 92),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨(R u107 Z3028 107),Z7675,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z500,(R (R Z4582 u32 32) u62 62),Z500,Z500⟩,⟨(R u29 Z1477 29),(R Z5483 u22 22),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),(R Z6843 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3339⟩,⟨⟨(R u79 Z810 79),(R (R Z4803 u22 22) u32 32),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u100 Z1889 100),(R Z5668 u32 32),(R u100 Z1889 100),(R u100 Z1889 100)⟩,⟨(R u49 Z2687 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3708⟩⟩,⟨⟨⟨Z172,(R Z4062 u22 22),Z172,Z172⟩,⟨(R Z1041 u92 92),Z4998,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5861,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2876,Z7514,Z2876,Z2876⟩⟩,⟨⟨Z363,(R (R Z4429 u26 26) u32 32),Z363,Z363⟩,⟨Z1284,(R (R Z5380 u32 32) u62 62),Z1284,Z1284⟩,⟨(R u109 Z2315 109),(R Z6454 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3077 u64 64),(R (R Z7732 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4674,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5502 u22 22),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2530 49),Z6953,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3437⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4843,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1955,Z5697,Z1955,Z1955⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z7308 u16 16),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3769,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z921,Z4848,Z921,Z921⟩,⟨Z1965,Z5702,Z1965,Z1965⟩,⟨Z2762,(R Z7320 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u100 Z177 100),(R Z4082 u32 32),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5014 u32 32),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2155,(R Z5866 u62 62),Z2155,Z2155⟩,⟨(R Z2888 u128 128),(R Z7523 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4440 u26 26),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1306 u93 93),Z5396,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 Z2324 109),Z6486,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7759 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4688 u62 62),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5507 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),Z6979,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,(R Z4892 u62 62),Z972,Z972⟩,⟨Z2017,(R Z5771 u32 32),Z2017,Z2017⟩,⟨Z2785,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z226 65),Z4266,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1146 u94 94),Z5041,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u43 Z2216 43),(R (R Z6026 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2968 u26 26) u62 62),Z7585,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z391,Z4488,Z391,Z391⟩,⟨Z1383,(R Z5417 u62 62),Z1383,Z1383⟩,⟨(R u109 Z2361 109),Z6614,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3201,(R (R Z7852 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z609,(R Z4724 u62 62),Z609,Z609⟩,⟨Z1784,(R (R Z5616 u26 26) u32 32),Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z4948,Z999,Z999⟩,⟨Z2059,(R Z5787 u32 32),Z2059,Z2059⟩,⟨Z2821,Z7412,Z2821,Z2821⟩⟩,⟨⟨Z285,(R (R Z4330 u22 22) u32 32),Z285,Z285⟩,⟨(R u23 Z1170 23),(R (R Z5314 u22 22) u26 26),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u107 Z2239 107),(R Z6130 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2994,Z7640,Z2994,Z2994⟩⟩,⟨⟨Z455,(R Z4569 u32 32),Z455,Z455⟩,⟨Z1422,(R Z5451 u22 22),Z1422,Z1422⟩,⟨(R (R Z2484 u111 111) u128 128),Z6779,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u79 Z756 79),Z4787,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u100 Z1877 100),(R Z5646 u26 26),(R u100 Z1877 100),(R u100 Z1877 100)⟩,⟨Z2665,(R (R Z7127 u64 64) u128 128),Z2665,Z2665⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4010 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1022,(R (R Z4981 u26 26) u32 32),Z1022,Z1022⟩,⟨(R u100 Z2087 100),(R Z5848 u62 62),(R u100 Z2087 100),(R u100 Z2087 100)⟩,⟨Z2856,Z7493,Z2856,Z2856⟩⟩,⟨⟨(R u79 Z331 79),(R Z4360 u22 22),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1245,(R Z5351 u26 26),Z1245,Z1245⟩,⟨(R u107 Z2275 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3041 107),(R (R Z7686 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z508 u78 78),Z4626,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1585 29),(R Z5491 u22 22),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2516 113),(R Z6891 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3373⟩,⟨⟨Z821,(R (R Z4811 u22 22) u62 62),Z821,Z821⟩,⟨(R u45 Z1904 45),Z5682,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2712 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R Z4863 u32 32),Z926,Z926⟩,⟨Z1972,Z5706,Z1972,Z1972⟩,⟨Z2771,(R Z7338 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z181,Z4100,Z181,Z181⟩,⟨Z1122,(R Z5018 u32 32),Z1122,Z1122⟩,⟨Z2177,Z5870,Z2177,Z2177⟩,⟨(R Z2892 u128 128),(R (R Z7545 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4452 u26 26),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1353,Z5404,Z1353,Z1353⟩,⟨(R (R u109 Z2328 109) u111 111),Z6510,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7811 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z579,Z4692,Z579,Z579⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5593 u26 26),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6997 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R Z4896 u62 62),Z986,Z986⟩,⟨Z2032,(R Z5775 u32 32),Z2032,Z2032⟩,⟨(R u23 Z2791 23),(R Z7383 u16 16),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u65 Z237 65),Z4295,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1151 23),(R Z5045 u62 62),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2222 43),Z6058,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2978,(R Z7594 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z397,Z4496,Z397,Z397⟩,⟨Z1397,(R (R Z5437 u22 22) u26 26),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6638,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z615 u92 92),(R Z4736 u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 (R u100 Z1815 100) 107),(R (R Z5630 u26 26) u62 62),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,⟨Z2626,(R Z7056 u16 16),Z2626,Z2626⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R (R Z4953 u22 22) u26 26),Z1004,Z1004⟩,⟨Z2069,(R Z5826 u62 62),Z2069,Z2069⟩,⟨(R Z2835 u87 87),Z7436,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4338 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1201,(R Z5322 u22 22),Z1201,Z1201⟩,⟨(R u43 Z2243 43),Z6178,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2998,(R Z7648 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u14 Z470 14),(R Z4573 u32 32),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R (R Z1435 u26 26) u32 32),(R (R Z5466 u22 22) u32 32),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R u49 Z2501 49),Z6794,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3317⟩,⟨⟨(R (R u79 Z772 79) u111 111),Z4794,(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨(R u100 Z1882 100),(R (R Z5650 u26 26) u62 62),(R u100 Z1882 100),(R u100 Z1882 100)⟩,⟨(R u100 Z2671 100),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3672⟩⟩,⟨⟨⟨Z146,Z4028,Z146,Z146⟩,⟨Z1031,(R Z4987 u26 26),Z1031,Z1031⟩,⟨Z2091,Z5854,Z2091,Z2091⟩,⟨(R Z2864 u64 64),(R Z7502 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4364 u22 22) u62 62),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1250 u87 87),Z5362,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u45 Z2299 45),(R Z6362 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3047,Z7706,Z3047,Z3047⟩⟩,⟨⟨(R u43 Z516 43),Z4640,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1605,(R Z5495 u22 22),Z1605,Z1605⟩,⟨(R u113 Z2521 113),(R Z6918 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4832 u26 26),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1924 109),Z5688,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R Z4867 u32 32),Z934,Z934⟩,⟨Z1990,(R Z5763 u32 32),Z1990,Z1990⟩,⟨Z2775,(R (R Z7343 u16 16) u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u100 Z185 100),Z4112,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1128,Z5031,Z1128,Z1128⟩,⟨Z2203,Z5962,Z2203,Z2203⟩,⟨(R u113 Z2928 113),Z7570,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z383,(R Z4460 u26 26),Z383,Z383⟩,⟨(R Z1358 u94 94),Z5409,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6530 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7831 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z589,Z4700,Z589,Z589⟩,⟨(R u100 Z1768 100),(R Z5597 u26 26),(R u100 Z1768 100),(R u100 Z1768 100)⟩,⟨(R u49 Z2576 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z4900,Z991,Z991⟩,⟨(R Z2047 u111 111),(R Z5779 u32 32),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2795,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u14 Z249 14),(R Z4308 u62 62),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u23 Z1155 23),(R Z5049 u62 62),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2226 107),Z6082,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2985,Z7618,Z2985,Z2985⟩⟩,⟨⟨Z402,(R Z4508 u62 62),Z402,Z402⟩,⟨Z1404,(R (R (R Z5441 u22 22) u26 26) u62 62),Z1404,Z1404⟩,⟨(R Z2457 u16 16),(R (R Z6686 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 (R u79 Z659 79) 109),Z4743,(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u107 Z1828 107),(R Z5638 u26 26),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2639,Z7092,Z2639,Z2639⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3988,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1008,(R Z4959 u22 22),Z1008,Z1008⟩,⟨Z2079,(R Z5833 u62 62),Z2079,Z2079⟩,⟨(R Z2839 u87 87),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4348 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1220,(R Z5326 u22 22),Z1220,Z1220⟩,⟨(R u43 Z2249 43),(R Z6241 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3011 43),(R (R Z7666 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z489,(R Z4578 u32 32),Z489,Z489⟩,⟨(R u30 (R u29 Z1471 29) 30),(R (R Z5470 u22 22) u32 32),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u113 Z2508 113),Z6824,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3327⟩,⟨⟨(R (R u79 Z776 79) u111 111),Z4798,(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨(R u100 Z1886 100),(R Z5665 u32 32),(R u100 Z1886 100),(R u100 Z1886 100)⟩,⟨Z2676,(R (R Z7169 u64 64) u128 128),Z2676,Z2676⟩,Z3684⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4044 u62 62),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1038,(R Z4992 u32 32),Z1038,Z1038⟩,⟨Z2095,(R Z5858 u62 62),Z2095,Z2095⟩,⟨Z2870,Z7509,Z2870,Z2870⟩⟩,⟨⟨Z357,(R Z4368 u22 22),Z357,Z357⟩,⟨(R u29 Z1266 29),(R Z5377 u32 32),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2309 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3073 u64 64),Z7718,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4664,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1659,(R Z5499 u22 22),Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4836 u26 26) u62 62),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z5694,Z1943,Z1943⟩,⟨Z2731,(R (R Z7297 u16 16) u92 92),Z2731,Z2731⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z954 23),(R Z4887 u62 62),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1994,(R Z5767 u32 32),Z1994,Z1994⟩,⟨Z2779,(R (R Z7354 u16 16) u92 92),Z2779,Z2779⟩⟩,⟨⟨Z194,(R Z4254 u22 22),Z194,Z194⟩,⟨Z1140,Z5035,Z1140,Z1140⟩,⟨(R u43 Z2210 43),Z5986,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2942,Z7580,Z2942,Z2942⟩⟩,⟨⟨Z387,(R Z4468 u26 26),Z387,Z387⟩,⟨Z1362,(R Z5413 u62 62),Z1362,Z1362⟩,⟨(R u109 Z2356 109),(R Z6562 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3143 109),(R (R Z7842 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z596,Z4712,Z596,Z596⟩,⟨(R u100 Z1772 100),(R (R Z5612 u26 26) u32 32),(R u100 Z1772 100),(R u100 Z1772 100)⟩,⟨(R u113 Z2603 113),Z7027,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R Z4937 u22 22),Z995,Z995⟩,⟨Z2052,(R Z5783 u32 32),Z2052,Z2052⟩,⟨Z2815,Z7400,Z2815,Z2815⟩⟩,⟨⟨(R u14 Z265 14),(R Z4321 u22 22),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u23 Z1161 23),Z5053,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2232 107),Z6094,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2990,(R (R Z7629 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z429 u13 13),(R Z4565 u32 32),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1410 u92 92),(R Z5447 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2476,(R (R Z6763 u64 64) u128 128),Z2476,Z2476⟩,Z3237⟩,⟨⟨(R u79 Z751 79),Z4748,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1869 100),(R Z5642 u26 26),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 Z2660 100),Z7110,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3998 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,(R Z4963 u22 22),Z1016,Z1016⟩,⟨Z2083,(R Z5841 u62 62),Z2083,Z2083⟩,⟨Z2847,(R (R Z7487 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u23 Z310 23),(R Z4352 u22 22),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1241,(R Z5346 u26 26),Z1241,Z1241⟩,⟨(R u107 Z2271 107),(R (R Z6254 u16 16) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3031 107),(R (R Z7677 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z501,(R (R Z4583 u32 32) u62 62),Z501,Z501⟩,⟨(R u29 Z1479 29),(R Z5484 u22 22),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3351⟩,⟨⟨(R u79 Z811 79),(R Z4807 u22 22),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1890,(R Z5669 u32 32),Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R (R Z7214 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3710⟩⟩,⟨⟨⟨Z173,(R Z4064 u22 22),Z173,Z173⟩,⟨Z1042,Z4999,Z1042,Z1042⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5862 u62 62),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2878,Z7516,Z2878,Z2878⟩⟩,⟨⟨Z365,(R (R Z4430 u26 26) u32 32),Z365,Z365⟩,⟨(R Z1301 u93 93),(R Z5381 u32 32),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 Z2316 109),Z6466,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4676,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5503 u22 22),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3439⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4844,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1956,Z5698,Z1956,Z1956⟩,⟨(R Z2757 u22 22),(R (R Z7310 u16 16) u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3773,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z922,(R Z4860 u32 32),Z922,Z922⟩,⟨Z1966,(R Z5703 u62 62),Z1966,Z1966⟩,⟨Z2768,(R Z7324 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z178,(R Z4083 u32 32),Z178,Z178⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5015 u32 32),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2169,Z5867,Z2169,Z2169⟩,⟨Z2889,(R Z7525 u92 92),Z2889,Z2889⟩⟩,⟨⟨(R Z375 u16 16),(R Z4444 u26 26),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1341,Z5399,Z1341,Z1341⟩,⟨(R u109 Z2325 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z565,Z4689,Z565,Z565⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5508 u22 22) u62 62),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z983 u87 87),Z4893,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2018,(R (R Z5772 u32 32) u62 62),Z2018,Z2018⟩,⟨Z2787,(R Z7374 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),Z4268,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u94 94),Z5042,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u43 Z2217 43),Z6034,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7587 u64 64) u128 128),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z394,Z4490,Z394,Z394⟩,⟨Z1384,(R (R Z5431 u22 22) u26 26),Z1384,Z1384⟩,⟨(R u109 Z2363 109),Z6618,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z612 u92 92),Z4728,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u43 Z1801 43),(R Z5626 u26 26),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2614 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,Z4949,Z1000,Z1000⟩,⟨Z2063,(R (R Z5788 u32 32) u62 62),Z2063,Z2063⟩,⟨Z2827,(R (R Z7422 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z286,(R (R Z4331 u22 22) u32 32),Z286,Z286⟩,⟨(R u23 Z1172 23),(R Z5315 u22 22),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u107 Z2240 107),Z6142,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2995,(R Z7644 u92 92),Z2995,Z2995⟩⟩,⟨⟨Z459,(R Z4570 u32 32),Z459,Z459⟩,⟨Z1423,(R (R Z5452 u22 22) u62 62),Z1423,Z1423⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z6783 u92 92),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u79 Z758 79),(R Z4789 u32 32),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u100 Z1878 100),(R Z5647 u26 26),(R u100 Z1878 100),(R u100 Z1878 100)⟩,⟨(R u100 Z2666 100),(R Z7131 u92 92),(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R Z4983 u26 26),Z1025,Z1025⟩,⟨(R u100 Z2088 100),Z5851,(R u100 Z2088 100),(R u100 Z2088 100)⟩,⟨Z2859,Z7498,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4361 u22 22) u62 62),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1246,(R Z5353 u32 32),Z1246,Z1246⟩,⟨(R u107 (R u100 Z2276 100) 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨(R u107 Z3042 107),(R (R Z7687 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4628,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z5492 u22 22) u62 62),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2518 113),Z6906,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3392⟩,⟨⟨Z822,(R Z4812 u22 22),Z822,Z822⟩,⟨(R u45 Z1910 45),Z5683,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨(R u113 Z2713 113),Z7269,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R Z4864 u32 32),Z927,Z927⟩,⟨Z1981,(R Z5707 u62 62),Z1981,Z1981⟩,⟨Z2772,(R Z7339 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u100 Z182 100),Z4104,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1124,(R (R Z5019 u32 32) u62 62),Z1124,Z1124⟩,⟨Z2178,(R Z5871 u62 62),Z2178,Z2178⟩,⟨(R u49 Z2902 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4454 u26 26),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5406 u62 62),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2329,Z6514,Z2329,Z2329⟩,⟨Z3105,(R (R Z7814 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z586 u16 16),Z4694,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1731,(R Z5594 u26 26),Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z988 u87 87),Z4897,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2038,(R Z5776 u32 32),Z2038,Z2038⟩,⟨Z2792,(R Z7385 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z239 65),Z4296,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1152 23),Z5046,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2223 43),(R Z6062 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2979,Z7607,Z2979,Z2979⟩⟩,⟨⟨Z398,Z4498,Z398,Z398⟩,⟨Z1398,(R (R Z5438 u22 22) u26 26),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6658,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z616 u92 92),(R Z4738 u26 26),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u107 (R u100 Z1818 100) 107),(R Z5631 u26 26),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,⟨Z2628,(R Z7065 u16 16),Z2628,Z2628⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R Z4954 u22 22),Z1005,Z1005⟩,⟨(R u100 Z2076 100),Z5827,(R u100 Z2076 100),(R u100 Z2076 100)⟩,⟨(R Z2836 u87 87),(R (R Z7443 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4340 u22 22),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1207 23),(R Z5323 u22 22),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2245 43),Z6186,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,(R Z7649 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z472 14),(R Z4574 u32 32),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u30 (R u29 Z1467 29) 30),(R (R Z5467 u22 22) u32 32),(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u49 Z2505 49),(R Z6796 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3319⟩,⟨⟨(R (R u79 Z773 79) u111 111),Z4795,(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨(R u100 Z1883 100),(R Z5651 u26 26),(R u100 Z1883 100),(R u100 Z1883 100)⟩,⟨Z2672,Z7146,Z2672,Z2672⟩,Z3675⟩⟩,⟨⟨⟨Z152,Z4032,Z152,Z152⟩,⟨Z1034,(R Z4988 u26 26),Z1034,Z1034⟩,⟨(R u100 Z2092 100),(R Z5855 u62 62),(R u100 Z2092 100),(R u100 Z2092 100)⟩,⟨(R Z2865 u64 64),Z7504,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z353,(R Z4365 u22 22),Z353,Z353⟩,⟨(R Z1252 u87 87),(R Z5374 u32 32),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u45 Z2300 45),Z6374,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3052,Z7707,Z3052,Z3052⟩⟩,⟨⟨(R u43 Z521 43),(R Z4644 u62 62),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u79 Z1608 79),(R Z5496 u22 22),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨Z2522,(R (R Z6922 u16 16) u92 92),Z2522,Z2522⟩,Z3401⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4833 u26 26),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1925 109),Z5689,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4876,Z936,Z936⟩,⟨Z1991,(R Z5764 u32 32),Z1991,Z1991⟩,⟨Z2776,(R Z7345 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u100 Z186 100),(R Z4114 u62 62),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1133,Z5032,Z1133,Z1133⟩,⟨Z2204,(R Z5966 u16 16),Z2204,Z2204⟩,⟨(R u113 Z2930 113),Z7572,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z384,(R (R Z4461 u26 26) u62 62),Z384,Z384⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5410 u62 62),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2334 45),(R Z6542 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3134 109),(R (R Z7836 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4702 u62 62),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u100 Z1769 100),(R (R Z5609 u26 26) u32 32),(R u100 Z1769 100),(R u100 Z1769 100)⟩,⟨(R u49 Z2578 49),Z7022,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R Z4901 u62 62),Z992,Z992⟩,⟨(R Z2048 u111 111),(R Z5780 u32 32),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u23 Z2796 23),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u14 Z256 14),Z4312,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u23 Z1158 23),Z5050,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2228 107),Z6086,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2987,Z7620,Z2987,Z2987⟩⟩,⟨⟨Z404,(R Z4558 u32 32),Z404,Z404⟩,⟨(R Z1407 u92 92),(R (R Z5442 u22 22) u26 26),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6690,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z4745,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u107 Z1830 107),(R Z5639 u26 26),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2646,(R (R Z7094 u64 64) u128 128),Z2646,Z2646⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3989 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,(R Z4960 u22 22),Z1009,Z1009⟩,⟨(R u100 Z2080 100),Z5834,(R u100 Z2080 100),(R u100 Z2080 100)⟩,⟨Z2840,(R (R Z7467 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z300,(R Z4349 u22 22),Z300,Z300⟩,⟨Z1238,(R Z5340 u26 26),Z1238,Z1238⟩,⟨(R u43 Z2252 43),(R Z6246 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3016 43),Z7668,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z495,(R Z4580 u32 32),Z495,Z495⟩,⟨(R u30 (R u29 Z1473 29) 30),(R (R (R Z5471 u22 22) u32 32) u62 62),(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u113 Z2509 113),(R Z6840 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3328⟩,⟨⟨(R u79 Z808 79),(R (R Z4800 u22 22) u26 26),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u100 Z1887 100),(R Z5666 u32 32),(R u100 Z1887 100),(R u100 Z1887 100)⟩,⟨Z2681,(R (R Z7171 u64 64) u128 128),Z2681,Z2681⟩,Z3686⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4046,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1039 u92 92),Z4996,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2099,Z5859,Z2099,Z2099⟩,⟨Z2872,(R (R Z7511 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z359,(R Z4422 u26 26),Z359,Z359⟩,⟨(R u29 Z1267 29),(R Z5378 u32 32),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6446 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3075 u64 64),(R (R Z7722 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R Z4668 u62 62),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5500 u22 22),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2528 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4837 u26 26),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1947,Z5695,Z1947,Z1947⟩,⟨Z2734,(R Z7302 u16 16),Z2734,Z2734⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,Z4889,Z960,Z960⟩,⟨Z1995,(R Z5768 u32 32),Z1995,Z1995⟩,⟨Z2780,(R (R Z7356 u16 16) u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z201 1),(R Z4256 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1142 u94 94),Z5037,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u43 Z2212 43),Z6002,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,Z7582,Z2946,Z2946⟩⟩,⟨⟨Z388,(R Z4474 u32 32),Z388,Z388⟩,⟨Z1365,Z5414,Z1365,Z1365⟩,⟨(R u109 Z2357 109),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3145 109),(R (R Z7845 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z602,(R Z4716 u62 62),Z602,Z602⟩,⟨Z1774,(R (R Z5613 u26 26) u32 32),Z1774,Z1774⟩,⟨(R u113 Z2604 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R Z4939 u26 26),Z996,Z996⟩,⟨Z2053,(R (R Z5784 u32 32) u62 62),Z2053,Z2053⟩,⟨Z2816,(R Z7401 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R Z270 u22 22),(R Z4322 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u23 Z1164 23),(R Z5054 u62 62),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2233 107),(R (R Z6098 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2991,(R (R Z7631 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z434 65),(R Z4566 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),(R Z5448 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2479,(R (R Z6769 u16 16) u92 92),Z2479,Z2479⟩,Z3248⟩,⟨⟨(R u79 Z752 79),(R Z4749 u62 62),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1873 100),(R Z5643 u26 26),(R u100 Z1873 100),(R u100 Z1873 100)⟩,⟨(R u100 Z2662 100),Z7115,(R u100 Z2662 100),(R u100 Z2662 100)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4000 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,(R (R Z4964 u22 22) u62 62),Z1018,Z1018⟩,⟨Z2084,Z5842,Z2084,Z2084⟩,⟨Z2850,(R (R Z7488 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u23 Z316 23),(R Z4354 u22 22),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1242,(R Z5347 u26 26),Z1242,Z1242⟩,⟨(R u107 Z2272 107),(R Z6266 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3033 107),Z7678,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z505,(R (R Z4584 u32 32) u62 62),Z505,Z505⟩,⟨(R u29 (R Z1492 u13 13) 29),(R Z5485 u22 22),(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u113 Z2513 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3352⟩,⟨⟨(R u79 Z812 79),(R Z4808 u22 22),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u45 Z1892 45),(R (R Z5670 u32 32) u62 62),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2693 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4072 u26 26),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R Z5000 u62 62),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5863,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2879,Z7517,Z2879,Z2879⟩⟩,⟨⟨Z366,(R (R Z4431 u26 26) u32 32),Z366,Z366⟩,⟨(R Z1302 u93 93),Z5392,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 Z2317 109),Z6470,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3080,(R Z7754 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z554 107),Z4680,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5504 u22 22) u62 62),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),Z6960,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3451⟩,⟨⟨(R Z906 u22 22),Z4845,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1959,Z5699,Z1959,Z1959⟩,⟨(R (R Z2758 u22 22) u62 62),(R Z7315 u16 16),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32997 ok32997)
