import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s27816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 128105521160329) (lf 6420178589958019465240) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013001) (lf 15838576735) (lf 119311039013001) (lf 119311039013001)) (lf 16040943819)) (node (node (lf 110511187370117) (lf 12214362166) (lf 110511187370117) (lf 110511187370117)) (node (lf 132503030849705) (lf 9371729702649489375262) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178579145) (lf 9002812830075578630164) (lf 132505178579145) (lf 132505178579145)) (lf 9445818464107210014928)) (node (node (lf 10671562903) (lf 900827140340645946) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 9371873823335123632168) (lf 4362543145) (lf 4362543145)) (node (lf 778333) (lf 8560226090190170095654) (lf 778333) (lf 778333)) (lf 17114816747)) (node (node (lf 303109) (lf 11275272232) (lf 303109) (lf 303109)) (node (lf 11806492703664705568816) (lf 131954281218112) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990851) (lf 17180917822) (lf 1990851) (lf 1990851)) (lf 3359007))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 3288686629) (lf 7600878297068635340824) (lf 3288686629) (lf 3288686629)) (node (lf 13893197963) (lf 9445471630853560107016) (lf 13893197963) (lf 13893197963)) (lf 1957999)) (node (node (lf 11476787339) (lf 15033983072) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 9371783745845017919518) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632900) (lf 7674593222366639472676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852679253)) (node (node (lf 101715094462613) (lf 1144026468625399884) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717040758936) (lf 864786794020339758) (lf 101717040758936) (lf 101717040758936)) (node (lf 2056395) (lf 97868346441776) (lf 2056395) (lf 2056395)) (lf 115457138711704186634747998)) (node (node (lf 96218610196615) (lf 116560447045686) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 9371954912317672259668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 134156257230956) (lf 15638241445) (lf 15638241445)) (lf 3375413))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 34637770743847) (lf 7527172385566955733016) (lf 34637770743847) (lf 34637770743847)) (node (lf 14832738501) (lf 129751499767816) (lf 14832738501) (lf 14832738501)) (lf 140203907735727)) (node (node (lf 96217938911371) (lf 83570937061400) (lf 96217938911371) (lf 96217938911371)) (node (lf 1387172460662915092) (lf 9371900839435329765406) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 974871) (lf 8560118002699601379364) (lf 974871) (lf 974871)) (lf 8121147495)) (node (node (lf 1532059) (lf 102264782405656) (lf 1532059) (lf 1532059)) (node (lf 35738356244527) (lf 1080973873946099766) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810637) (lf 101167015591986) (lf 1810637) (lf 1810637)) (lf 70927023611969)) (node (node (lf 31338833174537) (lf 116561118134336) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 1098959680724262932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911015) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 1144046256949018648) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 9529966606) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419363561)) (node (node (lf 1220629) (lf 1008898686447255592) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 1080966176425066536) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 96768163708966) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 66528306077753)) (node (node (lf 999886538786652302) (lf 112160789856286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672815) (lf 1080980471284400186) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564909264) (lf 134152767569976) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293443)) (node (node (lf 128104447402149) (lf 13691191372) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 11811840048) (lf 57729259970569) (lf 57729259970569)) (lf 1080992019110461640) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 8560118005452542083208) (lf 7526983234382605828120) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 16376389748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9224444023324234301610)) (node (node (lf 900812293645844612) (lf 13087752250) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131953275027624) (lf 7527091324072197799966) (lf 131953275027624) (lf 131953275027624)) (node (lf 1080978823360118984) (lf 9932619796) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 9445818464106941382832)) (node (node (lf 12282159251) (lf 1144016570873266234) (lf 12282159251) (lf 12282159251)) (node (lf 8120639513) (lf 1008898683561574440) (lf 8120639513) (lf 8120639513)) (node (lf 679963) (lf 97867943788586) (lf 679963) (lf 679963)) (lf 1144052310303654074)) (node (node (lf 1026913085091496068) (lf 105564793733166) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17181450424) (lf 1080976074177347656) (lf 17181450424) (lf 17181450424)) (node (lf 1876069) (lf 130855037943876) (lf 1876069) (lf 1876069)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 164933992316970) (lf 819738703118647320) (lf 164933992316970) (lf 164933992316970)) (node (lf 59928551710789) (lf 93467615510536) (lf 59928551710789) (lf 59928551710789)) (lf 13503584176538450182222)) (node (node (lf 1679499) (lf 1966275) (lf 1679499) (lf 1679499)) (node (lf 3825623077) (lf 9371810767442782191646) (lf 3825623077) (lf 3825623077)) (node (lf 134704738771093) (lf 9445498667844487168036) (lf 134704738771093) (lf 134704738771093)) (lf 66528306045013)) (node (node (lf 119309428007049) (lf 1144030866671910996) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576115755) (lf 1008901982096457774) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810525) (lf 107763951239216) (lf 1810525) (lf 1810525)) (lf 141304358953199)) (node (node (lf 8486322024707362447522) (lf 139650191573046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 1144046261780856928) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 140753863966836) (lf 16443547845) (lf 16443547845)) (lf 3522869))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585067) (lf 7822338305145354944536) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 9445615746041636225032) (lf 1695823) (lf 1695823)) (lf 140203773452463)) (node (node (lf 113811198697607) (lf 1144021517937393688) (lf 113811198697607) (lf 113811198697607)) (node (lf 31339772698647) (lf 6715398561528040243240) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777863) (lf 107763145932836) (lf 1777863) (lf 1777863)) (lf 8523800631)) (node (node (lf 12550627475) (lf 113259898847256) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 1080980471015964726) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 114361155321906) (lf 778271) (lf 778271)) (lf 70926620958785)) (node (node (lf 26940786647049) (lf 139650862661696) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 14161313828) (lf 15503843527) (lf 15503843527)) (lf 1908841) (lf 3178821))) (node (node (node (lf 1122313) (lf 1335363) (lf 1122313) (lf 1122313)) (node (lf 792729753094504590) (lf 7084306415907579953182) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 53331750412365) (lf 130851414065166) (lf 53331750412365) (lf 53331750412365)) (lf 141303419363505)) (node (node (lf 10268876947) (lf 864791194952532022) (lf 10268876947) (lf 10268876947)) (node (lf 1107986675685277846) (lf 7600923341861002149928) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8120901717) (lf 101166210285606) (lf 8120901717) (lf 8120901717)) (lf 113643749955258445950812216)) (node (node (lf 6510092313) (lf 16107421726) (lf 6510092313) (lf 6510092313)) (node (lf 96114251527134608856825886) (lf 9371954898024021098554) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892581) (lf 9002893914660080746552) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 101716168335497) (lf 16107814990) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 1044957720908464176) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1080992019110232232) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 9371657641756916432920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443753096) (lf 17181696128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057873101)) (node (node (lf 2885804043) (lf 13423370312) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 819742001653530654) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 140747421515796) (lf 696403) (lf 696403)) (lf 16577896691)) (node (node (lf 6715326495144419672198) (lf 1008911880586788928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94300641436780481776779288) (lf 6863008546213539004462) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1810635) (lf 114360618450986) (lf 1810635) (lf 1810635)) (lf 1711438235333197932)) (node (node (lf 30239321546759) (lf 116559910174766) (lf 30239321546759) (lf 30239321546759)) (node (lf 565315) (lf 1080987069293789256) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 129756331606096) (lf 7047258149) (lf 7047258149)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349391) (lf 7600896311467144855576) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249052440094493458500) (lf 101164197019656) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 13503584176538181550126)) (node (node (lf 43432789794827) (lf 17046986878) (lf 43432789794827) (lf 43432789794827)) (node (lf 7852154917) (lf 900806794946347038) (lf 7852154917) (lf 7852154917)) (node (lf 8117540287063797563540) (lf 8560081973902582349860) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443654372)) (node (node (lf 7969822186296669536392) (lf 123158389522528) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001260109995) (lf 7084387493895012302902) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 130853695766576) (lf 6241820749) (lf 6241820749)) (lf 1153061708850118878)) (node (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 1004393985495842824) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 9445831951809099235396) (lf 7449944167) (lf 7449944167)) (lf 3522871))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 7822347312344609701912) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 90169483231246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8855513644349823500462)) (node (node (lf 927837190347636870) (lf 954870333990141982) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93694038668630720082395158) (lf 6863008542915004121128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023635) (lf 130852890460196) (lf 2023635) (lf 2023635)) (lf 17114783975)) (node (node (lf 14765211796) (lf 10201530392) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956063) (lf 9371954895824997842998) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 140749434781746) (lf 1826975) (lf 1826975)) (lf 141303419248833)) (node (node (lf 57727112224777) (lf 123158724870216) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 1153044111160246308) (lf 44535120453701) (lf 44535120453701)) (lf 108807751456828358694338600) (lf 3342661))) (node (node (node (lf 9740205152082650513412) (lf 10940039198) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071953480082833550) (lf 756691606870229022) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1513262256791076940) (lf 9445831922122285285390) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 132507057856689)) (node (node (lf 117108257235077) (lf 1008906383028650038) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543159) (lf 864783495485456424) (lf 4362543159) (lf 4362543159)) (node (lf 8120901705) (lf 107763280150566) (lf 8120901705) (lf 8120901705)) (lf 2056315)) (node (node (lf 352291) (lf 100066832859176) (lf 352291) (lf 352291)) (node (lf 70922862583865) (lf 8265060184905422045248) (lf 70922862583865) (lf 70922862583865)) (node (lf 1876131) (lf 9445795916415010439224) (lf 1876131) (lf 1876131)) (lf 3490059)) (node (node (lf 97318121808009) (lf 14228062292) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035271) (lf 1826878) (lf 128107132035271) (lf 128107132035271)) (lf 7315742795) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 1080959578281459736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99740291179273090748661770) (lf 6125057697579801018376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1080994218402152652)) (node (node (lf 1269899) (lf 14228676692) (lf 1269899) (lf 1269899)) (node (lf 102816619585683) (lf 7527109338470707314718) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990867) (lf 9445831925420820168724) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 31337759285257) (lf 1144019869408149568) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288604825) (lf 9371783754641110941742) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826971) (lf 134151828045866) (lf 1826971) (lf 1826971)) (lf 1711438234930479196)) (node (node (lf 88859811084653856798556166) (lf 102266795671606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 1008918474770874444) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 130857453863016) (lf 6778560549) (lf 6778560549)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 837753101628162072) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 9127313416) (lf 130306155323589) (lf 130306155323589)) (lf 140203907735783)) (node (node (lf 9961593105863866925062) (lf 878288798956634136) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7852204053) (lf 9371864810638310735902) (lf 7852204053) (lf 7852204053)) (node (lf 778329) (lf 97867541135396) (lf 778329) (lf 778329)) (lf 16443539668)) (node (node (lf 3959676955) (lf 86871619387416) (lf 3959676955) (lf 3959676955)) (node (lf 137451504222362) (lf 8265006136212335362102) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101305037) (lf 1153018270220533808) (lf 15101305037) (lf 15101305037)) (lf 8658083937)) (node (node (lf 57727112241189) (lf 139650460008506) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 1044957718224109576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040927463) (lf 3440955))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221931) (lf 9371900836136794882072) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532684431) (lf 96766553096206) (lf 131405532684431) (lf 131405532684431)) (lf 132507192107241)) (node (node (lf 10134659219) (lf 89620801847326) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 819747499211669544) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 8560226089090658467876) (lf 1826967) (lf 1826967)) (lf 70926621139049)) (node (node (lf 86441664369572064459407374) (lf 100066161770526) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576082975) (lf 9371810782835944980538) (lf 34638576082975) (lf 34638576082975)) (node (lf 9445746397716005191888) (lf 114361557975096) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1157564758318907584)) (node (node (lf 57728185999369) (lf 113263388508236) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 1044957720237375526) (lf 57729259986953) (lf 57729259986953)) (lf 132506789404841) (lf 3457353))) (node (node (node (lf 92919001325703) (lf 11678277678) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737416622121) (lf 7379481342685233922078) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573321) (lf 9445498659048394145812) (lf 123709085573321) (lf 123709085573321)) (lf 141303419314385)) (node (node (lf 2080579607) (lf 1144014371850010678) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558553) (lf 8265060171711282511912) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 130853024677926) (lf 14564368537) (lf 14564368537)) (lf 1007675)) (node (node (lf 1466531) (lf 113260972589096) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 954868682172563520) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 15570108478) (lf 1892515) (lf 1892515)) (lf 3293455)) (node (node (lf 128104447385737) (lf 139653010145376) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 15570985064) (lf 114912455598217) (lf 114912455598217)) (lf 16846266603) (lf 3473749))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 6789194545579406164104) (lf 6715326495137909162008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035209) (lf 15839518828) (lf 128107132035209) (lf 128107132035209)) (lf 16040943787)) (node (node (lf 110512261243017) (lf 13087719478) (lf 110512261243017) (lf 110512261243017)) (node (lf 132504104607919) (lf 6863008537417445982238) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353741) (lf 101165002326036) (lf 132506252353741) (lf 132506252353741)) (lf 9445818464107210014896)) (node (node (lf 10268893319) (lf 954870335869190202) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 8265096200508301541416) (lf 4362543129) (lf 4362543129)) (node (lf 1007709) (lf 8781713119864653971494) (lf 1007709) (lf 1007709)) (lf 17114816699)) (node (node (lf 92370051022980) (lf 139649252048936) (lf 92370051022980) (lf 92370051022980)) (node (lf 141300197695665) (lf 1144046259633373248) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990819) (lf 114362363281476) (lf 1990819) (lf 1990819)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 7315267627) (lf 7822239225953552613400) (lf 7315267627) (lf 7315267627)) (node (lf 8634004080183119200394) (lf 6494001586253917896712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826438324303)) (node (node (lf 13624270987) (lf 1966115) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 7379562407478526738462) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762089264516544363790356) (lf 8560036937906308562980) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852679253)) (node (node (lf 101715094462601) (lf 1008922877850550356) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495894168) (lf 9371846805035894243374) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1663131) (lf 101166881374256) (lf 1663131) (lf 1663131)) (lf 115457138711704186634616894)) (node (node (lf 100617059360903) (lf 123157516910646) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 1144046260975550548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 140753327095916) (lf 16443613413) (lf 16443613413)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 7822320290746845429784) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906480325) (lf 130851011411976) (lf 15906480325) (lf 15906480325)) (lf 132507191861423)) (node (node (lf 113810124955787) (lf 89620399194136) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 1008893186003435550) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 9002839860469435924516) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121147447)) (node (node (lf 10671579283) (lf 105563317338136) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 8265060179407863906358) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 9002839868166017318962) (lf 794719) (lf 794719)) (lf 8658034785)) (node (node (lf 57728185999399) (lf 123158187999296) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 1004393987374891044) (lf 13893181639) (lf 13893181639)) (lf 16577781927) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 1143997876692516888) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 107761669537806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192074449)) (node (node (lf 5704425491) (lf 1008901984982138926) (lf 5704425491) (lf 5704425491)) (node (lf 135801968418983) (lf 9371783751342576058408) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 7674638259462424887334) (lf 1777753) (lf 1777753)) (lf 70926621024345)) (node (node (lf 4362330137) (lf 113260301500446) (lf 4362330137) (lf 4362330137)) (node (lf 69823216672799) (lf 9371900854828492554298) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 140749837434936) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 101716705222823) (lf 139651667968076) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874249) (lf 14161412144) (lf 57729796874249) (lf 57729796874249)) (lf 1080992019110461608) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034107016) (lf 7822131139562495524888) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560226109437932765320) (lf 17180917843) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1941613)) (node (node (lf 900812294652502150) (lf 12886237248) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131954281685166) (lf 7600878300367170224158) (lf 131954281685166) (lf 131954281685166)) (node (lf 1080987069898670284) (lf 107762072190996) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 9445818463007429755056)) (node (node (lf 10671546503) (lf 900827140743299136) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023593) (lf 9371954888128416448552) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 101166478721066) (lf 1007643) (lf 1007643)) (lf 8658051181)) (node (node (lf 125355399856260) (lf 109962840309806) (lf 125355399856260) (lf 125355399856260)) (node (lf 17181450416) (lf 918844283200045128) (lf 17181450416) (lf 17181450416)) (node (lf 7315726437) (lf 134153572876356) (lf 7315726437) (lf 7315726437)) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 9371765728147973521432) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 96766150443016) (lf 59928820162629) (lf 59928820162629)) (lf 13503584176538450182190)) (node (node (lf 1679493) (lf 1335416) (lf 1679493) (lf 1679493)) (node (lf 3825623061) (lf 7822320294045380313118) (lf 3825623061) (lf 3825623061)) (node (lf 134705007206597) (lf 6789194542823244169252) (lf 134705007206597) (lf 134705007206597)) (lf 8121131093)) (node (node (lf 828746454143238280) (lf 131956429054048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104751532957909018) (lf 9371954891426951331886) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321749) (lf 114361021104176) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)) (node (node (lf 8486285992611741450374) (lf 105565599039546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 1144037459111116896) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 1099005860212703294) (lf 16443547813) (lf 16443547813)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810447) (lf 1080976070956122136) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 9003056017858387312648) (lf 61028331806735) (lf 61028331806735)) (lf 140203773255855)) (node (node (lf 113811198828687) (lf 837759151492251678) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638307680295) (lf 6862972514117985091624) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023641) (lf 114360215797796) (lf 2023641) (lf 2023641)) (lf 7986798647)) (node (node (lf 12550627467) (lf 116558433779736) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 9371900852629469298742) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 127555295051826) (lf 1843423) (lf 1843423)) (lf 141304358904033)) (node (node (lf 57727649128485) (lf 112163608428616) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 11006631972) (lf 13893165191) (lf 13893165191)) (lf 66527500509225) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 10939990040) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071953480082866342) (lf 7379454321087469649950) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53331750412361) (lf 140747018862606) (lf 53331750412361) (lf 53331750412361)) (lf 132507191877809)) (node (node (lf 14295408787) (lf 900827140072210486) (lf 14295408787) (lf 14295408787)) (node (lf 1107986675685179542) (lf 7822284270745919422504) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973385241) (lf 7674674288259443916838) (lf 5973385241) (lf 5973385241)) (lf 113643491687329514818043960)) (node (node (lf 158333969612824) (lf 10604183582) (lf 158333969612824) (lf 158333969612824)) (node (lf 1581121) (lf 1144046259230720058) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9003056044246666379320) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 128105521160359) (lf 13825409102) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 1098979471933464632) (lf 114912455614661) (lf 114912455614661)) (lf 1080992018976014504) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 7084306412609045069848) (lf 102816082649227) (lf 102816082649227)) (node (lf 1663051) (lf 134154579509310) (lf 1663051) (lf 1663051)) (lf 132507057823949)) (node (node (lf 5033287691) (lf 13691805772) (lf 5033287691) (lf 5033287691)) (node (lf 3959873587) (lf 9371765731446508404766) (lf 3959873587) (lf 3959873587)) (node (lf 680003) (lf 1098959680723992596) (lf 680003) (lf 680003)) (lf 16846332147)) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 106115288719529) (lf 8264961095818015064110) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056413) (lf 127554758180906) (lf 2056413) (lf 2056413)) (lf 1711438235333197916)) (node (node (lf 56628540153895) (lf 123156980039726) (lf 56628540153895) (lf 56628540153895)) (node (lf 581699) (lf 131954818089032) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 134154378182736) (lf 7315693637) (lf 7315693637)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060971) (lf 7822257240352062128152) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432139) (lf 8560117987306438590472) (lf 14027432139) (lf 14027432139)) (lf 140203907735787)) (node (node (lf 43432789794823) (lf 17046683715) (lf 43432789794823) (lf 43432789794823)) (node (lf 7852154901) (lf 9371846796239801221150) (lf 7852154901) (lf 7852154901)) (node (lf 9003002018649834406036) (lf 8707655926492527198244) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443654356)) (node (node (lf 972878684850667656) (lf 1144037463741677664) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 102816283967642) (lf 7822257256844736544822) (lf 102816283967642) (lf 102816283967642)) (node (lf 761941) (lf 134152230699056) (lf 761941) (lf 761941)) (lf 1148555360443678942)) (node (node (lf 26940786663461) (lf 123157785346106) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 1004399483054063624) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 9445831958406169002064) (lf 7047274535) (lf 7047274535)) (lf 3277113))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585039) (lf 8265096191712208519192) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929432590) (lf 91268994875406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9372026984762365821102)) (node (node (lf 927837191354310794) (lf 1008895937332641822) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93696104730989123407855638) (lf 7084369471799921393704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 134151425392676) (lf 1728663) (lf 1728663)) (lf 17114783927)) (node (node (lf 1302559) (lf 139648178307096) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 1144046258962284598) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 9003074055346641010738) (lf 1843297) (lf 1843297)) (lf 141304291786976)) (node (node (lf 31339370061833) (lf 16107765832) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259987013) (lf 1004399485067329574) (lf 57729259987013) (lf 57729259987013)) (lf 13282196222757367775272) (lf 3342663))) (node (node (node (lf 79791760605869319544422404) (lf 10603749406) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071952929991475342) (lf 9371702681051725103134) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858317001) (lf 6567779561946705330196) (lf 114912858317001) (lf 114912858317001)) (lf 141303419347153)) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 3825655849) (lf 9371810772940340330536) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 114360350015526) (lf 8120901657) (lf 8120901657)) (lf 1040507)) (node (node (lf 1351843) (lf 105564391079976) (lf 1351843) (lf 1351843)) (node (lf 4362592305) (lf 1080976073640476736) (lf 4362592305) (lf 4362592305)) (node (lf 1925351) (lf 9445831945212029468728) (lf 1925351) (lf 1925351)) (lf 3162383)) (node (node (lf 128104984289445) (lf 139652204838996) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614601) (lf 14161576004) (lf 114912455614601) (lf 114912455614601)) (lf 7449960491) (lf 3375445)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 783709906099617816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893214411) (lf 6493992579054663139336) (lf 13893214411) (lf 13893214411)) (lf 131957302051020)) (node (node (lf 1400971) (lf 15033172003) (lf 1400971) (lf 1400971)) (node (lf 133603213631667) (lf 7822257243650597011486) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728659) (lf 6272640672762163413028) (lf 1728659) (lf 1728659)) (lf 2007157)) (node (node (lf 3825410057) (lf 1144024269602144328) (lf 3825410057) (lf 3825410057)) (node (lf 864792845495894168) (lf 7379562416274619760686) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728715) (lf 140748897910826) (lf 1728715) (lf 1728715)) (lf 2089087)) (node (node (lf 88859811120682653817520134) (lf 105565330604086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 9371954907919625748556) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 134155988795496) (lf 15906709733) (lf 15906709733)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 34637904994319) (lf 9371783742546483036184) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432133) (lf 107761266884616) (lf 14027432133) (lf 14027432133)) (lf 132507192058063)) (node (node (lf 9961593105864873598986) (lf 878304192119652376) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7852040213) (lf 8265069173412979130398) (lf 7852040213) (lf 7852040213)) (node (lf 974937) (lf 9002812838871671652388) (lf 974937) (lf 974937)) (lf 2023543)) (node (node (lf 1302683) (lf 92369177608216) (lf 1302683) (lf 1302683)) (node (lf 1126002723126591642) (lf 864791192066850870) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843421) (lf 8560226095687728234544) (lf 1843421) (lf 1843421)) (lf 8658083905)) (node (node (lf 31339370061863) (lf 109964048269376) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 1153044109281198088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577798375) (lf 3506491))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 97318524477583) (lf 1080987066072563736) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 101164599672846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419363565)) (node (node (lf 12013707411) (lf 1144003926154002462) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 9371765736944066543656) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023623) (lf 9445669804630327558180) (lf 2023623) (lf 2023623)) (lf 66528440295481)) (node (node (lf 122056462254230) (lf 102265185058846) (lf 122056462254230) (lf 122056462254230)) (node (lf 69823216705583) (lf 8265060181606887161914) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764496) (lf 127555697705016) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 141303352131776)) (node (node (lf 97318121824421) (lf 116561923440716) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874309) (lf 1153044111294464038) (lf 57729796874309) (lf 57729796874309)) (lf 132506789388489) (lf 3293515))) (node (node (node (lf 110511187370119) (lf 11677491246) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477609) (lf 7527055295275178770462) (lf 4362477609) (lf 4362477609)) (node (lf 132505178595529) (lf 96766955749396) (lf 132505178595529) (lf 132505178595529)) (lf 141303419314353)) (node (node (lf 3691192343) (lf 1144021519950659638) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 1080976072029863976) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272265) (lf 134151559610406) (lf 15101272265) (lf 15101272265)) (lf 8523833459)) (node (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (node (lf 70922862534705) (lf 1080987068756918336) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990891) (lf 15838576702) (lf 1990891) (lf 1990891)) (lf 3375385)) (node (node (lf 101716705222793) (lf 1966200) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107668906181) (lf 15571083368) (lf 128107668906181) (lf 128107668906181)) (lf 15906726091) (lf 3490133))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 8560118009301034123428) (lf 6862900447727854010392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 15973638254) (lf 128107668906121) (lf 128107668906121)) (lf 16846250155)) (node (node (lf 756688309476966532) (lf 12483584058) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 132504104607913) (lf 7084369466302363254814) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353737) (lf 8707691946493453205524) (lf 132506252353737) (lf 132506252353737)) (lf 8892402629997261095088)) (node (node (lf 12282175639) (lf 1008908582051905594) (lf 12282175639) (lf 12282175639)) (node (lf 8120705081) (lf 1080980470076440616) (lf 8120705081) (lf 8120705081)) (node (lf 761883) (lf 9003074048749571244070) (lf 761883) (lf 761883)) (lf 16846315707)) (node (node (lf 125355601207458) (lf 100067235512366) (lf 125355601207458) (lf 125355601207458)) (node (lf 12953518256) (lf 1144019866925072448) (lf 12953518256) (lf 12953518256)) (node (lf 1597603) (lf 127556503011396) (lf 1597603) (lf 1597603)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315218469) (lf 8264961083723387158552) (lf 7315218469) (lf 7315218469)) (node (lf 1679437) (lf 91268592222216) (lf 1679437) (lf 1679437)) (lf 61030076637231)) (node (node (lf 11476885643) (lf 1966243) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 7527136360068471586846) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632852) (lf 9445480653445977653284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131093)) (node (node (lf 101715094446217) (lf 131955624009812) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532782744) (lf 8265060175009817395246) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056347) (lf 7674674293757002055728) (lf 2056347) (lf 2056347)) (lf 115457138711704186097745982)) (node (node (lf 127005875364007) (lf 16107618358) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 1144030862041350228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 134156391448686) (lf 15906676933) (lf 15906676933)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 1080973871932833816) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906611405) (lf 134149546344456) (lf 15906611405) (lf 15906611405)) (lf 140203773485231)) (node (node (lf 113811198697611) (lf 83570937323544) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638441930803) (lf 9371954882630858309662) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 9445561718239270469668) (lf 1777875) (lf 1777875)) (lf 8523800691)) (node (node (lf 10671579275) (lf 109961363914776) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956091) (lf 8265069186607118663734) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 11945885746) (lf 778319) (lf 778319)) (lf 8658034753)) (node (node (lf 57727112241161) (lf 16107700288) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 1004399484933111844) (lf 15503794375) (lf 15503794375)) (lf 15503777959) (lf 3522881))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 6420223629252828135454) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 127552879132686) (lf 1712209) (lf 1712209)) (lf 132507192074417)) (node (node (lf 5704458261) (lf 837769597188259894) (lf 5704458261) (lf 5704458261)) (node (lf 828762948696850582) (lf 7379562412976084877352) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510288981) (lf 8560081975002093977638) (lf 6510288981) (lf 6510288981)) (lf 70926621024313)) (node (node (lf 6509813785) (lf 116558836432926) (lf 6509813785) (lf 6509813785)) (node (lf 69823216607263) (lf 1080987068354265146) (lf 69823216607263) (lf 69823216607263)) (node (lf 876647) (lf 1062950674377457720) (lf 876647) (lf 876647)) (lf 3547567)) (node (node (lf 97318121824393) (lf 116562057658446) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 11811938352) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8855486620552901755048) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 8264852997332330070040) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 17181597824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 893035)) (node (node (lf 900812294652502148) (lf 12885450816) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1080969475564880040) (lf 7822239229252087496734) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1080987069898670280) (lf 129752305074196) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1990771)) (node (node (lf 12282224791) (lf 918841539252813888) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023577) (lf 131952670605352) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608356753915930) (lf 11409014826) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8658002029)) (node (node (lf 1368103) (lf 112161863598126) (lf 1368103) (lf 1368103)) (node (lf 140750441873584) (lf 8265096218100487585864) (lf 140750441873584) (lf 140750441873584)) (node (lf 7852597349) (lf 140750642741316) (lf 7852597349) (lf 7852597349)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 7379535382582227583000) (lf 26941189349415) (lf 26941189349415)) (node (lf 59929625468997) (lf 8560081958509419560968) (lf 59929625468997) (lf 59929625468997)) (lf 13503516619794991923246)) (node (node (lf 13691338884) (lf 983107) (lf 13691338884) (lf 13691338884)) (node (lf 7852204083) (lf 8265042151815214858270) (lf 7852204083) (lf 7852204083)) (node (lf 134704470204565) (lf 96768029491236) (lf 134704470204565) (lf 134704470204565)) (lf 958549)) (node (node (lf 972861642219094152) (lf 131956429316192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11585104751532957843482) (lf 131953073258542) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321741) (lf 127555160834096) (lf 6510321741) (lf 6510321741)) (lf 1153061709118619870)) (node (node (lf 8486322021408760414342) (lf 109963645616186) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 139654083887224) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1099008059235991614) (lf 15369543845) (lf 15369543845)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 918817894920978456) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 9445777875628221857800) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9372026984762366017742)) (node (node (lf 783713206178758790) (lf 864780749256523806) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34638307581975) (lf 7527055300772736909352) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777815) (lf 127554355527716) (lf 1777815) (lf 1777815)) (lf 17114783987)) (node (node (lf 1269909) (lf 123155503644696) (lf 1269909) (lf 1269909)) (node (lf 35738356146207) (lf 1080987068085829686) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827023) (lf 129754318340146) (lf 1827023) (lf 1827023)) (lf 141304358904001)) (node (node (lf 31338833158153) (lf 113263120072776) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486430125394151096454) (lf 14966620196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282196222757368004648) (lf 3227973))) (node (node (node (lf 9740061028098481635332) (lf 10201096216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8781442908838841073806) (lf 7600815249972386922526) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395977) (lf 1098956382189109262) (lf 53331750395977) (lf 53331750395977)) (lf 141303419347177)) (node (node (lf 10268876933) (lf 918841538581725238) (lf 10268876933) (lf 10268876933)) (node (lf 1107986125593821334) (lf 8265006128515753967656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288969) (lf 8560118003799113007142) (lf 6510288969) (lf 6510288969)) (lf 113643749955258445145505848)) (node (node (lf 303139) (lf 139648580960286) (lf 303139) (lf 303139)) (node (lf 35738356228145) (lf 900825486644019264) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 9445777902016500924472) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 128104447402121) (lf 123159530176596) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 1098979471933562936) (lf 128106595147973) (lf 128106595147973)) (lf 1925227) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 1080956279746527256) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302231115) (lf 78074452492296) (lf 5302231115) (lf 5302231115)) (lf 1080994218402152652)) (node (node (lf 9814001136677396004875) (lf 13826023502) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 7717969971) (lf 7084387480700872769566) (lf 7717969971) (lf 7717969971)) (node (lf 1745107) (lf 9445669795834234535956) (lf 1745107) (lf 1745107)) (lf 16443662515)) (node (node (lf 1677893641) (lf 131954483134528) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719513) (lf 9371765740242601426990) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 129753781469226) (lf 1810587) (lf 1810587)) (lf 1711438235333132380)) (node (node (lf 88858040197222780681601030) (lf 16107552814) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 1144046260170244168) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 140751448047696) (lf 7315693605) (lf 7315693605)) (lf 3195179))) (node (node (node (lf 1122437) (lf 3342703) (lf 1122437) (lf 1122437)) (node (lf 34637904994343) (lf 8264979098121896673304) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980293) (lf 8707691939896383438856) (lf 13758980293) (lf 13758980293)) (lf 132507192090831)) (node (node (lf 43433863667727) (lf 17047249022) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825508373) (lf 1080976071358775326) (lf 3825508373) (lf 3825508373)) (node (lf 9002984002601856041108) (lf 8781442902787499622436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 134706416615636)) (node (node (lf 972878684850651272) (lf 16107724920) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 137451504287914) (lf 8264979114614571089974) (lf 137451504287914) (lf 137451504287914)) (node (lf 761933) (lf 140749300564016) (lf 761933) (lf 761933)) (lf 2105473)) (node (node (lf 31338833174565) (lf 16107651130) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 14161084424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 9445831973799331790956) (lf 7449927719) (lf 7449927719)) (lf 3359035))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 97318524510375) (lf 1080980469002698776) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 8707610878401625505806) (lf 131405666967695) (lf 131405666967695)) (lf 9372026984762097385646)) (node (node (lf 927837191354310790) (lf 1008913529518686238) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 93696104703966975552176150) (lf 7600878305864728363048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827015) (lf 140748495257636) (lf 1827015) (lf 1827015)) (lf 16577781943)) (node (node (lf 4228112411) (lf 92369580261406) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148511) (lf 7379562422871689527354) (lf 34638576148511) (lf 34638576148511)) (node (lf 8657838161) (lf 12348538936) (lf 8657838161) (lf 8657838161)) (lf 141304291786944)) (node (node (lf 57728186064937) (lf 13422755912) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 14161330214) (lf 40136939708425) (lf 40136939708425)) (lf 13282196222757233557544) (lf 3408201))) (node (node (node (lf 9740205152083657170950) (lf 13087522846) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1450033) (lf 6715398556030482104350) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 90169885884436) (lf 123709085573325) (lf 123709085573325)) (lf 141303419347121)) (node (node (lf 954846693886673028) (lf 131953610481718) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655833) (lf 7527172394363048755240) (lf 3825655833) (lf 3825655833)) (node (lf 15101272277) (lf 127554489745446) (lf 15101272277) (lf 15101272277)) (lf 1007731)) (node (node (lf 1368227) (lf 109962437656616) (lf 1368227) (lf 1368227)) (node (lf 70922862583857) (lf 9371864829330008408128) (lf 70922862583857) (lf 70922862583857)) (node (lf 1990887) (lf 13153894462) (lf 1990887) (lf 1990887)) (lf 3211535)) (node (node (lf 101716168319113) (lf 16107962464) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 14966882372) (lf 128106595147913) (lf 128106595147913)) (lf 7181262891) (lf 3391829)))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 6863008534118911098904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772262603) (lf 90169080578056) (lf 15772262603) (lf 15772262603)) (lf 130307833233612)) (node (node (lf 1663115) (lf 15033720928) (lf 1663115) (lf 1663115)) (node (lf 133602945163411) (lf 8264979101420431556638) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 6494001601647080685604) (lf 1744981) (lf 1744981)) (lf 8121131123)) (node (node (lf 84628054252196339615170568) (lf 954875284275494988) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565532897448) (lf 8265006131814288850990) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056403) (lf 9003074050948594499626) (lf 2056403) (lf 2056403)) (lf 70927023792239)) (node (node (lf 88859811120685952352403462) (lf 109963377180726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 1080987070099095636) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 140753058660456) (lf 16443580645) (lf 16443580645)) (lf 3244337))) (node (node (node (lf 1220741) (lf 3375481) (lf 1220741) (lf 1220741)) (node (lf 61027123601455) (lf 8265006119719660945432) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832771277) (lf 114358336749576) (lf 14832771277) (lf 14832771277)) (lf 132507192058031)) (node (node (lf 9961593105864873598982) (lf 1008913529116033048) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1387172460663029796) (lf 8265096195010743402526) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 729111) (lf 101166076067876) (lf 729111) (lf 729111)) (lf 8121147507)) (node (node (lf 1269907) (lf 95667712540696) (lf 1269907) (lf 1269907)) (node (lf 1126002723126591642) (lf 9371810780636921724982) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 9003056039848619868208) (lf 14832804045) (lf 14832804045)) (lf 70927023808609)) (node (node (lf 26940786663433) (lf 112163071557696) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 14161133582) (lf 1630279) (lf 1630279)) (lf 15638257863) (lf 3522875))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221927) (lf 1008889887468552216) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191291231262545068174) (lf 8707691943194918322190) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192107217)) (node (node (lf 12013756563) (lf 1144021518340046878) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 7084387486198430908456) (lf 135802102669491) (lf 135802102669491)) (node (lf 1630359) (lf 9445777891021384646692) (lf 1630359) (lf 1630359)) (lf 70926621122665)) (node (node (lf 122056462254222) (lf 105563719991326) (lf 122056462254222) (lf 122056462254222)) (node (lf 69823216705567) (lf 1080976073237823546) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214564942040) (lf 129754720993336) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227907)) (node (node (lf 101716168335525) (lf 123158993305676) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 14161362986) (lf 44535120437257) (lf 44535120437257)) (lf 132506789388457) (lf 3375437))) (node (node (node (lf 110512261111943) (lf 13087653934) (lf 110512261111943) (lf 110512261111943)) (node (lf 1369129474381430824) (lf 7822203200455068467230) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 132506252353743) (lf 6789203541226405904404) (lf 132506252353743) (lf 132506252353743)) (lf 132506789224625)) (node (node (lf 3691241495) (lf 864793393975787578) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136297) (lf 9371864816135868874792) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272217) (lf 140748629475366) (lf 15101272217) (lf 15101272217)) (lf 8523833403)) (node (node (lf 335909) (lf 123156577386536) (lf 335909) (lf 335909)) (node (lf 8657575993) (lf 1008911877701107776) (lf 8657575993) (lf 8657575993)) (node (lf 1925315) (lf 15972810814) (lf 1925315) (lf 1925315)) (lf 3490073)) (node (node (lf 128105521225897) (lf 17047617662) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595131529) (lf 15838576723) (lf 128106595131529) (lf 128106595131529)) (lf 15906726059) (lf 3539285))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560081976655523119240) (lf 7379409281792660979736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 16376291444) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15772246187)) (node (node (lf 900803497552822404) (lf 12482797626) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105564995961000) (lf 7379517371482252951582) (lf 105564995961000) (lf 105564995961000)) (node (lf 1008921229322191048) (lf 9002839851673342902292) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 9445818464107209818288)) (node (node (lf 10671546515) (lf 1008913531397734458) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 1080987067146305576) (lf 8120639529) (lf 8120639529)) (node (lf 1007699) (lf 96768432144426) (lf 1007699) (lf 1007699)) (lf 16846250171)) (node (node (lf 1026913085091496068) (lf 102266258800686) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140750441873584) (lf 8265060189303468556360) (lf 140750441873584) (lf 140750441873584)) (node (lf 8929278100447367282850) (lf 129755526299716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277089))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 7315267621) (lf 1080963976328036376) (lf 7315267621) (lf 7315267621)) (node (lf 44535388921925) (lf 8560036922513145774088) (lf 44535388921925) (lf 44535388921925)) (lf 69826438094895)) (node (node (lf 13624500363) (lf 1966147) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 7822284265248361283614) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974708232082422267924) (lf 93469494558756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 991349)) (node (node (lf 119309428007061) (lf 1144030864524427348) (lf 119309428007061) (lf 119309428007061)) (node (lf 1531963) (lf 1080987067548958766) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 11811668016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358985967)) (node (node (lf 6715398561535624495238) (lf 12214796342) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747322053) (lf 131956428701792) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 140753461313646) (lf 15906676901) (lf 15906676901)) (lf 3506485))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 34637770743823) (lf 900803496411463704) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132676) (lf 140746616209416) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773452495)) (node (node (lf 96217938911367) (lf 107212585238552) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638441930791) (lf 131951999516702) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827033) (lf 11006361636) (lf 1827033) (lf 1827033)) (lf 7986896951)) (node (node (lf 12550660251) (lf 112160387203096) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211759) (lf 8265096208204882935862) (lf 35738356211759) (lf 35738356211759)) (node (lf 1040479) (lf 107764085456946) (lf 1040479) (lf 1040479)) (lf 8657838145)) (node (node (lf 31339370061861) (lf 12885884992) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 11006533668) (lf 13490512007) (lf 13490512007)) (lf 9076870068535266164902) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 6862945487022662680606) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 129751902421006) (lf 44535523156041) (lf 44535523156041)) (lf 141303419363537)) (node (node (lf 5704425477) (lf 878304194132918326) (lf 5704425477) (lf 5704425477)) (node (lf 1107986675685277862) (lf 7527136365566029725736) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 5973385289) (lf 97867675353126) (lf 5973385289) (lf 5973385289)) (lf 113643749955258445950943288)) (node (node (lf 6510092319) (lf 123155906297886) (lf 6510092319) (lf 6510092319)) (node (lf 96114251527134608856891438) (lf 1008908579166224442) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 106994141370981130044981282) (lf 1098979471933292600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 128104984289447) (lf 123159127523406) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 14966718512) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1049465172316979368) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 711652312061558808) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443769480) (lf 17180917855) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 893005)) (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (node (lf 131954281685160) (lf 8264961087021922041886) (lf 131954281685160) (lf 131954281685160)) (node (lf 1080987069898653896) (lf 134150351650836) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 111830139851395719213236274)) (node (node (lf 12282159239) (lf 954870336271843392) (lf 12282159239) (lf 12282159239)) (node (lf 66524279021593) (lf 1144046258022760488) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810643) (lf 107763548586026) (lf 1810643) (lf 1810643)) (lf 14020102023849557459036)) (node (node (lf 30239724216359) (lf 113261375242286) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441873584) (lf 1080980472223924296) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047258181) (lf 127557308317776) (lf 7047258181) (lf 7047258181)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 34637904994347) (lf 7527109335172172431384) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939109294114947140) (lf 97865662087176) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13503584176538449985582)) (node (node (lf 1171471) (lf 1597560) (lf 1171471) (lf 1171471)) (node (lf 3422855189) (lf 1080973872335487006) (lf 3422855189) (lf 3422855189)) (node (lf 9003002018649834406084) (lf 7674638258362913259556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416615636)) (node (node (lf 972878684850667668) (lf 123156242038880) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 102816351084699) (lf 1144009971320422446) (lf 102816351084699) (lf 102816351084699)) (node (lf 794717) (lf 129754184122416) (lf 794717) (lf 794717)) (lf 1153061709118554334)) (node (node (lf 8486322024707295297670) (lf 112162668904506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 1004392885984198664) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 1153055653616320574) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 61027123585063) (lf 9371864807339775852568) (lf 61027123585063) (lf 61027123585063)) (node (lf 100948774286038799349235726) (lf 9445831918823750402056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9372026984762366017710)) (node (node (lf 927828394254614662) (lf 918841536971112478) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 65425170161703) (lf 9371729708147047514152) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728711) (lf 129753378816036) (lf 1728711) (lf 1728711)) (lf 16577880247)) (node (node (lf 1810581) (lf 16107372568) (lf 1810581) (lf 1810581)) (node (lf 69823350956079) (lf 1008906380142968886) (lf 69823350956079) (lf 69823350956079)) (node (lf 2089183) (lf 134152364916786) (lf 2089183) (lf 2089183)) (lf 141304358772929)) (node (node (lf 57728185999397) (lf 116561655005256) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 1044957720103157796) (lf 1646665) (lf 1646665)) (lf 13282128667113555558440) (lf 3293509))) (node (node (node (lf 9740205143286557491204) (lf 13087473688) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071953480082866318) (lf 1080956280149180446) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1513254010252525640) (lf 8781713106670514438158) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 132507057856721)) (node (node (lf 14295441557) (lf 954870335600754742) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 1080969474959999016) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 11140579366) (lf 8120967257) (lf 8120967257)) (lf 113643749955257345633878072)) (node (node (lf 319523) (lf 95668786282536) (lf 319523) (lf 319523)) (node (lf 4362592313) (lf 9371846814931498893376) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 9003074058645175894072) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 101716705222821) (lf 16107864148) (lf 101716705222821) (lf 101716705222821)) (node (lf 110514274869385) (lf 679998) (lf 110514274869385) (lf 110514274869385)) (lf 7449976939) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 837765199679471754) (lf 7527055291976643887128) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7181295691) (lf 81372987424776) (lf 7181295691) (lf 7181295691)) (lf 131957302051044)) (node (node (lf 1171595) (lf 14228414548) (lf 1171595) (lf 1171595)) (node (lf 63225878470707) (lf 7379535385880762466334) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728707) (lf 9003074038853966594068) (lf 1728707) (lf 1728707)) (lf 16577880243)) (node (node (lf 3825410069) (lf 107215269593152) (lf 3825410069) (lf 3825410069)) (node (lf 101717107875993) (lf 8264979110216524578862) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056415) (lf 130853293113386) (lf 2056415) (lf 2056415)) (lf 1711434936395595868)) (node (node (lf 88859811120685952419553314) (lf 11677925422) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 1080987069562224716) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 129757942218856) (lf 7852564549) (lf 7852564549)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 1080966175351324696) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480331) (lf 9445561702846107680776) (lf 15906480331) (lf 15906480331)) (lf 132507192090799)) (node (node (lf 9961448981879698046982) (lf 734173610880778264) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7852204069) (lf 918821193455861790) (lf 7852204069) (lf 7852204069)) (node (lf 9003002017000365523092) (lf 6789203550022498926628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134706416615636)) (node (node (lf 1269787) (lf 139654084452478) (lf 1269787) (lf 1269787)) (node (lf 137451504287898) (lf 9371783759039157452854) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101305045) (lf 1098975073886781488) (lf 15101305045) (lf 15101305045)) (lf 8658083961)) (node (node (lf 22542605918217) (lf 12483231802) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 14966390792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6912794663) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 97318524510351) (lf 954846691940007960) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 93468018163726) (lf 113813078204559) (lf 113813078204559)) (lf 9372022478413690945710)) (node (node (lf 1204243) (lf 131954482855966) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 1080963977401778216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 1098968476817014820) (lf 2023647) (lf 2023647)) (lf 1144050111280365750)) (node (node (lf 4228112399) (lf 95668115193886) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705591) (lf 7822284280641524072506) (lf 69823216705591) (lf 69823216705591)) (node (lf 106390194929471084095537232) (lf 107764488110136) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 141304291655872)) (node (node (lf 57727649128457) (lf 139651399532616) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 14966636582) (lf 57729796874311) (lf 57729796874311)) (lf 132506789404873) (lf 3424585))) (node (node (node (lf 9740205152083657170948) (lf 11275624488) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4362477615) (lf 6862972508620426952734) (lf 4362477615) (lf 4362477615)) (node (lf 132505178595533) (lf 93468420816916) (lf 132505178595533) (lf 132505178595533)) (lf 132507057660081)) (node (node (lf 1237015) (lf 131954483052598) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 900812292504485928) (lf 8120639543) (lf 8120639543)) (node (lf 14564368585) (lf 129753513033766) (lf 14564368585) (lf 14564368585)) (lf 1007723)) (node (node (lf 1400995) (lf 112161460944936) (lf 1400995) (lf 1400995)) (node (lf 8657575999) (lf 1080977173152120896) (lf 8657575999) (lf 8657575999)) (node (lf 1892547) (lf 13959299134) (lf 1892547) (lf 1892547)) (lf 3244303)) (node (node (lf 128105521160357) (lf 15033368672) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 14966980688) (lf 128107132035269) (lf 128107132035269)) (lf 16040960235) (lf 3424597)))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 7527091320773662916632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15772278987) (lf 8560027915313891016712) (lf 15772278987) (lf 15772278987)) (lf 131957302001868)) (node (node (lf 10403045515) (lf 15033172035) (lf 10403045515) (lf 10403045515)) (node (lf 837769598262853778) (lf 837756400163045406) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 91270471270436) (lf 64327135043605) (lf 64327135043605)) (lf 66528306159701)) (node (node (lf 84122774184073) (lf 131955087138892) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532897432) (lf 1080969475362652206) (lf 105565532897432) (lf 105565532897432)) (node (lf 1728667) (lf 9445831937515448074282) (lf 1728667) (lf 1728667)) (lf 70927023726655)) (node (node (lf 100617059377319) (lf 112162400469046) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 1008922872817385556) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 130857722298476) (lf 15638241477) (lf 15638241477)) (lf 3309873))) (node (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (node (lf 61026184060943) (lf 864774699392434200) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906513101) (lf 127552476479496) (lf 15906513101) (lf 15906513101)) (lf 140203907735759)) (node (node (lf 81605370723245044522893318) (lf 131954482806808) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1387172460663029780) (lf 954849990474891294) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 974919) (lf 7674674287159932289060) (lf 974919) (lf 974919)) (lf 8523817079)) (node (node (lf 1269899) (lf 100065759117336) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 8265042165009354391606) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 9445831940813982957616) (lf 1810645) (lf 1810645)) (lf 70927023808577)) (node (node (lf 57727649128487) (lf 113262583201856) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 14161182740) (lf 5302198343) (lf 5302198343)) (lf 15638257831) (lf 3277119))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221903) (lf 9371954879332323426328) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297806) (lf 9002839848374808018958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192107185)) (node (node (lf 7748434236364146507923) (lf 878307491728326696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8264979106917989695528) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 93469628776486) (lf 2023575) (lf 2023575)) (lf 70926621122617)) (node (node (lf 122056462221454) (lf 109961766567966) (lf 122056462221454) (lf 122056462221454)) (node (lf 34638307647519) (lf 8265096210403906191418) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564942032) (lf 130854232637496) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3252619)) (node (node (lf 92919941079177) (lf 16107798604) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166948361) (lf 14966669354) (lf 48933166948361) (lf 48933166948361)) (lf 132506789159081) (lf 3391821))) (node (node (node (lf 92919001325701) (lf 12215148598) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751783081) (lf 8264925058224903012382) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709085556937) (lf 97866467393556) (lf 123709085556937) (lf 123709085556937)) (lf 141303419117745)) (node (node (lf 10268893331) (lf 878307492936286266) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 1080977171541508136) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564270233) (lf 1098969576328642598) (lf 14564270233) (lf 14564270233)) (lf 17114816755)) (node (node (lf 2751766533) (lf 16107503656) (lf 2751766533) (lf 2751766533)) (node (lf 8657575985) (lf 9371954901322555981888) (lf 8657575985) (lf 8657575985)) (node (lf 1925283) (lf 16375513150) (lf 1925283) (lf 1925283)) (lf 3522841)) (node (node (lf 128104984289417) (lf 17046683768) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668971721) (lf 15839420524) (lf 128107668971721) (lf 128107668971721)) (lf 16846282987) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p27816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a251c49109453c262a5855c87d30efc1f44761800e20343b04e738a9e39ca783c1d918413b061e18ec08ff7205c3fd4f058a9613f42ae47e390ba1f8a753c1771d4d12be24a84ae9cfb153c73e4f038aa239f2780c47b1935214637482e785ce214277fcee70dd13bf620d85269df719043ad4e719ce21ba277cc54b0e9e39ca173c853107d0b9617284df05cd3bde37c8ef58d4e1c4a779c74d07113bc6077810509f204ba777c5130a2a0cda776c4910d4a1292775c3cb01113a262a88e889dd311540694ee78ba620fa772c6ab0dd13b8e35f8e809c0b12547024ee185a61eb619587ad0f6f214c3db4edf89220e7c2504edd8de63a723d5c85d0f553b6e2a881011b7d3a7e29f8e9e9db319147694ed7812e0092719c6e91c661eaa76acea310791ffe42e87ff09853b4e36686d10b0d3b462a78ebd09be1cb2701c4951c053b3e2a5848509f615623e2c7c70f893b3607081509d97218c3f4c8370fd13b2635386e89b8b1b0c17b8dc49d37377c74d4ec782763aa2762c4990a4d3a6e19b833905363a6a2f2c5bf0bc93b0e06080249b8f15446e344d789ae137c6e34e57892a395a3c2c7c70f091ebe42187ae9d8318fc22d4ebf8a9e1cb4292815a9d7b153c6df4ebb8e021bfc2c34eb9849634c275bc54f0e061cca259c495096512be1d384ae9d6b166c30b4eb3892a12ba40ac817102902362a786410e61022e04580090119192632286490b0d3ac637c87129d5f0a4c6a24ead8c6618e42c34eab85ea0b4a754c551021a056a742c53b02a11ec63e387b08feb3a143fa4ea78bfa086a752c80f1d47217442d4ea1828e15446e38337020e04341514e9f81de054274ec5470d920d8c3914e9b842a161a74cc1a505d93a5e364834b1d013a5607680e900493a4e1e1840e9d23214c42847f78fee1c4c42188549d1f0a4c15f4e8d8fea1f5642987d49d17210c3fb4e89821a371a740c5470de61cec74087231d0f2144742c85310bd1e0e40b87829d07205440b884685d3041436982e89d031cec73fc6f30e2539f60808dc68c3f152c30f4e7b828a056a73cc4f70a7e12c26fbc09b04c637da73bc0710f131e2442587669ceb17142e184e09ce71c0c369872c9c7b05d42e28e3c8bc305d418e82e109c217142f040dd8af615fc06e82a49ce3211c3bec8170ef939be2df8e6d8b36178a735c59d0bc539a62ba86b09ccf1c7c315478d8f1a1c7c41d882f0c5539962bd86b09cc717f404d821c9cab0b1c2da8e549cc302942934e5f8af6185a72ec6710b3616fc0f385e29c5305e47144e5b84b616fc0f38e2a9cb3036c14fc179053d395e29b84b28bc301940d543ed87da178272ac16d036a093c0cb4e4d81423932729c09b015939460bc86950545393e0bc869905451f3e40687ce9c9b095c10d4e4b8ada15ec30e4e49886e11142934e478b461ac2722c59d0d61390e21a85269c830f1c0124e3f89ee138271ec065035938ee04b80cc9c731e74412c83b104938de2fb86168297052c0a480249c6b168470a4e3390ba20f2718c26100be086c2b981ae9c4718142934db99c4609f21ddc39708860eea2cbc3910b2e127c1d2477f82e636e23b2c7650efd06260b981889c5f0e5c1dd4e2d80ca1382715c05f035506160b981849beb05cc6fa4e2981b63802713c84b0f1138960b985ab007e06223afc75f0f191e1e41887868bf717e42fd85269c471e24425879a831705cc2d58695031600341514e218d2a1ac23cac84d0f2938360ed8182830f076c0b982551c3e061c2b4856b1c19387e004800b035615cc10d418382e600fc0c14e1d8cea185a70dc141066d38662d58e149c2f05cc0c54e1582e600fc0c54e13872e01142d683b69c230e5c02285ad0771383e0b985a1030938360d580130435382e26682ea9c1300541e380f51c0f13fc2074e0589ee380e29f84b28f9b20ec3e64e018d2a0a926ffc173030537f60b980450b5a061a6fdc607014e08726fcc5fd0c3920763af881d0acd37de301821a9beb0a7c150800d0ada062a30fc53709ea156a30dc61b0ad6187a3c0c17100a2090c0cc40d590ba1e02069c0d3002603526f9c9d313be119c4f44df18e6e1d145c14def82f204f40a082a49bdb1ab44f84deb809a16cc0cc4de988aa034a6f3c0a70a4d2abe2ce86ae8147028c29347c39082210c3e14a6f94de2aba3ecc8370fb129be53785cb158d17ae33c85e98bd615a42f44de58a96125427a84e09bc706fc0d98c1e9bab152c23a841b08b9326e2a68dd487f705bc0b6817119350fb61fd83ed09c13786302821a8c9b17fc3264ddf8e0e1c142c34411828a0092205c4110992102a300c1730b5a062a2ffc6010bfe149a098c4ff0261377609e813f0049376e27f81328bab20442e9c8530fe9158e2ea85630ba510c620a84309bb310842314dd78a9a0f0c20d847308b937561e184609ba71c0c3974dd18a9611fc29c85589b9f106c22346558e061a6415246538c06087a19ac6550ae6194a09ac2170436050430286070a4d04ae09a84cd02550cce19a8525066537362d885f30c59372e13381ae9b9316742f04dc7828e056a6e2c29305a5370e27982ff0dd137064e389f70a03059c4b544b9892212e428084a49b7f04ec0ad4a3f947e0c0c17a8b3a947f28fc1788a289b7b026404e85269b7715fc2b58db98086062a6dbc0db0545) (q (ReplayFast.packedGroup 6 0x3a3c7858ea30f412d8e7ea8a5916962d8c3538dc31d1e1ea44244fd589d21a942998f65094a1b0c7458b3710aa3bda7e9ce8f094a3f463fd87a69f9f1cdc4f94fcd8906157a7e5c3571b893f262758f550ffa1ea44d38e8f136d3c962928f249f8f13340ad4fc39f8628e27e2c8511ded3f0e5148fc18526353a7dfc083062e04146ed4fa182823e821d6c3ad01e639e27dec6410e5d216e42d880e9037028440d4fbb8196118a7dcc47d0c861a227dbc09b04353ed623b845e9f67016478e4fb185463ebe00d800d01593eb61cd85269ecf1a9c7b34fab850a0e1a7d4c6411ba50f4e1e986ea9f4f18fc22d4fa58992116a7d1c27f033e08127d0c703066d3e7e12e86509f3b085419c4f9b8a82149a7cccebb0e593e5e27e87e09f2b16941db4f93879a13823f0c53b1e1110c629884310fc212827c8c6f90f813e3e3b888469f1b130c4304dc98b3a39a46e44f8b86561ef63de88589f131a4c3584f8785ee1ba27c2c3c308b53e0e08281329f0301e4081812c9eff18fc3954f7d882a1f027bdc4cb09be04b27bcc5af1eef01041da4f75808216a41dc40c7877e1132060c0c1018e00923e3c05f0f8d3dce2a08ddd02a1373e23b8dce9e1b1b247864f718836118a7b7c10102bd143e28781509edb137c0994f6b82063cba7b4c4db08c53d9e18486e89ecb3bfc2524f6380820eda7b0c6991b6d3d7e3ef870e9ebb025c0564f5b90be174c2524f5989be056a79ec47b1e793d5e29d84fb0ab517c62f88de29eab14cc07286ad09493d4e01d80869ea31b4c3994f4f80aa021a7a6c7030e593d2e26086e89e93084c19c4f479b7a02b231ac41f0c6a116a7a2c6f30d7e1c8274ece9d1daa370a7a1c14702c13d0601b80869e7f00d40568013010d3cf61e1845c889f0efc2274f3b9002208a79cc5a30c2d3b2e26e845c8213043c0844e8d8de61c3a2eac5d509411f863f087f89c3f1eac6e247258a56387a229c4531d961c926f4cde902bd1f56298839f1d1a128a1f2c3e50faa10ba79bc10700493cd635f8f0d8de61c8a773c5a9076d3b0677384a08d73106c22d46b38d7215b43594e678a76156a718c3bf082a113a70fc6a50aae17542524e09820e037a6f5c7ff0fe517fe2ff86509bd302bc2274de38ec2200a6e5c6fd0e452176369872c90a7167c1db484d833e0baa425c7430d4a370a226c4150899210e0cf82e4908300dc01d84b09077043c41cc05b09c120de305870e821304240124835885e11343f187dc906314bc786482b8012382209ac177026920a62d88e668c0300fc300481f88f63b0240dc1771c6120660de8de2902f097c6f4480d838a37aa405c1771c3d06560b781948f8f05d46e5419982de06620cec16f0339065e0b78196842305c410843a187220e821d1c39107450e961c883a4894f1244253444f8a8a113a252c4910949128624884a08aaf150c2ab47238a8e1c8a0acc54902b11c962a387248e43151c39044538a8a114a226c545089911462a284508f7b1f1c3de47a98f8e1ea2286c8170a191dc640b8770812b205c04a475d90761d723b4c83b0ed1200642688008f9721343e547e1906e1f82261c84309851f6e42188408f4b210c3d2468f90a61a3a3e9c8530fa51e8e42987a28f33214c3cc47c190ba1f6a3dac85d0f690f063e083c090131f0441a48078f8220a23f8c7c10fe11f463e087d08833203420c47ef901a1fba3bcc80d0ef11db6406876c8f7f20c43df47b390621eca2b3c84b0acd2016425882a8ee7212c3b9468f90721a3a2b3c8190acd200e40f85669003206c2b3450d901614323edc8070a191f4e404850c8987200c2614771900a130a3b1c801098510663ed841887831f4c1e040958ee20252003c763000d1d763ae80069e6716cc0cdc16f033512be27b853d095d3cc6080815a9b871b0c6e14e7b8aa239ea73cc4951cf1165e01885969c9b05dc7264e2b82ea38aa6fbc1771bed38060bc8e009bc305dc6f04dd38a9e374a6ecc54d1bb119560bc86548ca705dc32943b3872e0eca1dcc3970771037e24d80de835b05d40d641af82ea06ba10bc177042d157e2a5855e8ab7152c2ad45598a9615620d5c175035506a60ba81a8834f05d40d344b7892a12da258c495096112d624a84b488470e6c21143b5872e0ed21dbc397076d11762a6845c8ac3152c2b043cd87320f3210fc177043d08660bb8218843b05dc10e421b82ee086a22fc54d08bd116e2a6845a88c3153423044638a9a118a399c54f0e651cae2a7872a8e5f153c39742a582f20a92153c179054d0a8e0bc82a2854305e41504db782f236da0afc55102bd056e2a8815a8e5b153c39647318a9e1cc223fc4fb08fd398e0bb8e629cb705d472d4dfb82ee37ea6e8c4fb1ba13cbe0128e9501fe04b2796c53b0abb152c27d855c9e5714ec2a584fb090a156a794c13b1e4f04340b0c55102c136fe2a88dbe9e4b144c0a84f23802a03d2790c14702bb15440ae4f1f9daa1ba278cc54f1e313c7601a80849e3714bc37986bf1e193c660868dbe9e2f137c0974f158a9a0f0c2704f1385720aec65e447f8a9611fa3efc7fb10ad1f563ea87de9d1b3a341f2447f8a7211fc2ad4f0d89de1d0c78642fd85fa1b0c3744f1185ce1c4a787c53908ea111a786c8510e251f0e3e183808faf210c3eb485b90ba151c42d87229e171bf42a383570d92) (ReplayFast.packedGroup 6 0x1c5e35584e909221cd42ae8a37145a3f0c7e68a310d960efc6f543d38d5613a436180e501f62f047f083d30e6a15744ce8a968d9714cc7aa84a1145a0e7c51745f1894e1f7c2f889648d8f05446a7813d053d17c63bd84a70a761e841898151027a0a7c4d8829306aa3512286c5250e590af64f883190626129c3bd86ad0a760bbc3d087df057a03947e442d1853e04f40a842bd8922405c46288c11472283c149813906aa152429986ad0df20cac3dc87bb0f6a1e943d787830a1a213c74782bd05a20b4c0ac871701ce038c36386cb012601442ca85f08ef70c4c4d3877b062626823efc53b0f4f04ec0a847a1828205423bdc4a70d661dec18c8313127d1dee35584b981ca323a253c4a709721dec52b831906261bac3d087a714422a0c5018a8f0a661d0c7aa87df1ded2886189831914ae1dec25c87a10f4e1bac07089a30a561aac2528e8b10aa14ac3a18ef702ca28723d3cffd168d1e8618c877b0dd612e4359831314ae396407082ef0d861e9c51087a10e8614bc3b2816514651e863d086a71a9d288617786c30d4a14cc25287fd0f523f843a18e8f1365287e1aa8dc48f4f1b0c37587a7136f2af454d87d58e8614bc3b247a78d8614cc3528fe1094a1d0c3fe8a9d0f523a3a253c77b094e1d3c18c853b1e12138c25c831314ae03843ea89590d4e256c1778e8f0f4e1fec4b28f5512711f5629d84a70e9e15743bd86a71e12138c359831314ae396407082ef136e1f547e089b1133b1b0c07c85490d4e0f4c4d647d59342266407c85490d4e3c24271855f08ca15742998f551d1621544ce8ef707a612fc36c89a50faa3f344cf49b78a921dec35384a70e9e0c6429d8f0909c6295c0708313136e288c50e84910a661be409c84a50fe61f045138fc31f9a288420a8a1e936f1dec35384a70e9e0c6429d8f0909c6295c07082ef129625042998fd290cf085c10e826510931c0439947a196be0a4c5a3477b8626269c52b89b705261dea38ac60f0e291dee359831314ae39644f886ad1a9d12e625383191fae3af2253ca5706320c4c2538e5901c20bbc43389f10d5a3f22253ca5701c20c4c17784a709721a9c39b8fcf13521cdc29d87351e12138c29984a50ffa1ea474789b88973295c070831906260bbc5b186bf1fc212e43bd84f314461a9c3d0477b85de03845b186bf1fc21bcc35386e90f4220f4751872306ba294c54647658d4e3f1225cc2ef01c21afc7f086f314ae0c641898b3314662124353813b1d3a2a6a253c31314ae0c6407082ef0dd6129c09d87650ef612e43618b631fbe21263798a5710911dee189831901c2295c3b286eb05de2d8c3bd8a5f8d4e3c6a424c6a71fb51dee35f877b1e1621843ed8ec88ef71dec7ee8b468ecb0bbc3b244a7894e1d963b287370e862da23b2c7650e6e1d0c5a847658dd61cdc3a18ba114be1a9c7478fd11ea9129e25387650d862d2a3b2c7650d4e21225a5c4a70dd6407c5b18ff306ae400a253c6eb16c6129c5a5852f0a66402a80fc0fd06aa2d2c281901f10c21c8c5b1501f8f5e3712253c6bf094e12e280ec221044e345280dc2251a5d044606c81109e47002479150198086404e2d58e16a023403c53aca7506ca0d6c5414a7594ea0d74588500f9fb20d5c1b18a769fb30d7c1a983611541294e09d8fd8946b002c00d80f489732cdc35f84b8909313bc3618ff9109228d480c8a32946b3c2c1ab886120361ebc50580fd1f9521268088ac08ef71aac5a344a786ba129a3b2cff514a62cd451a8b5f153a2da435590131d391bae2778a5287a712441e987f30ffa174c3ff8765107e04741ec86ea894f2a3c54684a7152512e659a8b33166e129e355900e87a7124425c84a7203a04743bd87650ffe21241e9501d87aa0f843ff883d0dd5406e07d81651b8a2b043d788611e1540660b28a9a9d4b3a942ab501781fa03ec5074a5389d213cc52950158a6212921f8c3ff07e213822ddc5bd0b761382809c5031ec928a60b28a28a01f1cf47fc500d9b5235441588cd490b7216c2ab50058b4e385a7fdc6bf201d3fe62958f649fe313a47f4c6ab0a623d9252bc319007a03d406c8dc701b63fc47f4814101c20c4c17783370de2295a7f9c5332019128e1cf84a29eb71f7c73f4a579fe627fc4b58a570a6627c252bc6b31eb6295c51486ad06c635fa7adc9f11bda3d6c4d34ff39ff23fcc7fd9004a023059452c500594162b0454686a71b860b9c73f4ff98a6640127f9c4e91ff213a47f9900f8d8626a2806d0070d7e1b0c549500789d23fca802c9651ff727cc4d0900712953d6e2758f5b1db92d2e7fd8b4b201613bc802500b94a62e845a38abd20131bcc803c6a71d394016801816520022962801cac120031a9c7ffc6f31e3e1c8a7feca2302ca2a325a5c6bf0d862d2a7fdc4e91ff63fcc35f86c3145605945494ffb89d23fd47f94ff98d561afc7b24ff78dd23a0e741855694571afc3618a2a9feb1afc3618b509fe71a947b24ff186323e8406d8fd49fdf25444b5816513ed3fb63818fa10e5a1a5e34b8db69fd71a546db4fe98e6a0c640a0838b04fe00f407a801b01b63f9e19b8de106653f963078da09fc70e7c2184fc388fa157a433c6b314ae1ab47e147b18f62219a7f0c4e91fbf1a947eec5331ec93f6e070831905de1e845198e9d15363f660ad8fd7820e3f5601e80f48f43))) (q (q (ReplayFast.packedGroup 6 0x2ebe5d7867b17b62f440db8bba975f2ec45e18bcf038a2eba5d8cbd9176206e45dc4bd9836e07445ec4bb397d22eca83ec573043541ee1108bcca0f3300c5f38227179941de0f58684a0eb026c10b50738b7e06a20fcc5a103f200e40c4506583da4192838c805104141be1a88345153141b60ff906b8cfa0a3a834c54f0a9619d43ac5061889627a25f4cbe9177207245e74be9839641825e2c66d1cd92ece5e28bb303a22fa2833c5bf03592a9e553839f1545412e4b6834313712aa68258aa896630d7459850658b7e418e02c81aca0c3075c5d74bd38b8206a258cc05f034d2c5658a8bd3176606dc5e24b15962a06cc0de8bae962b2ec40e48bc29503153c2a8901115022c6458a505f8896373282ec7371651416e5e68be703662f5a82cc0370111415e02c81aaa0ab01640d350538b7e06aa604cc0918221c3460150518e721cdc584504f86a20d2c1a28a8295bb153c2a88add0a9e15448278a6906ba2bca827c54f0aa20d0c1a28a72952b0d8c1ab8a94a09b013481f504b86aa2d62824c5c10355411e1638196833701340cd50458b62173a821c05104a240fa58cc35516311a3e347876294cb2b2c567835d14c92b7656e8a6706a22b8a820c11b00d940fe2da8198a023153c2a89010a07b025c067503b8ed21e7281cc199206f173c81ac8070f2540ce02a80cea0632554817c97d02ca24ea816c5c11c55047e15a8cd28223047c088502b8142098410d502980ca017c22e50278bfa3932132c2650435409603890238fa21dba79ac4fd025d33b626f872c8c7718ec1e4845a998314f420d84770c260ebc2234c818e6e3cd2276c4ed08d6155a619c2590435308e07784b0983f308c6608ca30382307a611cc23036a07346134c23986606dc6764c199846072c0df81d71831308e64081d10372308a640cc81183540866898ccd044234b280fc6031f6d405e06d82a694df055c537500b837206fc65650038cb239b27fecd27198e089c6bd4ff39366350e4a0816512b532ee15e83208ddb3a0c3764cb78c06086264ec07f00f20092640c1c519392a460f88dfe94bb29745484c7d96ce0a4c5a74c7398fa320465d82b918e5320615b82b5190131f66a18c7d057632da7eec5a703091f1e2e087c69fb714dc27a8f089fa31cbc39886d11d75041e26e810702163f4422e4dcb8d7e372a7ebc52d0aad3f4e2b885830d613f4606180249e773cec2e74fc782ea05cc10344b58a2a3f1c25a4045808601142584fcf8aee15f43284fcd8ad619427e4c1af0da217043994fc58a7e3aca7e0c53f0f413d863258dd29daf2d8c6df813b01e6042c76b815c9e6f1a547234ec396c62ccc6df813b02ba03cc0858ec29db31ac42d484b09dab144c28a83389d7f177c20747218e6e1bcc3748ed50e41108621080249d3b13dc2074e098e9a0e2a6f5c03d008212c26e2c3391ec20cca208cb6302be0574085841097833b4c3984b338a7e36fc5b1813b099a042c0ae84b1012e01040124a59807e4012528c35f18d9292604b80d094871cb476c872e94771c0c3a6872c946704ec515c54102a1287637e885a936f148422344b9828e0cda253c4cd09ba103215ec4b9136e2ccc51d89b709720c6415e86eb06260bbc2538a330a5628744a0852b0e6a371250ec735143a28ac3b24a33947612e44db86ab1465129e52184a7062605041c587a104fe144c2a08eef0672026c10d80ad0af600341514a43947626dc29584b90d560c6415e86eb094e0c4c17787a10a263bbc0bc8a430e6a155c40987db0dd21b0c515ca2b0e9a289a521c7350a561aac248893f0d861ba441f85d309421cd4374883d108e3a8c521893f12723b744a7874d12a5290e1ce846502820ce404d85431b7e2d8c75084cd01ee137408585810ee200941e880350812251235ac57b0d6928ce35987431b51288e07e8f0b0f623f2a4dbca3b0a5e12e43a186a70d660c6415e86eb094e0c4c1778a331ffa1b0c374883d108e3a8c40a855708ca26dc3d085110a822f045058a491dba11a42368a5914a229545118a42978305944b24a2387863e9a4dbcffd0d8614bc3a186eb136e05945114a338a5e1d0c09d8dbf16c605740a884df02162f044d887650d862682511ca231466371636187649783025c289813b0d4e3bbc19c8179054615ec2c08025006a086c1328eb7188a323c78d811514b112e625c89f096c7050c083815a953f15b42bd8b628973129c18c86ad0d6612e44a84a5d85262a7a51dc2bd094e0c6451d8a5d173e039435986ad191d2d8e30e8fe494770af451d89ec9697183c5174a3b94762cce07286b30d56129c6474a5782863822529cd09044234823d6c1390df21eb251dc319057a2532518c1071b8d28be37482e70e3128b62e7807114431db44134a1f8e06135c3964451882a1142507c2a3066d280e23e863f08b6269e290872e933b042c79b47ad85260d543d686ca918b13a42788a4291831d3c3bd8f090996133475f47bb9f1e1bb23c1c73713f91dee28a85131eb21cb238bc6410d051b1e29c8fcc8be313ec242856087a7032c0ae42bd86260c64253877b057a17c41e986b30d8d1b2e07e8a1e8d8f0a4c355853b0f421b1a1e9c7df0a761e8417786b309d2124436186ab07a628142a480fd0e2e1ba441e883f1d461ffc2e98edd14761d3c2af855d145a1b2c1df84751461) (ReplayFast.packedGroup 6 0x1a9c0c888a309de14b43d3853f14aa2e3c6e1846d1d05228e7638b4116910646277852d0322083635585d483233b1c0c886c3114629120c8c49d09de14b43528190820f041c52d820d173a0eb45a0892b925624b41e04b418a7e1e9a106cec7041a2d32451c2ff2135041e3538106878304ec5a08dbe820f13bc76381070782289c3d388a30d861ba441f87a31d8e289c09d803d01c222944548e8f136a371c5a0c15d012e4262451cec713490f0629f89ee841b0bfc361909a820f13bc763810701c2289c7fc86c31349041e7638a2709de14b409d89a50d861ba442388151fae0544234851108ca13bc763894f134a229445489e905fe1b0c1e18f851dfe18841ce872113fa3af42668107006a1022003c9c521de25a44fa8007062a3bc435386b30a6a08343a98d7309de228c7df830712fd083627780070d4e0c54369810505d60ba47788535070a083407486550e66436c2e083c1114727bc2ea89d2878304147df8ddb00f606aa106c6d3020a0c54095812f09fe440a003c425000e08345a68ba91fea0d8c17b900109d20b545ce420d89de083216ac0ef220908364fe8ffb134a064e1b182f72001001e00389f483232d242ea8b40800f13bc00380e101de26944f786c305ee3fa204ac6c31f0d001e27785490a6a109488286a7134a228c45389ef0d961b0c07e82f709223fa42ea8eff02821c0c7d08ee501c6039c19c8291107a211c10690f90f561ffc40a831905aa0b4c7eb897f0322064c0ab815508d2109c1e08095000d4416611853f09f242a48408e9f008216a486c86b12162160c6ee50f981363c5c87c8384a20700d41c282eb03ca10a602c808880ef3a442e9853509d21a94250842900ed1756236839f0baa155a877d0ef12d144062d586b0a1ff0ccc16c826aa1fb117c23183c3091d43ee427835d1d463202387c54f0e06379c19c442988521c3a87ccc331d6d0a6e7c486b105360cda87bce13096d1b2e4d289b505ee1b2a511c9a5136a288c4fe50f588da274a879c4f9215143c6107832c944f0c2417b8a26943b0d7450e50ef93ea05944a7504f81de43645d7c84102592cde1a48343166d2a868278baf154143b6004800b01993a4e27d84791d2543ae07580f3004943a6173870ea1cf17642ee8ebaa1cb19041384fd59faa0542871c6c30d7e2cf2870cd7b1a2a0ca46a650df843a15ac70b50dd8732125c2704ec189d23b0286dc25d0e65436661184f91dce42a27b5c4cd1ed5435e12a82eaa1ab15ac2b985e6a1a703fc06f50d1898a134c0974f1789963c5a867c10300cd433686683731a5234cc24f8c7aa19b32246ba849f1afd432686490cb86de0de469350c99aaa0dcc69150c7878e019a5d7c343175d431629f84f9215d430e02a90c1806a022285fcf4d1df63ada85ec4ff025a04bc041831ca177268c0b389588fa71f4c71f50b992ca059c4f64ee589d23b9285bc4ff184603bc1fc812c8fa713fc61180ef07de04b23dbc85f0f6e0caa377cf090ab612143aa4077892214c43e9407580ea000403b46e78dce12ec37750b58c863e12859c6bf0a6a1a9c7404f918d860bec8514ec19d821bba719c1391f211b2e3618e330d952e565ca8b5317461b0c855471989d21c62426c6d3020a0c5c42650b1820601ec09650af984642a42d48deb076d42b610980aca15713c484e50a981de380a852c34521491ad62b586b4a14f1b4c36682a2a14b1afc29886a51d01428e7668fe0a14313ec23c855aa13f1a9c428509d8a6a0e7c77f509b89e603947f4501b8992156a391d01b13720d2c4cc45078a8e3a8c3ff85070e45128e29884a2a133042c06c8024a0370cfc1a289a8975f0cfc1a28a92962b24e40b3894c952b2ebc58a47218d7e1c82433c0a110cd1c96277872485730d2c54a411f8572047a501c74b1405403e110901a94eb29d438d900e88330e5420c43c187260f0284bc73f212d3ece0f28fb2a00716e4801411180ae0442619c60318652a4601c8a90918b13cc4624f5589d63d5240fc54f103d1c4627a8710a12f1bf41a287229e6b0c540828f348e471afc391442188c2117c1e58420a12b0a143a68386a1271b443668ebb1d5a1cba71fc4951c7d3bfe3528eff0941214635f88511cfd424602d83ef079920d620a8834a0ff0e5c2c0856f0a7e41fa847c7470e86245a846cd5d1b420adc66747f78d5a1fda845c4e50a661a943a187f78fee1292844c6ad1131421e42f8e910e1d308e29f8c229e1f0e5c1cd8f0ea10b13d429b8eb2a1070e5c2c0856f09ea14dc83f5081872e16042b784f920ff1ac4759507b8e12149a808c56f0afa185a38cc6a50e313f661b18daa994707c40c44c2d914205944374c278952138240ccc19185a206465181c9184d3eae2538dda9f4f0af47d54be98da62fa27afcd2918c608c46874c2389f2308a672c13b0a4d32c61cd83991f4d30b660c8c2d196206dc6724ea783e6383a5f4c10509c12f7e490891b073e24a25edc09b04391c662998f5f09491c4629b84b08a071c44281871884cb0284301826497b32f9c83d8bde97a316742f34bcf801218f600980ac877701042d283ba8c6f18f431b8586978705944a94a818a9e15448088a8117863f641ac8b369787153c2a88a811fb240445494bbb974e1ce45d64bb981363a9a19dc17902ee0cea5d8cbdf044a300a406c16f1019)) (q (ReplayFast.packedGroup 6 0x183c34d861b070a02b404b8c5d143209fc1848307142928661848a6114320d940c94a3780aa02120c9c6f31909043e0c9810f192e14ec0a88525057a0bbc3d08321146e21763a7885c946f2c2c29a8a3713fa1afc746909b16c13266212861b1fc9325e64c81930a761e845858c971acb1d3c1c44c97884a186c3538535146e183c64b81171add23de36188f698bb35940ab8c5c9a871afc84e4cc39daa1e8264cc10f0d650fae01a8e52821f064c27a8e570e2216a430f8fdb0e9e41fc7e0854b0a7e125421281511bd63d8c1f5810e96d71be43798b6a821f16a458586b10b061a446ee84e1021e288a51bca37169a29820c9c36b02a6064a643c6d30e6132168438c80986b131c2934b8d8a9e37ec04d85270e0208725a3c5a30b4a12da59fcc85022a30d2585c36b02a601dc3a88fdb15bf1acc3538da8951b15247194a5f89d213c45c64a558d4e14d42a48b3519322d1c09c86f91dee1244274884f10ae1f043fd8a5509420e7c59f4a058e1e2144746830715bd1c3e585817d060e330a03bc00700ee064c38789668f7b0f1c207470f8e1e1ef450282c3151a284417b8a5e940b1ef450282ff14bd28161618a8d12d91ef6277852d0f7a281436182f70ec91ef6361852d0f79228e2fe82188e1f24e438788a317870c2452f48a392da2d04546470f8a5a1c3c35f87bd89de0c24643470f92b2038418486a70f7a0c4c74189548327001c03b88a30e1e350c27786c305862a340c98bc29a871eb46a14e8f81aa0562546c74d1fd91c3e451800700ee25340708425151a1a9c3874a838e9a3ea2387c1410d860bfc7f08dc3107a3a8c4f68edd092a14fc38789f891472a0c451807701c23b047474ed9a1d21ba2760c3131d813a3e00380e11d1e3b06353902f060e3a0e741817d10aa1e941604a8395062532747c28507093a3629a8b4c950701dc0038a831d1a2d044d14e8d93f214d42798309213d3a0e30785029c1716ac0c447f596d22d7c64087f51dd92a0e0708e0b0a6a0c245418ff30d4e0c2407c84f31dee215c42a877d0f4a1f6c08e82c10dce268c0e8831312f9382e29a8e0a99332cd45a68b50955b2ab41ae8365162d2ab65b4835916550a6e35f900080ef01dc4b3829b00ee001c5568a8c974314fc70290f69577168c3574aad929a0bfc0a082c3084a2ab43a68f4d09a21c3c29f8cbb0d661a9c6b94aada0120bfc361909b1f822e82546c7ad1fe50a6e03b8007151a0a6c5474a0d8a7e149a14dca0d06120a6c54e8b41158a1afc84d8fc115791aee5488cd485370c2427985350d4e3bdc3b28851109e215c35d84bf158a1f8c3fd874d1eaa1cc455e86210c7e0a6c55d8aad08ce1132546c077129a01dc0038a8d13451c5609c8b2b06b21c52513c35d144d2a3629a8a8d1932382e7f98e03969a27e264cca8d13f23f0435f89ed16a70c2484d4b458a7e2a4e76c8e02951b1d343698f250e592a2e0ab8c70853713dc7028e79075641fc14d4a878b9614c41cf8ec08e2b1be429a871516552a0e3a68d6294ab104c20a881f16890bf6050827082ab03240124077800e01dc0aa893905fa13bc52a88130fb61a9c6e142fd85fe1b0c277852d0eca1a9c17e8d4282ab01dc00381650d8613bc35387ad05ee2504374883d02aa3a8c76e895294ab3f5c236895e85fb0bfc2778dc3108e20547eb846508d2258c3d0851114aa3e144b686210e410836288852302a10556277874d1ba618fc0aa8fd708d225220aac6c310261f6c37482fd05de42548174077841a24e4106800700ee0554277852d06121a9c541895f12da11b435f8ff6950714b43a686d30e5a1bc44af846d0aae2044748871282ab13bc2968425150e0c24353846d02aa155c54688111026125429f8e910fb63bdc3748a830d7e05043878a92841b001c03b816509de14b44a2846d0aae20447488ef71a863f044a2894b02ab13bc296820c80ef01dc49c807715162d4c7028e79072e0eac0aa8c9885370a6c3584c9989de14b4358829b061225b435f8c878eca350a5a9cb530d661d343538c9901ca25925a9c30912da259435f909a95170c246438e051cf23f041d58a830d3613bc29687651d623e2435d86bf10ae2a4c40a8b531fae11a45454c87861232ec54680e50d561acc6434b9d82123c525a6c6a716992d96353817d19a52d4e3a68f7e80ef14b445180771c0a39e41cb83ab02aa1a6c358829b1a862f0c5a6d0fb1d610a6e36785830aea1d347cc415582820a6a03bc8a302ca13bc296854300ee1a9c6a1894b1d6204e437c8491109e215c3e088150ff63f5c21384a080ef13bc2a18b4117861e844a585111daa01dc7eb846508d225247c28107203d01de379880f10223a8c03b815519010f161e285c696831d3473947bd9de625b238ac715041e1ef238ac6f90e29296e2658e0a8e1f153c3a687031ba61c3c29386330c7e108a52ac5130e9a1cbc76a8a458c82407a513cc810de63a1c38a47bd8f7a0cb2496c35d1b9524ae23489e491eb1a943078e8c9147059449f419185060e2a083c47b2169001e0038edb000e3b1c083819114b62d345c884f305fe1b0c451909b173a03cc49548a39d8e2d343618535213a2e747e0876516c906460c88ec70d4e1b0c2778a270dd2211c40a90f51fad064645181911d8e2d2407988f491ef1afc5a948f59d8e23dc47a83c09147) (ReplayFast.packedGroup 6 0x228444e84310a9e1eb47c489b3028242f47a5c527013a3daa720c9d100ee270c1718e4112fa0c2c7a589ed0d4a2a1a720c9d109e201dc4e1843105c63d544f68f651c82268a7b2c9ed0d4a213418b89930d660d341828d669eab0b8c7a5c42521893cbe1a682790cd234da098c10501060c5c0984a238a6a3ac2218ca231cd227e2171c07708620b8a77dc6d317453a3619c8e838c0e108a73ccddf0a4d10c62188b4d1e56253a720c6c305f642726d7c7db1e9510c62188b4d129d10c65a68e791b5e23144a5894512920e7c3528467086136be6d78e409cf314ec5ce8e419c822d344a98e6986a242ca720cb4d1285380e3a58fa888f313ec1e18479081131ce1cc8e40969b058c5a68c731bcf14ec5ca89c499af01042044c7399ae2d366398b4d18e61acc3538425137627144e0874b073e3ddc6d84daf8e963f6a6b8c53b1a8531ce1848c729a8713d46f58d7099af13ec29d86ee99271d2c7394c7389e6272429a860f0de61afc3538ed898e316942cd840698bb1b4c0464ba38e9602325cec74b1f852d660cf828121c92d5e369872a96ab2d5c5ac8d4316a92e563a58ece971f03943fb4b5f844233525a6cfdb16931d2c4e24b059bce04d2581c6c305f61ba2389c6a50e252b5e0d08206953f1cb477d873294bf14fc3594a2380ee270a507c6d3217d23de3f487f8902f133483f46cf951a213a31ec5691cd10b8e03b89c305ab054c0b18b14853f13dc73c8e05075641fc53086b11f12160c34883ad053e04fc6ee810918bd0a7e1d684f70a7e12542938dbd173a108a07fccbd1a820abc641407f9f163ac203bc0770d9e3e5c3a8874f0a7613f42a58153084a0b8c03f82ef06320b5414f81410f42371407080e901da0484092817701361c6479780ff214242b406990c71c66126428e8a0e81ff23dc5ca85e90d661a9c7f880ff171e2d242e58fd8853f0b8c7cb87510e9e288a07fcad7160a0bdc7f0407f884a01fc29d87a101da05041718e531b89020673a81ac80ff3e5c3a7875100fe020417180ef01c223dc54f408180fe0b8c29d84fd0ab63e5c3a8874f02a604bc09580ff02060a7c40b90a107f202046118e85027e033c4548ddd02e61acc47b863d153d205e03f84fd025e040c860812a8e3315dc2c086d721b901fe03f80e1084a384c38c464d8b0215f41cd907a80ff109429d854b0256434403f8e850a4a3d1a31eca5f18e61aac155881685c73e5c3a8874f0a7613f42ad854b084a0c540828ef11e6a04cc35980ed160605041c2861b1ca60ccc19c851d169a18f485083f309c21b54171864d16be2d867298f5d04e52d7e7cb8751051118f631e9058969b0c541c28e53066605e40a083391de204147df81f103fe3ddc88180ad0b5e1b5400f8dde96073cd407083151de21c667cb87510e9e1c62570c31507092a7e52f8ff1060e2c3c7468ae094bf2e8c7468b608af315c42bc85e28d9f1b3c1b5800694ab13a47b246cf8d9e3d5435986a702a610941c58daf0506055c6388097019a281600480ac8feb118c333845c8e1f025c38a46cf86d6001c7aa80770d9e1a9c18a831905de1d347fa870f01c23f847418b028e1f1b3c03b870f19861e8477783151eaa1a9c35984251ca6003454f82a28e1f0dac00385350e9a380c4d946cf86d6001c7aa86b300ee1c3c367471580aa0332387c425070a0a1433a870f01da37fc62e470f82560fac66146cf9eaa1acc353853500ee1d3452a86cf0e2a03840768dff0e1e1bcc7468b5f09d21fda38ac1050a6a3c5c095812f05d6138c27f8059011200e450246cf80ee0414353853519263efc07080e914be1b3c0cf8aad0fea2d3438a46cf85d60b9436782a49927041478b812b05d6077c0cf8aad1ace324c15a8cd694ab1a9c52a83f705ee359a7aac077084a0b52709c0ef18460c640958083007643621d9c3b50766384c01d859f04153c5632e872a9de7010c0c44edd880617a2760c043200939c62b5856d0e11399606d82a49c7f14fc25b8e05168e3d8a642c4f31ce23212719c1a70352018c73a4d7189ea395c77387109adf0fe442083b6992f16a47b14c8589e603e408e4c5f878e38fa429c5fd04390fde1fb835d06aa2d421fbcb6906c62cd2087c3f710a501de03b810e96d709fc1c24b0b89d23bb2545c141146b1c0c19c4a278ea60e2250cd0e11fe528560a68526902f359c0ab8c5e80ef1a9c50c8c8506d6054c03b8a15144e0bbc29d80e1146a2c2c2af8f0909962dac1c587311b5e205c5454b0b943232141b5815300ee289c17780e10e9e2daa513c36b02a601dc29d8751190a3f0c50a86a702a628d479180cf18e2055c6d74a1986d6054c03b8d650d4e321401e80f501c2321450c803d01b62c2a38cc5350e321a945b08a271745286650a836b02a601dc29d87510abe0e3c33b867d1432325c64cc6e11b39325e3078db4990b0dac0a98077142a3f6c3a886a719313176307908c942b28543594b6b93fa1afc7f089ee9617109438c8e5306651c6629a860f16d61c645d18b6106ba064a50cc60f1ae128561b5815300ee285450c81411fb60e0c3a880f3092a109480c8b0b1f1216740568e5300260ccc6e282d90626021440c897e94330dac0a980771fb61d443a78a18961714ec2a58f4694c315ac7324a1993fa3a344da4a1586d6054c03b8fdb0ea21d3c0798535084a)))) (q (q (ReplayFast.packedGroup 6 0x842365c43b1eed1b060cf90e48beb1a94758450b89fe42c401244c18da62a7a209c3af096d0cb629c84830ab50b8e13d897e85af03847f042d580be033214ac39f0826031a146cb9d0c7e11f4288851308b6136c39540c788ce031a0a9c6d305d5039e0a08e9e81ab14e406a40b38a662c2a058c5cb0dcd024e07380b305c6054c0b38093016213a427890b913ba27441d38c228127059c04980b313f1039e05982d481c73c8c7a040b381260dac059853901c613f406acf0501aa156a071c36b01c611fc46280b102c6254a071c61f1fb6035624187548167024c171836b0a7602cc27e86ef13c6272c27880b08167058c4a340b1860a0d4414d4093860a059c171854902a61a9c04980b3065a0a3485d90b913ba226c44f86c3069203f424884e90a6615047f08ee51dfe28bc07380e3107a20fc1ce860b0b2603543d587ff1d22373c16b82d30b6e014c77a89e7052a142c37b81590162378a20cc4cf0a4d0cb605986a706d61d6c67f828d8166024c0b181670a9e0b8c0a9849513ba14f458a90bb184643cc3d683af13663e2459840b381261a9c182836b01661d2c7ed86b31ae63e5c18f40b381261a9c1718d6f01660cb420c828c865b13f4260847f0a72156c23a83050a9226944e989e9065a27ba260c53b0282276c7c8899e865b1b0c07e84f1077e12447c78ee4816735bc04986a701660cb420cc47f0d950cb6171828d933e1eb44d740b38a6e03bc3d040938d4e0c140b382e30a92054c1468d370fa61acc69e90b91366226c44f849109d214cc09c83430df21d9477b87f709821b0435e884f10ae215407380e301aa1ed43e087fb0fb6056419680930bea1284373858f1bc6200c05984189a7b1b4c1b58153217e3adc31f899301a6279c1a68c6d816a31b269bc28d0d4e0dac3ad87d319ff1acc6d447d385c60a3460986d30a9e125416a810509f2138477880ef18461f4c6d78317025a0ec47754c1382ce2772146cd4307660a3472086b31a8614e423f8d6f09fa156c23a8c13069a0c144f789b513d213a42998139016a1d9477b84c11d1e213a609c6a7132a274c4da884d068617a44bf85cb1b5517862998eb0851b39043598d430a7211fc35383050a9e0dac0a98c931cae13f4082855b08ea34f4115834d01a6359c6098c6d062e17841468cff046e34da69ec36b132a274c42685e912fe0a3c2e5827b1a79395e6498d6e9c83350c369861f09ea120c23a8d6f020a37946d7d0f301de308c31e9091025935be0b1894e9ad303bc0964d4382c60b8c4ef874b1f2e251a5aacb890b962bea5a5c53908ea406c35c4b318282149c21a8c22950f13f42ad48f7883a085430448f58d6614842898f89075e168c22347f98a5e1ba62778ff68d9f19047a844bf83fa17a21d9c74b0d8d0eae25e8dae85c7059c1d541318c7e0a7a03bc2e3026201dc07784250a76350c27e80ef084a308c29d855b1cae16a46b78397092a0eb427e812d020614ec2a586e880ef0eac03b83b313810eae098853b05c613f421283ab215e12fa365c9d309e21b2a1d5c6cf05c604c427e853b0ab6152c04184bf092a0eb461180ef1cae42dc84083ab1f021ba67c486b10b0637747a546cf8d9e0b8c03b8425063a1ba425f8c2321b203bc01d812a8dd301dc367831d05c604c427e853b0ab612fc61180ef07f204aa367c425026214ec17184fd020a1b3c82784be8d9f0b8c09884fd0a76156c08290b7097f12fc1d989ee897f39a417181311f2e13f429d855b090a1d2c1d98425215e27ca218c36316610ece25f82e302623e5c03b875500ee0ecc25f86cf21c60b8c09884fd0a76156c28184308d9f0b8c098810509fa1b3c177812f076612fc03b86a7139214c427480e1094a3a2c42a88f48d9f1b3c35f82e3076612fc09884fd0a76156c7cb80770eaa10c629884e9093a14ec24286a70dd220fc3b2843116a91b3e1d984bf00ee2722209c8f708250ece18286ab076612fc36784e90ff21afc1a88ffe8ff313a47fd909d13ad1b3e25f81310a760b8c27e80770ddd0ece25f82e302623e5c03b8755097e14c4274849d05c604c427e853b0ab63e5c242867f0d661b3c84e86bf0d4e0e7c24e8425150e260c18b83b31ad11b3e84f89d68a070bdc4cd44bf80ee04c41718f9716921aac09882e30a763e5c3a584bf09d21b2c4d281411f2112fe35583050a060b8c09881051f2e1d2c27484fd0a76156c23289d3150e0e7c84e8413097e1fe43ec83e700d204cc18b897e8a070b8c0988f970a761d2c2988491214227a418284150a0626d43678a228a0704c41718f970e9627a436984fd0a76156c23281411d6e188430790a30a0612fc42787e3089910c60a084e90ba63b3480a441389d214c4250429f8da63ada098c077138614d409889ed09d21a9414f897d0616104c4d186c31695104e03b829f12fa04c472084310da627b435289c30d66104c4d98e73217e1d6c75b8f2f1325104e35284910a6a3ac44278a8d13ea104c20a881f13cd0a7e09889ed0d4a13a4248853505c6390427f8077138615240418fbf13461b0c17d80fd0dd23bfc41e839d0ffe0ef420685df13e904c603b89c3026225f418582e31c8213fc8548c230b5203bc21884250d6237f434a829f063a03fa14fc0ef0a9e0a7a098c2e31c8203bc09889a300ee020c27f90a9184616a41d6853f092a) (q (ReplayFast.packedGroup 6 0x1fc4c8885d13e62d044f7485d8f6e024c4e0831500fe0e144f886a70d663c0c4b2871b06ca1d4c6b38285060e25ea3dbc0930f6e27022f8c7510be11ebe2658f0885a71d44363407f85a626c44f887af12ca01fc39a86b30d4e1cdc4f989ef190e317431f899113ca034c1ac8c6c80ff27c43d7896505a626c442e807f13e624b442f8e911ec901fe04989c113e221740b2894b062a04e417486b3052214bc353807f06b22644426897b060e35cc3a689ee90bb27c44f6886312960c24279885d13e60d7414d485d93e2252c184809313821d3c42e86b30a261a9c6b982bd0aba43dc627486393da024c4e08f970f6f1d444f747af9d8e0b4e16987af1db625923d7c9a10f5e26c2169c9b105a61edc4b247eb82ca27b23dbc9a10f5f1eb44f842d39342252c07d82f513620a4c3db89f306ae1b2416987af10c23c2c3f4c73713e11ede4d889a11296024c4e082f5118244344f6478585261edc78545498df243c2049c785217215243c289ed0e8e05a44a581011d8e371c04989b08a9315244b2878513da04ec754910f136239f487d47858fd225942a4d0dd13e105662a487e70fd6130c3c281588fd327bc4f88ec713420bec79589cf09e21d143f4886313e60d2c14d48639e56273c29d874b07662e743f0855f13b627942668465077e10546f447e993e21d1479589cf09e23b1c4d086c30fce1f6c7644093934227c4887833f06d627cc786886301261fa44b28fcb129604047cb910902be1d54232848308fa02bc79589db13ca38c44e74fcb93420cfc4f88f0d10c21ebc07d8fcaa21f26844f682f1221b27c4885c6c30fa901fe37c807ea21313f47335107820601ec6ed51059b463354881c2251a3543ee0b4894a9efb11dc6e786350c762d1e309858689ef11a47eb8f7d101d12ce5a384b70966110c27b8f62a1f309842df8e2aa1ef252c4bd806b139d43962cf83b8a11f10ac1ee83a0975313f42b0446f889611ba1f8c67d07e217a2594c4cd05be018a3a0cba90e81018e71e81ad00c61382590c56b0ada087436b864104dd24c63388e6c9227423c489874512610ff61fe90b0963b2c84594874516392c863a387431641438e225898ea1bb1d1404950db8026002c04442b3a1b631d466982b31971436e6a78c7f0562323a6a7c2bb055e353a645c7430e6e27e2018c031005e00cc645403198ea00c466450d185c2419285eca3700aa3b6c06750bb8252101404550b787fe17a285ac52502c142c62cf85e6a15f13fc639802500f61022854c7511f85428e02a8a48982726f46098960962b2c544a150a199aa32441578d50a13f311c1f08d8ca13b007c00880aca137007400780ac883f107c2315099802a006c068474197022e9c3a08bac97532ea45c1873d16f52ea639f87491751425e3818752961b1d0c58650958e86425281dd03b00e91bb627786eca12b1a9c3fc50238b1e0f8403a90230741424e3a1873717512ebe050821681e313e40788bae85431a5415050918b1616cc1f185cea10f163c406908187423fa63e5878a85fb16643e58fe88433086417e821ca0f7051c3818eb704ca0ce20a1c097010a009438a814321a5411e0dd9046a0b3181410e504f9a9e334c1548d609a930a4c6a44f558aa204ec7aa502f8e9e3f6a80dc3151de1405609d8f5d02c140262fe85f90671400622d845f079603327fcc051046e06627fbc13b02b93e4e73a8f929feb181410c4f7d8a8a14b47be4ed7827628c43d08ed71fa93eb673986d3043e181439545098e9a3eb20acc50902b13fb6381872a9fd303941d14fe587c20e823fbc6ad09771fdc25d8e809e5f181c10d47d589de1f5265dc14101523f9a5c2c74717092c6e65d831e95432c6c550414982923cba775c4e51dd5128e27384a29fb313fc8584fbd89d23fe27dac6d31f313a863ec8ea09f5b3e2c3208283011a1c0434386131da53da67b48730989f022c6274f918a5e13943fb4413a026104c70b4f8f893612641514b858e722e127c5c74d1f7910662a6841b08ee106435c4eed89de3bb2720ce411d353e1e26e82ea9f0300fc7294f7f8e061b3a582c7030282153c19c8b05203e134475b4f6d86ca32027b2c52f1ded3d5624b8fac9e9718fc7474f499b4234641118d329e2b19cc78a4f418a5e39fa797c29921a53c7e31f875a9dfb106c22f40958d560252776c52b1dd93bae29584a09dcf106c20c84629db306848674ec9860a3b22762c5df080d3a3e20d8fb4998312542a6841b08ee18ec6604e798a9a3bf2734c54d083611dc31d8dcf0c2618446d54b4581c22d120aac43f086e116a062c0c502a9395e81283a09c8306941384de38f96208a6d7c41b08e63e12433c86704d533066608e789b57161c6ef8ec49adf03bc09547d789963db21f3c7e70fae0f9a6a1c14b1e92009269ed0930e590cee0a0833a94270c241838a129a6f2c14052821a876313e47c084b1076200925c7c8090f252cde2588ee709652cc60218dfe96370d4459b4a4180ee2902585c6bf1e3e425a54fc1bd20991f660bc817706650f9e1df846707cd0fa63ec83e8935f16942d18eb2933f1a9c04a47bb89e60bfc36187ba91370d9458d445188d202d422848038ae6185a058c30701611f4e29987f68f8315fc30b47ab8a662e3a37bc6bf0de63bfc374842b1db11bbe02a802481ab13f406a46e78496) (ReplayFast.packedGroup 6 0xa04360511f82d2447476d886ea23b059c43a511b9a3634d41118da288130214204504f8e2240648424ec5872e0e6427d84851d89175627285d4855b0ab48274e97835a09ca275c6ad1d2d128e068815e87cf0e7c27584a3018e04541f35119872e0e6c88bc541088d31261cf8c488f5713ac3d54719861a1afc772410189fa040438c44b189f212c237bc6a50a5e1d0c27786f68c63147428b84e08c5f17f481545658c5e15943184b7f96fe2e145d54b7f8e8a1d0c5bf45598a72156288ac25b1c55444e1f180749c1707d47054fe78a7642a2641c4cd0fc1281604b8a0514910a6e39b829a965f1d0c39c8b2e982f30740de8c9e822f045c641811b182d045e08b8115186121067f3821b0af60a8a3d8c3570d921ec4785483b907621040424d438676350a755c52708663d1a3d8c7b11d550a363a5828c9d5703ec1498eaa9f7b1aac36182f71f793e0e18a8f82a22313f43a887e0a21f097c1454f93890a187a79dcf2b17d51aa612f8ff68d3f1aa434f8f3a9c5b14e47824045808a404a692ce2d1f2533ae12b8bae997f040c09941c7838e349467581b3197d071e0e38caf037632820e3c1b5038e338a886c49d0d652de60168b78a1f718cc30450f1990e18e47da50d98f6e30927acc641011a3d6439750b999c231641218d06a0f700dc07a4cc18a7a330281ccf8b011a3d662928f588a1b057c0ae84df0a1940de23d8f848aeb15d42f3501582764054813c03d02a14076169861ca01f11948034eaf867e3aba78acf150abd401e29d855e9fff3f6c15e4fe58b36196430b4fe3848601443c08fcb816e3da63bc87909ecf4004069410f8876043a789c59f1ec53be612e90488233046401480729dcf138417080809dc316c42e788211c4e09144064e438082390c7a349b1809200b42c983dd1362423a718c4f91d65388633f875a9c0b07147024e1f806a025c861825f217a36bc056419b9c4e209c3b7819b0ba20bfc0394e058b660f842c99037101937b633282729bd3015c091808487f306e42d9805120710ed61fc83b5010d17960f385e49ae70f840e8802b0b2a0e843e788270d4e158a6b5c7d10ede01ca1dbc041076e38147174d679046209c17e876d00e532de2d98b48994700e46514c9994c21872642cde30ac50ed686c83b498db096c16a47f3806a021a251c7f30945054e18a815288a7189c22947a78a7e03bc3d34c4f8df21b0c17d889710611c662a88ec70e31306635286bf1ffd050e02a803502851fce3f987e3018d269e4d38f6897db13c43528fe297d73e5c1d5875497d340bc3a78b1b07192e760498b32823b04ec08e4a7388aa0cd2533ca6706b20d6c5394a6794ce0d945714b818b5638841994b798b1e3f9251ac14714692db66898cf5048631925a4c199206a17321d3c53d074e111a5a0cda71a36091467e4b3f8a9a15047734b1181961ccc290852508c613740b04adf860a1afc39f900694a314cc3528ee2940727fc39c89f693e73e3c6db86990a4d27c60418dda93df017c13081a690cf1d0c5c046c1833e1b04320886693db1aac1848a5493b737ec2fe8e610439007600b801d01a11ee609681fb025d1d9624c82a48a0b276c4e343ab87563e5c3a78b48897b43744ac43ab9db627b2195c6f90d4e0c1414986c30656141477a8765109e12f470f432b8d860cac77083ab0f7127b67cb874b13cb27ec86e896885c70b8c4e249db92ba273e03b89bc93831a9c3568abe93631f443b7806e9343153c5f4499196f20e7c5b6497b863a3c5a04fc09f0276033a401c5691005259635a8f3892971a9c6f6492b8d4e1ab45bc43cd87e6016c1e648978d4e225a44cc76d00e909b60ba817704d9225e34d90f31bd9218e194824105962c4242ec67f0515211e7398ff5196e1caa3f5c7eb203a403c68347eb995a333c1118ca68fd3358c66a81b519f91b7e3f486e50dbe366a3f4cc991b511ede0e681c1193d1df667981b519951bb66418f131ac10ab637682ad056e32e2376ccbd0562350232ac6d305d21954396445988b2034a1e0c125006e07ec51b43bd847218b208ec53b02a2024e01e83c080ff0ef44f88093138201fc1ec89f30d4e1acc08e8f4d09b639cc4d087030e8627bc4f68f8b140623044c889e501a6259405a8a5087b31fa41dec11d15be27c208ec11d0f6e27b208ec3bd13e213bc42e89a10126270403f811d1e06259439a89ef0e9a27cc1b1829a877b27c442e82f7134104764f8885d1342024c4e0894b05fe047458d86b30d4e35ac1c2867b13dd047637689f110ba26844a582ff01f613cc361873500fe172458d86b30d4e3d9c5f68beb107a211c3ff877d077a050408e806907b2273c3db89ed02ca1fe44b2846502b6133420746ed81c227c442e89a112960bfc03f80931382226444b81410fd625947fb8a311466135c0ad87a1012e276c26e810b0a2214a429d8ed5004a27b401f8035103641ec132860f0ea61bb41c29027167d1bb64f8885d13421b0c39a809313820af41c1897b18322064376867908b624aa3f5c07f01c2252c3d0853b0fd5217603f80931382218c7448965057a27c442e894b06121cd40b289ed1df214ec03b89f30f42276c35f86a701c211fc87b8c8490c721744f8894b061227c435386b31ac121764f8809313820c5435986a710ba2b8413f897b060e358242ec0931382))) (q (q (ReplayFast.packedGroup 6 0x3c447724381860209e41c04b15962a3d940b4816312cd3d964e1816512b92c8e05080d0869b0d341a7835114f10d36591834d15651cb639986690e591e26036878920992e6e39d8b9a866b153c2a6833487db167c1f64f458082217a014c04d101a0f8c0148e769e833e942ad46498dfe1c043248bc09e5f0d4c53f4f0f8d4e3fba77fc11f1cca0ab277acc45188e1c346204d419b0235046a84ec582ea05dc1354ead8dfe1c047568bc09a830ca468d49af9d8a3092318c1110c610ba61748c8685eb0bd46a0457786263e8a1c6c9af0d06167c2ce8eb285d30c540a9857705d20e3406d885b02553b7e2c585ef0b9a41c43154b4980a216cc11b8b489d8b3b1467a4ed989f22a4a764c243049633e2762c1d1193d1d9624d87649a830a4c6a04e2b84c22eba580c47f0ea52b5611c8e2a94db2b54580836314d93a9616183229d432f240e58bf89a0706fc6814e9d846a411a74cc5f71e713a0e2d8858d03aa390637085cc9c5716d40cb4e0b9bc6173a6f9c4d3098a04ca69dc6730c29340e2d98ff8970b16440dc85b30b9d143e28f850e953f08e454f4b7f824a41ea5aacb7f16aa2e145be4a1d87c22872328c65f0bee1942680c6e5138d338e20190c099b3012403846ef80a209340ca4497806a125c24d80970ddd30d62628c34996306dc65747ed88561fb2657c5b5208632865c7862c991f410c3c88779017131be33f848e98ab15a42b5864e941b12545064b7f8e6e2dfa60cc4e71dbd115e2a684cf08ae149a5aac73b16fd1bb639d89fe823f1bb408f8c75056e323a594c4f105352c6e00a801b0199216e0f2885a8fdb24741ee87cd0fda11ba479c52f09de3a944794b1187c20e8a561c6710c352af626f8b2886571d141954a27847e438a284c8d10a1128760169086942700b481142fd805e0bf245dc533117524ce38090fa92471d3481c492180f23b620a9c10502a5211e3698846923b164c84749078e863d922eac2f7221514b629685d490df166443748ff8bee3f9247dc201217523ce39b8f4491db1a4472248e78072382a053c0a71d0523760538f2e91a332c408048c99e1e040245ec2611c5615cc815426d84da39021d8c53d0761141e35f8506917713a477f44138a7a104a45cc7451d91064e39b8192912b1d1477a409589d20252448c7391e81222636a8e9891070c14509443186a210c2437c03307490bae0d282ea90bf150429f8e2e90b7016477c46eb89fa1d6a354c0410776110c74e8f9484cf099c81645298a521aa465781bf19b11aa60dc81b31a7514a66808ce3039632820adc5510a4e134c0ad415d88d227a2005c1770016007c0508410828b2ebc10b814502b913de27b8d03047e315227bc239046e31ba251d0511305102655e86a515850f663258b108203102408084a3185a427445786eb01ce128c27b85410f42038445088b507b21bcc84544a38946444445444a389461baa204c88f020243744574101915e0404204885b117613cc294890710ea04ec29d86a911fe0c34754908311ce1d1448186c31d9a3f7a354c875081214a442d89070a7604ec2a884970d51216e080852910ea22bc42d88bd1d8e371c47984cd0d860bfc83f892310be03847f087350e6e287c499485f90ea16043d085131d411c86352872090b70404251d08309451fe607a87a0820321d478188750a52102448383ab020114a643a85291db610243fc8888906f1b0c07d87fe8ff3371c266907f1e423a2400f801901a21fe414188a88ff32c6c1c246eb88122222294c87508121bac47f85291db621d237bc4cd1b8d1bae44781691e0621ba26bc4d71d6d13ae29984ea8a5305a445d44f78e06153c1cd849702823e6a251c1410a76008c7ea4409915e128c44a84f7115214a429d840921061d44169855f08ca01fc4488bed112514a629484f71859195635289288c9b1a9449244f7915214a4251802309ee193445a874d0aed19363d688828aef0c5432a44f7894644441cb8c230a52225435f86fd02720e5c1cd88a107b213bc295873d0922287427b892d08ca224c42f8541088e3a4435288368a5321d42bb84a3112a007c00c8edb117214a414180d11fed14a67048ec70276154419384970c9a1be4294853f0a821bac1c2838b05de1cd43fc86f711e6248c1ab8c188def216c1ab88ef0dee23b242dc6bf1832216c234891c8ff323ec49988c9124224a436182ff08d21a943fc48b9894604ec2a88327092e14ec354c8c10c9915de2518327092e15dc2a5853b10ea230445c457791ae128c00f80191db6233c83f8ff70aee0af446883848aef128c46e8ebd09be3b1c2bb87311f9e1aa4190838c8aef15bc2bb85e3094623748088ebd06d60e5c00880190e6a0214253848d223237cc6c7800716a9237676388dd0642289c25148dd919e41fc2518753057a007c00c8ff7071a234613f80d0919f13346df44fb919e17d2204c39700220e6400c84fb1d8a121420448cf85ce3b92463c4ff13411eee07d87ba917304ec32644a39152223c88f88b909460eac437816310e9128e3a5801f00321f8426584cd011a128a45cd083117222bc29d8581064e15f43848f5521ba233c46e90a511a122e629d8581064e15f43848f552106120c8849121118e437445c5121915e058c46e912111a11cfe39f8076a2430d14528511f911e447c45046c18da6) (ReplayFast.packedGroup 6 0x29645af450b8a160a142db8990947b3ffc1c7489b9546226c5b74a0785d216dc181499983e207cc52345b78a1616da37bca41140d16de7968a788a171bdc3f043038a160ba4744830285cf0b9c44a430393ea142c174830307120e2c14285b68607142c1818edb16fa2ce451e82ff15810c0e28582e902820c0c74f8e7d0d6636a43538bab169e13ac5cf430386062b022dbcf0306410c0e181899880a716dc0298198952f174c60c450b8a16259a3d8c6411e850ba617488cf05d23b1c54b8aa51366268c4fc87b112992a9676d82e8946f00d451b4a9785d21dee09d850d0ef6054401e8f5c948f427c6ce48cf919e1f8246acb6916a20d4c59542e9963e0ba446a4a419482291a53fc93d016a25224e7c95d131202d44df48d591aa3cac7ed8f771b1a29e44e78aa494f33f6c7bb8d8d1f2e2ac45ad48d59b5a259a204c3251ac50d6e140831c85d30ba458f84090a763cb43f08fc309ea3ddc6c6835b03220f9e0698c6b00fe23541cf8ab886b73cb43f084f51eee363429d855f1f863e5c5598a970322363468280d318d60f9c69a82850cfa022c6c08d9d213e0d6c53c440985d22c7c0c88a7f1b010ba658f82e908120a343f084cb1746034c63588d500ee41c246ac98d016a2762204c28d0a763e5c79687e1205e3ddc265855f1b1a2e8c68280d318d60f9c69a866b0e610f9e03f895f12c62584204823f07cd102653c839f14f90ba61748d5312cd0ba617484088a1727744fb440991aa234c2048c2309f214fc87980ef1d3e04f409f8c971bd6142a204c40919fd02fe7b480be9563058c5a149cf939e271a54dcab715622afa54bca9715352d6e4b0807f073e257a5a1c95100ee251a560c31f1ac52ae603b89d495672ae4560839f1565037606e852693bb01dc4ee42e985d201dc4fb42e985d22d6c5cc87ad168536b64ee80771b81354e4ee80771fdd34165048a0b073e281a639cc7312a126467ed89911e5a3ddc6824991937a3f6c7968f771b1a01dc4c84d1d868a256a682caa51b192c7e58f861b1b452bde03b8af6963f183c4ef48639a3a354c6d688631a0910e684284390c3d2bbe2b68e5e954f18143844aa5954e2a92421caef134a210c58f512b968e37ea5cbc60f172d44a65718dff008604aa893c17d060e0b02175c6d505d544961b08f0c9497183c5255123999e0aa46a64b738c1e2dca890c2411a0d447e4b9806b1375442e3a88fdaa17707843424985a176261287dc199171e18aa878c9a3065626ca871c3bf13d1434627486a509491f0e17d87c316051e16422844689f714cc27d43bd8b6a0ef237ec6fd0f093b5e7818ed68a070c142814421958a108247bc70711ed1fb601687ec9623163c58848f38e8623ca2fac5330be9424617782ac957b134c55e4fbb838a42427bec3991f750cf6381833c9d33196c74c491d805a2472087c041021d3ba612f8ee8964315a45904deda1a237b26b3c41b1ef913ee3a284fa805f00bc6b34ee1838a3b823c2c3570f0920de27988368beb1d142fa47198e6e1c627f1c0911fc50fe62c883f89933168c64c505f8496417a5f6c74d21e12fa62338bec93db0eac5f4433f81ca27b2195c33f065531ce86e8938881f31cc20750c18896094465750bb867e0d1c4c350b58c02413a592c41516493eee2b785811f75290e1cc839b0dad19263248a42a14b357c685824b18b5423e7ed807e87df0fbc0444b2588ce113a32bc2630cad20ee24a883a95f32c945a1818f15f1422e1bd8d549f7718dc1cd8fbb0201421e2b18a2100e941ee6c78ccb037233ca54cc013035d2a5e54b839f153112967ad84a49e0318fc7805071932e25ac4fd874b051a034c4f580b518d52ac61cf8ab086db36041b68d62a0a31b4c381872c87b30f645b181011f490f661ec80cb09be057a756cead1d6d3ae662c8eb91a0d3d0e398872f09be42d2756c4df1e850cf60a3833c944b10cc21e852693330bc4512498593320d044c24e759a46349c1638ce08f5f144c3d74d3d9c4e2032692c1b319952dae87e848a968f1484291833692533ab469e49279252249c01248458c222d1a36bc4630201114e15e8b6a87d30d7409c86fd0f090b866928e750dad02c627885cb016201ac1f4884485bf0b8416f8d2486cb0d9405a84529daf1f6476b4fc782e605d47e3881910ed411e15182b2a07305e40b982b2a05b06e46744a3f988e33540e88d9c9107220c51f4fe59fca332a811c6910dad15d62b68574a02300ac516c04d0b6628b2529d011055e294a808cc7b044231da802c4c90996171a7fccd17047e315a71cce3904f93f9668882211a552d7e68d8b5f1a692b161cc839b08b604021fbc3f7151e2a741ab8ac49f9f116c132864311ba117260cc53118312ab666f822119c118de32181010c6d29fe7e78aad14fe0d6c5624237846e337a7efc03920093f3e5568a9c9f4b03042084fa38072077c6ff4045808a3aca727c5bb0bcd2c360f08e0e95c700e46ff4adb8dfe1a443994ad19e5a1222567cfdb1f2e03d2565c3331c9e0ce2533cd55198e299c15b82b51afe38a46444a679aaa331c1548d4494cb299c5324ac995a22b245658357159d2b46568835b06a62b6a568cad106c22b8a583cb0d160d2f062b4857317813e6e3aa855e9f2b144c3954c9d863232740954f658a72157a788c5330de61cec18686bf0d4a)) (q (ReplayFast.packedGroup 6 0xd4221859b04da09c402a814b1c9236ac38285bd1d6a359c2ec90bc84db166c0bb8bb900b241940f680351cc6052c13642998c32098a0f6c1ed21f1098e2cb8d951b461e5c6ce858b1a6a129c0b8829904c633f40df85b32236099480f8c6b0456340c3c98e27100e1e6c2e7827d07b60db46c681f51bf9098e0ef85c120ae098c88d42998f2e165c3458d951a6a368c6ce84a702e2369c56285ef2236026c7d18cfd037e08e42008c6b053207d41c582e28533358c01c81731a6a01541c780251b020db416389a510860a6486f45978f2e129c0b8802f1b4636742c58d35007210946068c11087a10ec6c687f12236026c6fb8265203e180c67e8c6b043a06fc6818b4902821e2c75587cb0e0a0cc431b88e703ea2cc46d48597192118de6c08cfd1aa20b2c0b98d6305ca1b7c4d285ab0c6d1fc601c86831f46446c52387f103ea37fa3f8cda71a6a33f411c8d9d037e00e40b982711ac6026c69a8c0d182201541c78d8106da24541638ddd004a26944218eab053241623cbc4a703f205c23b7cdaf217917ee02c81ed19c505c62fd8a5902e11b160cc822d1a35186621f802e8bf7368c0b88c471a6a446c30c8d950bf6407c6fb822b19fa38d46ce862f901a40d47dd45fb9b4e18042fd4619988e00bc212843b1b1a17ec6d3901f1bee08ac67e8a1d1c6a36722fdcd8d0b26311c01784251c6a36740eb846fa13e0f9e5bc83c59bc641120b8cc47005e129c69a8cd5039200ac212843f088636546c6859907ba0e845af87d10ede33640388c6b009a18bc67e402f82e200bc1e2846f07ce1d8466a43e788de0f1401a80ad1586367404b8e531a360f9c2fd865f0c3517ee2c88d9518d6369c22585f304963734417882502fa16c465785cf19fa0f3c0f290da87cf0f9c237ca59078a335469a80351ca6088468d43c594b20f12200c44b195d0f1666a846f1b3a164451f84011b2a311c1e28c0d182217ec20580410b4a217c7a385f90c3917ee1f185e50cbe369c2d885cf104e1db403a8975050a05a44dd446f95860f12200c3c507cf19dc30d43c594b20f121e3c02d0b1e33645109044878b311c69a8cd5039200ac6068c11078a36541f38d9d07c616445168cfd02ea1004205839700820eec2d286a90a7e0f1c6ee85fb0c3910066ce8d35188e36541f185e513961a2423489cd0c862ee44c58d1b045e36021f3c59b1bf22d7a1e2ccd50aa60f9c6ce840116be426c729909d01362ee42fe8853001a00f40a08c9121420ad415d8d631b5239442d1869505b20b7430c8e9b0c6e0f12200ccd50b22311c69a81c90056123c32e8da70a16427c8228821104e389c3b68cd916be31ac3178a9f19f90f9e2cd866f07cd00be0178401152233546d180351ca6440a200c46f005d0fce6f4808907e61004773446f806a11ba253cda31a6a089c66a402f805e1b1425346fb836237fa362cc471b463a9c6ce803f1ca602b468d809718d6383467e82431c0a159e3008d8c894f00bc01f846f9ca6446a0aec15d13bd0ef60268e77153d046654f8b8f077900be6d18cd502e200bc1138d34809f046c03a402f99aa311c6d18c0d1822089468d809b005e06c451f81b7039a33f46b185bf04aa41d409a81a900970b64777402f9b4633541128d1b013630cc6d38595188e154c02583cf009e3654729803d008232446c681191b3a129c822802f009201346358cfd1b7e31b208cc09b1866369c33e848b08920464144828b03fa0e2208cc5ef0456095c12a8c6b196233f2027c3cf044a346c04d8c331b4e00ac232804f18d60124038876f0fe2183c237404f813630cc72682570c0e3e14502404b9b46026c6198da70bde1654015816d0aa6302c60781191b2a394c2478487007a010433e8449192236346ce83910f2e0f842d88821104600bc2b388050f96012c027862905760e8c36286fb055e13943474119813630cc08c8d8d0847010472941198846368c232842b123a2bd45c487d10d021dbc7298119007a324208cc1e703fa33f46b1804d02311e5e33e866b1b3a369c1f090448ec3169c65146ef87b60e822f2d0f513bd142e2d28f6288470f8c1ee8d9d1e2636321f3c6190bfa2d7a181cc4719aa28fc0db859b0bca33f2174c2c70ddd084e1638f3282e30c0c174850b163e0f9c0b882131fba2d7c0a0853b0813409c85642139b4634d4520911a82e305c433b900682e308ac7cb853b1d9e022c6238141064e368c109840919fa096c12e825518d6369c68d8049012217bc0b882110f2e108c6fe8b811b1a413c6d48391005a43dc3b0849f01ae00fc07a8c908847089466a4409836e071466a8ea71b39084e62382131a36089466a8e0f1bfa367484f860f15e9084e141822b181a304410a821304aa095c12c8cfd18d6369c2f78caf0892112c2118d950a4e19f41988d9d1aa238146c68dfd19aa0aa420443e78606142c29d8b1f07ce291c5dc8fdd16bd291e6068c110b6e446a1f3cf970a763b3c04582870fc242a47ed855f1eee133433e8d8d202a36741f3909f12bd281e2d085e69323367484f89748a170c0c29d82e9028230346088b1f0a160a045038a4722362d7c2fd8990948f0a0469a8a3d1482368c29d82151d9e3e5c79f861d215a01042ee8d9d213e26ea520c22719aa00fc85649918b4e1872285c53b181a304428585b7813604d2285c50b2236) (ReplayFast.packedGroup 6 0x2a7c11c87931012159438f8ffc821f089c66885ef0231027e243809f1d0900be017810f06fa34bc3078afa86fb043c131802f15f6159c3078cce821f0004131810f0fd607ac0cd8047195a0df462c404787a233246688c51197a00b402343d187a20c0a0cdc09b00be066a131c263193d066e715826110363a24066416b83d632f41bd83871389012e6f889fa805f00043f5804b195a333c6688c9f0b7e00bc45e8c51047e05ac7fe871f033505ae3078acc805f043c664802d19a232b43f5802f03d6314465e80478092011a025c00120f21fac04d826308de16fc45e83030ace012c7fe816b157a0e2c0af815706ee29a20cdce53001206b462e860f15f905ae698871f02ee348c1c3819b06e22bcc2b58dd30439012e5f1809b20e641d40b58d23009604d22b3c0010fd622f418185bf20f20f4455e8ffd06ea0e2c0af815714d111be00087eb03d600bc18183d106fb348c0b5c0490056046c1be806d0ed61e1c0b581571a4d0f46024802b044e35746cf804786f608fc023827c860731641138c6684c733841138cf6805f026c0f58261103600bc502419b870e348c6988d270e3e0dc446f864915e505c63868d32808f1e743b49040805f3eb423e838716a900060008171008e098c3b085a7188e3a9c6ce802f036207140c48cfd00123be2017c001008e098c0178761188e10942218ea71fba36346ce81db03de26642c7802d16f233f46b187c90f9e1f4402685b30335098e0b88001008e00bc66a826303620c0c623885b19fa06e48018d9c86db00d46f4430399aa17dc32f8069036e28fc1818cfd0b72396c6eb8f9e84c7011c0b88001005e098c623846f1a36216c67e8cd507a231ac47f8d9d0b660db47f4878087a3197c12f910f051207ec1c4426399aa011c01783d119fa098c6ca804d005610942218d8d0b320f7472b446f808e05c4000825917710f4666a8171008e17dc000865f005e09742e086510c9e106c1319029035606bc0f18e731ac60adc15a82a91b5232447148d5084c71864023c171000200bc6d183d11b3a098c66a803f0df6098c66a80471522311a023c26319aa10940238cfd0ace11bc6ca456782fe346c212843b1b1a2874121845518d511be7dd88230f962de42b3445584be19ac22a8ee914e629240858ebc808f01a412e85c103b606ac6fe80471b1a427c5bc802d20490f460b880011b463a9c66a8263a20605fe12c901e82e300040178da702e205fc3b08c4704c636741e88cfd038a16c462384250886363484f858f07fb382c5bc43d1800205c40bf81db1fb9098e0008ea702ff05c40178cd502fe36741318cfd087e110c1b68d951b1a1f3c1ed882717090db62c88425087e110c6ca8d8d00661bba131cda702fe36742d88cd50b2205c4000802f084a0db468d843f088636546c6803307b60e843e487cf100a209c82f85cf18d6098c51f436d86da05c20bfccd502e2369c000802f084a19c472e8cfd02fe2d0421f84431b2a36341e88c4703fe0a621e8c599006606dc02683dd210240fa1e2c04901710db6000825517710a66144826d9c3e09ca0bfc00102e219c42fe8eb482e3369c000802f1b460a640b88d1b044a1aea0b8ca911b4617bc2128c0d182233540b685950136150409a822b04ae09546358cfd00a216d40b88d9d037232dc136903f1b1a1e2c1c887cb100221bc34e849d19fd05c666a80350a82026c6068c11026a095467e85b504ae31ac0288d81045616542f784251816303c0ff836d02fe1fa40b888fb1bd236542dd844b0c5a20bc416875f0f9a067416682cf05960f141fe8d8c878b05b41c8886f0742200427386a107a21bd4347436d80a216542f78425207e1e2c1b6826d1b190db63e585b502da11ba14ccda71b4600040178425188e0a641e28d1b007e3a9c6ce858b0bc61bec1b645e39d4e36746fe843b03b636542cbccfd08030f8c77043c5988e368c2f78001005e10940c38cfd078a36742c581c506da09b66068c1104d90f1675380008533311c6d38da30bde00040178425181a304466a8595044a346c14c8cfd036e0f146ce836d04db10ec1368d95218231aa1e2cda70b6a06dc6d182251a3617bc01783c518d60944821878b0b2e363421d84011b29165e3e58da30b2a05b42f7842508df0e444378801093a1a8c3468aaf1b510f160bb8001005e303460882571c9a23742b9857b0afa09b41e281fd051219f42a08784878b3044606826d04ae23741e2911684db095c04d826c878b095c33e838905150a666d18cd5044a346c04d8595188e369c000802f084a303460882550532367451f826d06db311c2378d8c8533368c1128d1b0136000412a821b0ae615ac6d3802f181a304472d81e718d6178c33e8d950fda3634136c4410269098e12d81e500aa29246d790c282e307fc33e8edc800300bc2128d3502e2098c14c8d9504da0f1401c85a706da36740c481b103be33f400084431b1900062d9858f07b6173c41088231c4e1f2c68183a118d6000413286c4894f20844118e270f96066400083a0878b09b414c8d9504c600bc66a836d1b3a2d7c6fb826508862ee467e8c6b1b1a08ac1ed83f886db098c47f826d853236541318171005e2b147ef8da71a6a10946068c1119aa2d7c2218d8d006616641368d9d03960b8e1ed83c5074109b622284371cc617f40bb8bb90136))))) (q (q (q (ReplayFast.packedGroup 6 0x34bc6988cad0b2a17bc5f18be70fd6026c0bb80550a82082c6ee822b04c208147fe8ce10e3e16d43158b0f105e20943af81971cea0da41008df10b9a34b2023c37d084a00d46988be317ce1fac04d8177087610cc21e820b1a52033c02382fd04e201646ee8ffd040a1c7c4fe4047995a00cc1c8822b1a5e16542f7816d17c62f9c5f08be50fd6026c0238ce11ffa16d438f862b105e1d7c3e6881d00a6065c1d0886f05960b3416784e70d460f52067c03501361a0c2fd80cf04e10df601a83039ca61faa087c02f00021fac0878ac50d0e0c0c0b8846f07be2f24665837d1dfa418462843df88de00043f5802f021e1a1c1818171158a089c5ff8d9102320df601a817700aa15046ee8ffd0e3e0dd41028b83161e0da651e9093175908166e98b8c82df3a54042410f88de0004181802f0fd6026c83c82051792333c60e820b045605bc1b485fb0d0633347fe810f0b621c7c65e86e51dbd0da6628822b0bde327c2da8369208505be3f5809b20f22f24105822b199e10ec6648593072200d42f78bcb178e10f421980471ffa033c64f871f06ea0df40b785b50c5633344178edf0ebe207437186d90dba2b5402982cb059a0f56385868e840b41e421e84330fd6026c0bb822717fe310401a820b040a0bf413885fb00b21a0c6ee8ffd1d561c7c1ba90590e062e0c58783a383d20e1a102c7eb013641e41138bff041600d421d8d87087a10cc212817700aa011c7fe82630e3e0dd4067837d1b2e0f1c1e78f4f21860e8c10243c78b3200cc1d08de317090e8e0928319122a3dca1bec055006a05dc2018ce31e9e08047cb838f091a24545c18ddd1ec22e32067c05508ee12040678edb1e9d0d9e11c903e860700bc0d0c7eb1ca600d40b8cc1d044e31020b5c5b10b6a33d2087c1e912fd00be000802f021e1a1c0b58cad1a622f8c5f387eb013605c40d0820b8a8204d20d0cd2f0bde1fac130848719c105c669881191a5505ae237810f02e2333c2f78bc900021fac0178687041641e404d897f0a8204d40b58487193d05ae343816a82e3043c000802f0d0e089c6c88bff0fd641e404d8541026a08ac08c819b19ee3ff454f83751b7104661818efd20c1043e01784250876043c6568d2f1a6234a42ca81191a5a0f841f34119821e00040178433087a34c42128cad1a5e17bc08c8c59087634a41c88595005605b40b88ce10b6a410c3c587cb10020e9434686a3093a2abc6994171800200bc219843d021e34c408c82fd0b7e34bc6988be317ce1fac04d80ab1ffa1c7c0b881a085fb0e6436b41718b3a05c20d0c13502ee0f443248527130606846ee41199a5e17bc5f18be70fd6026c023811919c1043e0178001087a10cc21d842505fa043c2378367199a332416a8c5086cf089c1818d9705aa361a17ec001005e10f4219843b084a11bc08782fd06cd0da63c98e2710121e6c315873b04f90d9e628823f087a00046678bc920f21fac04d8177026a3ff438f837504fa1e6c402856508921c340808cd30b3a19241c589c885fb0c0c21d82271b0e10940008599047e0124113802b0fd605dc7fe871f06ea09f43ce879b0f9a1da440283a500da15940728449191a040404982b18716055c4ae410f88de41e423287eb0136043c5e48ccf008e17bc64f8119890e04d2087c46f20f21fac04d802b044e2ffc6008bfd1b0e16640238cf7153e04643c587cb07420f541ef8135153e1e3c3df8239015e026c2438ffd0bda105c3118375043a113c19387e706d20d9c07e82cf0985011e715902b008e051c711402f800200bc087420b958a01a423782b1199e333466585ef0b1616c41f190451042208c71388050f962a7c48e8263199201041058c51047e112c316420b82ee22f4715902b1036017c105814b0c0a0b6419b42b180d200ac1138d911b2e0f8c2c89045145a209c131876d19b20c0c45e902b1036082c16c8d4d14c20ac46d0410f8fd6043c6568d311a5e16540158d2d1ca600f40208c7b1a520f8482288230f960aec1d1910d1a65043e341846f021e333c1bf838b16e5043e3f58227021e365a16ac3e1078d043e2c882271ca600f40208c8d1b0e0f848228823104e0bf444c404784c20b52017c0010fd6026c0178687008e41e40878d2b1a5e2f8c69885ef090e04d429d8555172d043e0178047009a11bc54f87910eda159c11385ef021e332c860844906fa31422b3cd91199e00ac03883cf07ba13de7898d8686fb00042f784871409011e01787eb008e34ac6978d3119c2066c62c84230fda34a2023c001005e1fac131819b0d0e1fac211804703d625fa04fc74513f500be000802f013e34bc69885ef17c62f9c3f5809b090e41d409a8dd30a7606361c58b54813f0df40178001013e0632237cd9f044e334204fc97f0fd6394c01e8009213a05dc08c8449140a027c0c88f2b0bb624a45aa437d805e00041be8d2f1a6217bc2da846f18b2410c1288793101218ac38f8d2688df0df46978d310bde2f8c83c87eb013611bc2439075026a0e2c6e9853b0e81121e2da822b209a1e347fe446f9ca600f40048d310bbe027c22483ff049e349a1ffc5b5194241321e8c1771bbe41621bec37d031b06341ff8c6709ee367c1e8904287ff089c6688a9f04720f46713879b06fe09f21bec7eb1ca6002401e81190892027c2ef83ff0fc2122a08cc10f1b3e) (q (ReplayFast.packedGroup 6 0xfe46688ca70bde18ac417882d0ebe20743ca819d0d1a084414b82a719711b8e6438bc10359186612d8e1f0a1b127c30c850d0bc7178c67b46d7999a089468946c59b2e333c1fc8cf68d773a7c717469d8c3214360dc81c518390f7e0e98001005e0ac414280cd0d022f3c84d909d0d3a1a3c1c38c87034e181428683df006a0ed435080848d47054478b8f948d43308c2438fd087bf2f3c64381a71ba625bc1ef86a102ae29da350c72f07be144c29286ff02ae054480b8a7b0c1e4382347c68f18cd1a761428bcf1c763b1c58c877b04920bf2347cc51044a315a345cc291886092c60a4619999a30fc0db8cf4849318641248cf90482345a30ccd0d1afa0914677446f88de153c6438731099638ca243c6b30b5d0fd667a8c9f039e33a2124c24f0492337a1efcd7919de071461c41d3805e00040e9828320ea0f7c00041d38136074c5aa836d9f520a5682c872e83a703347298035007a2f3c7db828720ea15cc5aa88471fda06bc7bd831f0411033633e81d31b3e364466780cd1a2a17cc14a828505062f3c8298cf706da319c0be90c086db2f3c1418d911b3e186471d8ec702761dec19c8d7b0aaa1c7c46a42959a2a17cc33e8d9118062ffc14a822b05022f3c3458cf7090e319c22590c1196206d46208d5d006a02241fa840506da37b427044878456387c6208d7b036e013438f84868d170a048338c5d16a90a5614381e719ee091458e40cd83a6333c33e8d911b3e026c7298bcf006a31040dd82850506202c7db907511ba33dc2f680cd036e430463341d38cfa074c14a81bb050a0a0c5e78623070e2d5c76890731c761814331c5551325195e2888150852b0a541418651a0ea0f7e6e98386819b2c8c066845b09ba371a14ac1d30e5e183c1ef41d38cfa0a542ef85db0bae426c0e946058ca233e466f824b18a5074e0e98ac51d762d541418bcf0c320bf40d586570bc5074e29285210a2e144c30281d2852b426c78985210cfa2b141c390e70e061c045ed81bb0506321c30c90730c4618dc22f85e308560a5457c846b13b119463288ec9048a31a232bc651048a089466846519a2e094462b46379992089468746239a2208946654619979e14842898a49012e033422d84dd2029178e64f822519bd17367db859585062d52017c37b005e00042ca8d2e8ab309ec3a286ec886716cc2e6437f836e30aa1bdc38b056306ec0004295970e1d0c5c5427984f206cc0df8ccc84f3327c0e58cf4813f0e2c0dd402f805e00041c5809e83ab192c568900683a7026c0bb821d213a36aa0b0c13b1629043e4ce8160805f0004087802e82333b4c7cc410f87161b1c0dd402f871600040178279052a0464320810f1f2e14ec5ca808b056200047c081d2821f043c58e41bb8466075208ccf8106fe18fc320843302320dec0dd81dd045a2c7429d8ecf1fb601fc4c7898d13162fa44cb437b86f63402219c63f0c8228121bfc663200e0dfc0ea429587160a5211bc387000108b611b8c57045a314a11bc231046d0dd660a82311851074e19281d3037604641bd86e515e10ac62dc8a06852b00041bf827b8ab2272213cc02f00020e2c13c8f9705620c9413c853b1d9e3f6c7cb82b10116188413d868b00a611f41f3869b06ea2b9c5758ae515e20a5457443e79f2e14ec08f82ad029a036c1f342b18fd6291413c853b1d9e3e5c3f5827b0d1611f41588f3f040d0f9e7ed8fd48563180c2e0865684f7198c80342798fd629145aa410f83aa09e413d402f8866043c000802f05620f9a2cac70d1a66164e3f084f50d650f9e697870d1c4a34ca158cd2f07ce28f4158804a87cf34bc16582b18e1a34cc2d582b122010dc61b887450e8e2e9a1efc3e707bd159e39d85598e6e271a24fc27b15da09ec3a18af0890f16d487d410f800200bc2198183021e28f4166446f89a21474395444f932e1d0c4c94433805e38d434144179e46021204fc09f13890fce6f4838e87cf1d1c5cd43df96ea1ce45b843d592f2252403589cc870f322c501437586ea422a1becf971e5a022a1bbc5ef21810dc64338b7a86d32c9c3a18b2c85fb2cbc82e8b2a859f00fc7ae42cba1262eea158cf890d9a1caa13dc7450e8e2c22131cc0717e6127c5df42338e8a1d1c4fb41d5938e1d0c4e141d383aa30fc0e98d5a83ab075c0ea8c30837735741118d0a83433fe4119823118d1046668982231b2d043e1bf89c4805f1fac01781b1021e32b40d081bb04c633848058d2d04f634ac3438d310362046401a809b0ede430a13dcbe317ce0b2a131c1a1037609ec01741bb86fa06860878c2b0002043c3f58cad005e06dc67081d11a5a073469181b121f22f9c2df8abd18b2057c693838b02ae0ddc4ae410f805e06c40009079021e06841588263201606cc0dd8ccd197a2f243f588fb05961a1c2ac82cd93ea1d0c4fd42cb8136082c671805504e10ac6017810f034209ee0d887eb00b200d404d8177010a02246d78101040b3a547b941a180d206820b8c2271b2d043e3f5802f008e014c0b881c903a632f47fe81b120f216fc55e88bd04f631440af82b0819f016401a83f280a7014c60e81d71999014e0e581c9187d011e60b81c903663092017c001005e043c6978d31185617bc1be80470d0e34ac0298c591dfa112c8608aff04c607a469183871ffa0dc45bb4053808e1a1c562837d006a) (ReplayFast.packedGroup 6 0x4c1b8828116aa1b8c7e88613179d0dc61b8826f808e044412e8a4302ea0a0c13f826f00b21b8c1654417862a0e22137c11104fe0a0c13780130c363f74221843f08162c1c36286f50cc50446137822b008e004c24b838b1fba127c02984170aaa016401a8f1d085213fc1b88b550bb61ec462e86890102033c67681110a4a1a8a2aacea117c5125e0dd804702ea0b341c386411f16290c3988fd10a263e9c1c6c4cb0719105e5fd8be703962f32202cfdd00a509be00984170cb219c4202859b008e0e1c31b826e882f10140098e6f008d05760ae89f4880b06ec02381e70ca10fce2b9861c878f3344628824b194d092621284430bae3624631824b1a1d08c60168b10845b31941188d1282332ee40d040478026011c12482cd0c8218fc11681190c26281208cc249008e0b3431f8641045a004c32e801d11a218e42fb8118845b092402382cd0c82004c32f8bb904590a666c78c3d07c2360a124c2cb00262d54023865f0715063648c87391221011e0098047031a374c731418d8596063402380130bfa1732023c01314b2027c023829904920da21bfc00f004203d2023c04704fe0dc414cc04704f30a140dd404787ea0a640238035078e06ec00983f304d609e4023905b0af239b476e84050b7a0dfc24b8bbd17c630142308a26880b39b42f484050b7500de01b841685330f1c00982991d6a15cc4984299853206a2102c0a904090f1e0dd83c7008e09ac01a83f3070e155475e870e8aab0f1c135822d845a113a1e3c013037619c433b8283035241ec124855511c60bf401a8ac512521cc430984cb09b62f3c638808886ff34ac6928cf284f309e4670900b1a59011e1bf804719c1048e02c8123062a04a40404211878e0842331cb930e862e42137c26f08dd06860d08eb88c4701643118f1c80a7014c6568c2b03a234b2328c1eb071d0dd61ba8c2a8c6f43e452181751251188e18a90548c1b319c1118c568c0b08e46dc8a9e8bb72d543208b1c8baf0f846428b788b87015c41c43fd91f637a42dd422d845a42e21fac97d0e8626021bfc04706fe32b21e3c5c31532085a1bdc85b190e4152158c17f04a50a566368ec70f8d099e34a8def02a1094e6e9829484872c647638c6c846f00d4214420d8efa35620c7c03d041905be6858d5d044a32f2009c013059a0002066c0cd21b233a2066c0cd036e1edc65e40cd983a06d4618401382de05d40668013090244641bd82b105060a1400082370d02170442d8bd308160ea40c74237819a004c240800102de05d488c837b05620a0c14285db0bae41cc0c7cfb5070d05be066837b05620a140558dff019a0dec1588283000202a40b78c330ca105be0668013090244641bd82b105060a1400080a90c32063c36b823702de094c12185e284a7004c066837b00020ac414184810cc618620b7c715146605bc1e0855507be2382121c62303721bba11bc0cd0bc6063c36b85b30dda004c24086810c3244641e7837b05620a0c054840b0ed606a421a83a90b9e2084713880d048608dc40f863901a6007475d8ed0846f00041bd82b1050a128a0c7c0cd00260dec3328daf0bb61204000911905620a0c0c78929070d063e00e860510f1004e1bd82b1050a03340558dff019a0dec1588285031e0a0c11b825320ea004c65d82d90711094e054800101560a1421482830ed61b5c129866b0b822f4c133861903563b1c34783e3078e262c4e680b512bd0f1e20d902884a71b5c1418285084a1a0423b843b0e1618dc5bc83e10f9220144ba81d1199e33441298cc70c1a20a211bc00106f60ac4142818f050619948398c87070d063e1bd82b1050a03340558dff06f60ac4141828500020334054818f0cca19ac0bf86d70c32178c11b90c30aaa1bbc0dc8623132508de0d4876b07c625d20c7c23706f60ac414182850002033405480ab1ba6321c83a818f08ee19f421d8101078e022404580170d41063e30c85e30aaa25f44c9818f13450f1e212876b07ea0ff41058bd7179a2fd41e38bfa87fb2f545e48bf317f20f1e1f083c687eb10940d4876b0dae178c31b86ed0b660f841fe43df87ea0f7c6ad81b519991dbe1ec8b148ed72edc5da820b0d391d0666882251a2d1c2e02f8a488c6f18dc6c340cd805e033415886fb850a060a37ac6f51b0a0f8c61d46f587b60f7461f40cd800200bc06682b105060a145e790490cd605fc30c8283050a1994377817f0bc61b5c0dc8ca7198e090433146ef8aaa25f2376c58b0b22333a36bc6d71b2d090e2f1868f16da188c121859118520f8c80846c59b1e332c0e88c3c8d3b3074620822518510aae34e8cb9055631d234ec2a9056a31fa311cca7193e090c62843df87be0fd230cc6231b21076630c8ccd183a076465e46198c3207340e78c3e8c33356c0e88c308b2b3664689824b18c914366868cc7044a35ea1efc1c3037232f2066c0cd005e00fc1ef82851bfd0f7e066803f015a025c729802f00020f7c14381db0c0a2c721efc02f052f00fc1408dfe84a733446288253198d05be02a803702dd06a634e89ae834f283435b4013834e06a4009907c84231cac7f68ff483a7374c7fa872e819b000401780cd0d02074c1ef822b05020a0c84e909b179e165438d8c871f52186434786e307f6178c2868051006a0ed405680890036023c1e786c50c6e1b5c2c583910b66))) (q (q (ReplayFast.packedGroup 6 0xca45338cc707060abc00f8acf191104060bb81730042003c0bc8d09194e0aa41578d0b18ee0e0c6a08acf0b8903062b48fcc8047144c4db401f8b8a360200cc6fd026e3cc2008c0190022420c4504019803200441cb8c230aa60e6200cc01120fe133429f857d0b02192475e87091ea9004684e80110afa15bc4648617059a1b1a008c1010736055448988a108ee004448b890f121a1a94296890b0032041c40f903710fa1d5c31081928033055448a8011802221f400c801110fa11dc450852f02aa244c2c0856f0d5e04041cb857d0c2a1d6c49a89250c9a247c27790dd1b6236d4215855711ae204c2ca80c10fb624dc38c88be803322842fb911c802311dc44988a9114222bc277852f02aa244c080839b045e2b1481b84650aae203c751847b00221a9c0aa8913114214bc2778ac508ca155c40987db10223a445118b03003214b4481829f11dd0066480829f11d50046450815512260044011801f0032249c32a852d123511ee1a78c80845f22a4457815502021884390863f0d4e064e23b88a102aa244c2c0856f0d5e04041cb8db1032636cc479847b17bd064e1cb8155122616042b786af1b6208ac450852f085636d45dc87871a3e08bc0c988b488ef22a42c2887d02aa11dc13b888e88ef04044548477223242243c3c155122616042b786af0f2e1e1c69f47978eae19cc468415582aa22a2326c64d12690556008801f015a040423b8541158a44640aa865b07151e3669783791ab91e1e33b865f15890e66616887482ab04041cb83991b9e197c0aa4585820211dc3218ac481830044011858501823dba3becfd90ef9104e01f8e1908262e823c2c13b07a6040476144e589ca14ac14c478385d63a6a3c0c4e905311df605582048ef72a2c3a9415382a61d4a3b5c1b519e91c8678f87568e2b187c21d87108867070c2194713a0ea1faa385c0a111ba378429346458fd6026c83a821d20b219147a840458c02011229ec53d1c6117962f289f48ddf14ac19f429b89e60a6a376c14106710a6e184829a87d30fa44d943ad875a3a7a372cdaf1e9d1b8e1568e59023d1b1603e87bc8d8301e465f435586aa2a741aa8b1706be2cd20e6ccdd1ada073462646a98f0627ea003c00715691a8e4ee8966875b03bc1d68fd91bb90b4672c82d08d431d4c000468b9fa640e2344c1651471198e2e28d9c86ab0d54547835916250d561aa8f2e8cbb13a4390465980ee285a20bc41714c5194635f86f30e6e1a948748ee48c9710ec2d746498a7e371c40b8ed68c730a8c15644e79772111a1dac84115950dee36f8d6284cb135c1328a3485970dec16541238632048a067c1e9019d00ee01d83b4811b0a0c04642d588ce139a032c73700c909e639b827883af075c16a46378b164112311cf7f0d8108de0f282368bff096c385450b8886142a2fbc5851ef9176e0e28a2c8baf2ab464f4029838a00a2060c0cb020203022e6c7071f39004e0098d348b8b1cd4009446d88da26ea2e0caa70a4d10662a084188b77059c4b445798c9215e4080438d8a8239e42ff408d8c823b143a686411f16023432485130719142628486411d890ac604d82b08b2b192c06589a68af3192c643415986be0562273c39f0a62139a217c415077e119c3ff87dd085d128629a84a089cf0efc41a44a1873e139c3568f5b0941155623e9006894b13c414c44a38e8a084224fc73b0e8a298a15ccaa10571125e39b90d0886310c4043446f8c1e2ad21b4c3691499113e275807e8863015c02d8de4880b10144a144298aa6141220bca1100ee293a202c309138d0fd6299833e87e726746df43c784c23fda15cc2b915522cf21d1c9c905970b2c4ae42b988620ae2132c2651e410e3e5b18fa485730ae4542437b86a234721bac16312d90b063d182c086e324fc0b1895886d3058c55b42fd82c625a2173c36305ee0a6a166c4831192196c56242cb86ba26aa14cc6f30d7e0b9c45c4295845a01fa13cc4e90d4a14cc252426f9d0e08b2124c53b1b7e13342ad422d8a661c4a108c95103cf058c4b541af88c2117c26485110ab506864ea806b12a1027e5a1893880cb14cc35284e910a1011e30f807e80030004009c013013e068432f81e700ca011c12d805f16aa321c0d785690b8a19dc32f825b0e16055431a861c83cf0194009809f008e096c02f81a10cbe19dc1429115163215a42b985c50c3a1ae406980d1021a39ea0d0c04700ca027c12d805f00260b2c40181af190e025c14a4119801a00f482341118dea0a62032c0470222019408c81e510b606842378b548343019402381110232079482a80130ec201641bd82fd0946068440584170109068602c81e520a6216c1e385950c46073c8524119808e019408881a120ae170482a8013190e04620d0c1bb00ca0e8c02340658222019402381a108de0e1a08cc11905f906ae2b483f283430194088804702ea004c2e08bd3035600640d0865f05110686801838703420fd40dd80530b4e2fb20d0c405160d019603282790342011c03281e303ce06c4088801306d20b2c6438dd30c3608443458595214a1b9412441a180ca004c32f82cc80cb04440098bb900ca068422740658222004c5dc80470b820b3432c865d0376113c1ba822d071e0c4c0d780650d52102c7af83e113a21d0c4ea422d845a34b2088c26f008e044412e8a4302ea) (ReplayFast.packedGroup 6 0x13454f802b0f221db43f7807108e20f3c1ee842509ed07060ce839d08fa142c32182570dca11246988c2b036e08ac1ff85ef1a5d067632182570f361b941ce847d221208ac224871f183632d402685b50aaa1d443368cb30bde18b41ff882f036207043af8cab1d4a067238fc6430f361b941ce822b089230746638cd1037a2a7c1ff87930bde202466785650cda1c7c66a46e588fa442401a86e507d51ede23e850a873b1e6c12b8261073a33d464f8ce108fa089c67b850b8cda401a1cec53b08fa190c12b879b0196098406480a10aa605dc2e486851f72214c39a81410f62081c40c8e93073a142c1ed8af714d51ec62fe847d22121ec47a985a51b5e18723d8c1410a7605dc2bf83ea873b172410388191d26142c1ce83db0afe2bd2285c50b19e11e8e1e490b08f3b14447e1479b8c862d2c7c044978b4e125a373c5f301221b9a02fc09700be00923cbc405060a25423c3c59d1c9d1e0e25486b28efb32a463c82bb1a3d1dae2a88ce48ecb308c35947158da60bb234dccdb1b660aec64a446d88da270a301c3971d6d168612b8ff68b1f03bc76c42d58a6639fa063c0c705aa1f943868a9686df14bc35f8e8106de3c6a2bbc69b21e627022b7c6030439151e6bd8d0d0446349a261c6030435125e2d0868486cb171c1a2435d8b8a3032171c58f05c50c262c783e10bb50b5e2b78682816310fc803404b80ca012c03289f50eaa27144fe89fb17d61afc4a7830d13f627947ed87df05ae01fa032c9f5114a27f435489fb0162253c38a806500fd02c64fa89fb0162187c03f86bf07e902c64fa849708fe274c4fd86bf114a14ec232847513d204744b4835d136a1e840708309087602c2184c07f06123f82058c47f13a60efc37988a5023a25a41b2899513f613cc82790850d36372417380b1134a15dc4bf435d89e60d745f784c2892f27d44fd88a513be01dc08e896880cb01942998f3501c2125a261c6bf0a8e27d403b80f9125a277c430847521c6130a135c5c51ac5045601a803d188204546464219843209aa25dc5330d5a0d4437984ba8e8f053c6de47219db625a2032c06513490816055820480cb0bdc0324715a1e6308c07783ad0e2a325a110cbdd17c608845e44171887e05c2344c40b09021d6a149c1ef03ee07d40ee82ef02e60c6415e83130c0237d424e87210e8e185420990191d821dac29f804509c6104c6dd8ec12032038439a90b502f61d9414986a70d111dae6cd8c451a6633ec6bf8d8b1b4208d4702468994522972149c29305821a2452e42c1933e1a9c160883e8ecb31f43538bdb1e911d1e6908d451a8e30bc6738d4b046208d469e87c88e4342d40004719807a05347248f46834306844c047098136082c5e746fd83824132363c5c51b451a2e0a78a148cab364466582271a5519366e98a830c66086a008c0110ef9192600887828c2b00445ce43ad80220eb2062c01101890e3e008838e811b00440464205802208121e8c01107a1043e008810e8bef004442245958022327208ec0110239161e008899c8b0b00446a1458380223b5a0a1c0110285160600890ae8aff004473443b180220ec22bec0111981024e00880928af300447b5456f8022439a23dc01121d50426008810888ef00445994411802210421f9c0111ee50e6e0088e948733004474d439780223b4a1bfc0111d750d5e0088ddc869b00446ef43458022161a012c01100490d0e2b887c0867b0cf40e7902c867b327c0e18cbc8677356c3b58ccc839b073419d81cf03a230da19dcf0719890cae8058c9e82e333340b88d2c82970bcc1838b3a8147004426c84d300ba052c0518024865302a405582cd80220fca06ec76501b90aa61a6889a845f15e442341a78c1e2d720c9c56b0af6069a003c007158d003e080800f1115055629784ef0531003e1178885001e0554345819301de038437c8f9100fd08be080800f02aa04dc0a085530b0605cc2b8817903263a7c35b87572019064e007816910d505563a3800f82ee05e4007802102aa08bc469833d03262414478832b125d08be86e892e83271b4c0ba8179021a0bb20aac00f07560084080817302f23f4c156831f075605540b1822e82ab3c6443841378e060cea007c101001e222a010c1011115003e09b889d02aa22c4007810100420aa445b910903263e5a154c29b11b1008644e81370042058c1548f9710d50aa633f82a88043058c01042a9a21208be86e88c2804322740808beb10d5003e010800f0fbe2b3c117861f0cfe04043aa422f8042003c3ef8acf027614ec0808fd52212064e33f875482ab04040bb81790666055448c89091d5e0d0c47c8ec711b505560bb8179066604040aa88fd06ae0d744748ec7119905560bb817906660d441a5834511963b1c4724137913a05dc0b987eb0a76160c2b8813709fa13d435b837f207104de2bf85710ab63c2421f8d3a8203160c0b98021001e15c40bc8101026e3f6c56786b7056504de08081930b0605cc2b8817907061ac4156410182ee05e42bf81730ae217141178155020204dc6a08cb9044a3874870422f82ee17140b98b5f02ee05cc3f585710afe187421b861717b205e419985830cda1d34723870920723bfc0a68fc7141a049415e8036832715fc0bb81730ae21fac80e861682ab05dc0bc8333110904de080817702f20ccc0b98021001e)) (q (ReplayFast.packedGroup 6 0xa0c1c1810b046e076403184832061018e21f8237070609fc7ee844504aa05d4031812b1be6131c38c814d040a03a447a81a315961b8a11bcfb3094a08da27ecfb300b2081226cc5a71de512961c181750506186c099d1070409018e6f981330fae3e0c26c806282173ca40af810b0359128613f81828907154c24143d585a60f5427e84a50706186c0b78e530a76010401e87110f421282252c3891fb613f416982bd094a14240eac1d50511142639887af0e5d13f6169861b0fd6394c04d853b008200f41cc87110f4208742bd86b5098737bc15944a189422f6a252c2d30aa60192250c57b0d6a3bfa1eac2d30aa60f54241c74f00c90f9608d8c4087ab0bbc1c442d38ea20e240cec047221617c415e84831fce44443a8837d200e119416988c500fe1284252860b0cee19bc0ce82ef071a38244eb419d80fe23142e5819d0d4a312a0cec07f00d60f544a3819d082a0efc29883e4894b011c3a885f109060b4c7f3911122160af41be88c5200e119403f84a1094a1a946d044a5894a12ee30789ca894b183c4a3806b1de912862488553127625d44bc897712aa0e7c29880f900ee183c1df8415093f0f9436c82be8907442c359437b86f61b7c6ad86dd1ac110be46e8ff51cc2085a216d1211a4d10260208c2287fb00d401e812a87eb1dfc2b68db6876b228c38943b394623b1c09d85831daa002c1da43398e9a05043818fa114760ce4853801b0c990e7602a87f28733054401e8e5286132f3c78e405f82ea017a08cc03f0231084e01683088387070c109422f82ee08ba1c6c5330ca10db61418508869f1a6426142dd85ba1a5a19ac7d907310b7e0bc869506890afe2a2842e85330cd41c6429184020ff213cc64106d9090e12d8242833b01fc4a3839f1289027e0ce908f033a027c0b1819d008e027c467896112d61afc5a9409f919e3e5c0238553013d06fe0ce88cf1f2e084439d819d0a763b3c4678f97008e154c35f809f061a058c4b0895f2156423a0cec291033a06fc19681410a7609e439a80470aa60a641a8807702a200f485680d3016a318214ccf2b04f20a440ce8047014e06fc19681410a76152c14c84f5141a1c1454980f31ca50a6629a80a7028214ec38d854b13821acc60385271afe1c14261834f1f023ddc66982b31b16353c01e8a9b15be42b453e4291837e0cb40a082790e6a011c2a982df00ee1afc1488f2b1d0a431407083051fe22aac29a84a485230b7c13c82910a621e02148c2df0aa61cd413c8077037e0cb418286f30a6a1a9c44a829910aa138c27986ed06661e94505870505222d1415f42df865a084416f8351037e050413c8735008e3cac74290c501c201fc29a83b285bf09e419683f5079e1cd402384a1157e431410840b593d625ac05a8996837f0cb40df836b059609e48598210837f09e438d836b008e4424795867908fa19cc33f90c5065a06fc16f82b90d660da64a58d7e85bf0c5c86441bfa19643147bb836b037e0c7486441bf89fa252c3598d610d66152c6cd8da11a66362c603842d06e60b7c67d81bf1dc6260213cc047073a1cd41b491091e5619fc19686b31eee01fc13c80e1219909e613c84bb156d0da61968047073a01fc39a836914121bcc3d54369808e0e7403f835114a20da21cecf93008e1cd419690c5073a14dc30f8483093e199c33f834b20de43245448141081243fa1cec71b073a0d3c24fc36909060a6c504448386d20c142a9835102c62ca437b439d8aa60e740b18a7a87eb3cac4ea43b38de61fda196c1e70fbd0b4e29d80470ea2320c80a41e7801e024a06ac7df1116024a023c483008e0b4c0f383b31392271c35f855907ea03520f3c3b306d61564241849f0de6079c3ef861f065a038403f84e30fa5079e2bf81e701a915fe24f80d509063c44023449f87660dac2ac80d5090627fc186857f0fbe187c070807f0d4a02cc7f08e8b1ff62154744849e8aff0ecc1ba80d585a60ecc06a83b305a615fc241895312a231cc3ef861f01c209e403f457f876603544a1407b80f600d401245559272034c53f874518d514a603380248a1719d4803405fa132017a27bd11f1285130e1988aa6893f01fc16a85e1137111e6359811e88e32f245ff822717c50ffe5ee8bff044a2f22192c11f05ba0aca124c8dd098640020cec54b08fa067412480a10a76237409a84cf1f9d092612484c908fa399a124c47d08ba14442ad847d08c20ffc39a84fd09ea18846ea8249051a0c9222bcb4d13fd0c962a98211013e058c186832487ff11f43ce845c873b280450d849f0cb10c9603f865d12d9092623e8248835f271c32889c8833b11f4321819d035d080e19e8c1e838f310461582271839067623e826104ae1e6c884819d1fce080c0d88325038d080e32182570f3614ec1ce86e507fe11f488480cb04c202840bb84710bb2177410183d108f2115c22d8dfb07320c7a23cc53b0a463d02238c53b08fa05dc86a821d028211c435c87a30afd11c6146855312ee25cc4aa89810e7e260a1ffc54b206e11e428d85210a46390a1cec19d08fa442432182570f36032c13080c901421a147dc852910a61d443d882070381067623e91090c86095c3cd80cb04c20324050819d0d0a3ee442987510f62081c40c81c192e624ec0b18954833b0e7432184490aa61b940ce81c1044e06cc3db8c411b3e) (ReplayFast.packedGroup 6 0x65a003c1530cfe1d4c0ca80630cfe045c065815300360e0c39a836b038607640c7864703ce02a430d850d0d1e055c00341e783860a240f3843f07fe0a640a6813d001e165487741e7815a0ff4877418f8e66136c6ec8f7108c6063c05641d98e1e115439987d721dd070e7fb8dbf08aa137c39941958a2614940a881e70a4219fc09981170196054c00d8383032a1c9c0e18097015243f20e1c6ff0a4a144c0a8803d015a10fc732816f212243bc0aec5251d3e1aca099c1170196054c03187d91daa1bb454587a10a421c1c049813302ba065633f875282bb117422f83c90cd2193a099c0970ea619a433f9000822f018c83a83b30136018c6f080cb0a9a237483a8141141a05fc0a98383049219fc08b8b1b1c761c3c8768bcf0e1215046f987f8822f2cfc87e40cb80c604cc3a6828902a6045c0bf907501962c1426584df029e1ee40ca411780c6045c099874d02a6006c1c1815d0a1a1a3c0ab87210329069e245853682bb2bbc5458e471dfd04ce0a9801b00c60e0c0ae81970cfe0a1408b8ff7034e05dc46e90751f6e15ac0e183fd03b2039c2a081330772139a0e1cfb720623fbc5308b64834f05bc0d380c8822f045c50240c98a1a3fdc34780c92061069e2868edb01a61a3c05a8157060e25520cbc1530ea506560ca8a050949065608b84a482bb054c33a875282a71d44241411781a60074194410182020812065c7331d6e3fd200dc6fb0035023e7fb83291eb9006e1c1818303e2045c61880cb030607c41c1801b14b2045c6148425011e07c40ed8c250b6606c46208c390b160b1c12081970f26201c70c8e411889045e0a983830196060c00d842514b2023c0ed81171aba355467482411c0a20346ab87930876201c7dd8d58822f032c1c181830036109404781db0362046c08b8601142633c208bc11b084a013408b860106d635d416381c30f1e38643d98d8b0dc20c420a9c3830196060c00d8425011e076c6858cdf1a1a01340e1878b0c021f2c5bc8d0e822f0f845bc802d1ad5023e0ed81f103e606c46bc8c3f1a260dac6ad8cf502360b1c0268241032a00fc3c5878f0f961ecc3008e171c320c446c285891b3600b435583a4803729640c181db03e207cc0d880cb0706006c08b808f02a6355408d8c3882a740640a98ce91ab630c468582411c0a18046ab4153823630fc6228c251852163437082c70b6609040cb8793100e10ca047c3e51ab9006e0c181f1019605cc1c1801b0256023c6618df5007e2f3c7ae83570822054429d815c811f3ebc0c181db07060b9400d80cb19860a942b68e148037060c0ed81f107064064021801b05ca296c06d8f830c023f1407a401b8196006c1fa8332803740640a9818303b6032c0318e5900361d3c5cb90e110c61a9c5b3401b808605cc00d8f5d0821006e031818302a607c41c18735003629d41aa8a810086053c0a684171c2a44246f98e711d55006e0c1804303e20e0c7ae80ad00360274047854b1c2a42d473880f51be61d1a047c063011e315470a408f811e2dac6bb4153807e054c7ae8ff682a7154c065877b007e060c056801b0aa6076c0f881f30196018c1c18e191c2a18042b682a502ba384c095855302ba03a40a9415d949628620a9c2e50aa603d444b8fab10c6179463789a51a92069a085c4b5096d032e03180ca8017371c005858681973edc2b58e14811f11940ae8c9b0bc9018e047846500c6032c141810b02ba229419440cb81960f4c0af85231d95018e085827f050625fc250806281933fbc0ab830f1271018e14190ef00c60a0c0a98383134a05f41798cbc817f0f2c064845c811f023c05f857104fe3f741ec833b00c60a0c1c1861b0652042c1ef9030817f11bc04782830c2e17e437680631c6e09cc30d8aef04fe3f7419d8383087e387c05f861f12ca3bfa237c08f050617f430b40bf8686186c19480be87b3023c13f828310062f1219dc28304fe023c1c181010c36018c21f910902a6110c6118205002a2bbc19d8abb0c710cf64018e6c86771d8426c812a811f128413f8283011e25fa11bd0590a4d089626984cf093614a2106c4c9099a019a062c141212e149a047c0c50216023c12b806304fe0a0c1c18225067a0cec76e820c844b05dc10185e902661292062c08f00c60e0c06283eb019907661fe8e52818b042c047838304ae09fc72983fd03b1023e14184830c32018c13f8383011e031411281d9019a022c201833d0dad08961c180630c32023c062868f0a1a055c1418f6f12d1031613f8283012e387c066822507fa04ac07481010af203146ed848c844b40c443b8328811f0e0c031827f0506122c224808f1eba387c06583fd017f0334818408f979e0e0c031827f1fee023c8188f1d0199023e1c1816f00c60a0c11583fd015a023c05f82371a1a089466342379fee08dc628815708dd08de1128c57036b055c4b440bf9af6319c6678cf702ae06d41638051017e0652031c2830706095412e825b00c6042c11b84fd07b20ff4056809d21fa2dac29bc15d0c3113f6085825b0506129211bc10b04b60a0c11b84a59fee43ba11bc3d904ba08dc1c184a50fae3adc0ba82051ade068c35986e287b308dc085827f05060e0c894817521de00fc1ec44a582ea13f211bc10b05061d4a0eccff72061042e141848280c70a0c30d82831006397412d827f1fba)))) (q (q (q (ReplayFast.packedGroup 6 0xbc456c414b82962bc417b8ad283ab1afc295873d0dd1071666e8ca5038a30820e3cd97143a361a0e1c09b04a503066b281c3018202c46b283d503aa076401a8041007a071c38882bd03cf3e5c79681a083ab35947ed82bd0a1203040ea866b200d076606080b1060503060ec8d65018238546e88539008e02c446082b10a123f6c784855f0a1a3ba415e90b70d1e29bc36b41d98182385405887eb045e27b2060cf6508ea15c46e88539008e38b40588d651182153c1c582b10a123f6c7848ee901820af426284cb099a09741f8808b041a076436b850d14de1a3a0eccfdb057a00fc59883f2838742d401f81b5857a37fa0d5c1a11de902c605880c481ff0aac07f419d86e634ca0cbc45713c504ce0b1808d811a250c4a887450356254c099886b18e63c6449f87851b7e0bec361807f09be14cc3528a5509f603844a087df217d02360d589530266023449c8923129d02360d58953011a25346b28951033a253a046c1ab12a604cc0468a83129d02360d58953026625040cb807f011a253a0cbc951032e13bc37c852f0356254c0998491045a1a944278857151a20543fd85571dd61194213894706da253a0d5c1c3128606ac4a689510d4e3c6c177809c8357070c4a181b5129d04ce09989530356250c0e1c0fd129a06fc4a741ab835625344a882d3129d06d604a80470ea2251c062860f1b4506ae4a8813312a6025449e81ab109e3a8c8928f6d127e3b1c49c41ab8d4e2242099c13312a206ac4a188c1129a3b1c49f85d5076625020d5c133127a0dac3cb8f19127e0c7c1a38d54826724f4099827504ee250c704894e826724e40d581b51286001c09981c31e9a132c3f041c3800e24f44a0835912a2065c6c04133836a04cc4a141b586d62c541b5828b0e960a342aa8950835724e449e81ab12820d6469341ab927224f43818c73128606ac1af893f1ea2407c54541ab92a2065c69c874d129d065e3a1894f05a625320aacf19162903f607e815512a10656272807e81fb3b6c07e418f80aa009207ec16702aa25aa063c9bf09da26ea04ac5670037006c39a871b070e1aa479687e1008e14ec1968fc305a6138c27a89e112d627ac4a889d500fe14d4307839f01f2031c248871d057d006e39a871b1f2e0e1a00cc8ad032e223400d8019062a027200cc18f035601fc0ca88b30e7a13bc00c8393110203f41b18507107a02520d5c19511661afc0c7873d09de065c446801b0032150c24983932036220407e877110ca039c7858886832f00640b3818e832b00640c7819502ce22320cac195110e063c456801b0032124c1ca852f0e862a3442788971d61065619c88a6803700640c7816510d9006643988ad031e154c27781950036221c13288b3191600620cac18f1d8e220409d854310d2124c1c9887b1e621e14436807f106e20f4425401b831e13bc00d88b30e7a006200dc20f1d8e22041a9822b0036343200cc18f09260e4c76388810032065443640199d8e22047818019110d065607d85430d920d8439c8f8d1e19063e456889f10d2063c0ca90dd1119065644f88ad05a6229a0c7c11d10e503d62ad8b1481071804287803f092a126c26784d3098a03d40c1808313e207dc2064145823e036c1564133800e0002062c09d018a0e0c30d8677200e0002091c2a50565032e01e8faf159d031600780c5007a2964729838b012600c2062c0c50bfa2964725861d0b460324065809d018a398c2fe861d0b4638fc15e859b0c36392c0d58bb914b23bbc1c5865b179e048c13882d90359048e15e8eef0a76098440c8fb11d8e2b8481840cb87d60312064c4c302a1031652c8faf1c96326415982a31d8e00c41c5409d8712018e003838480bb1b547c385c68063031402e863d0061017635980c48063001c02e80c504422f6401885a31c8e3e247248e4a8063001c02e80630ce63f9433680c50b463a641108bd90a2a149438c8c99084a110c30884b105be294c810809d19a2332401882e280c7001c02e80c50c36110c79c85f900c608845ec87190192259438890ee8193186c221806309622592062c007070a0324241805d0192186c062831921dd0316003805d087e3f9405580a9086e110c064833d001e018c1108bd9018a43bc18a90f3040a0b4400a858105662dfc06581178dea25d2064c007070a001c02e866d01920274065d02104422f64029900b0246175a04ec1b12042014c805809d1e3903263a8800701923b5419986ed0f421a646db8ae1062640c2064c2ef00ba1d343a880c906320c4c7f78ff31ff61a9c3ea83f71afd0326305903121e6030e17782bd00fe26041c68982813b01642eb4063888a186a02ec0070fd5006e1328144800f006c031838302a6032c08b8007013a1d3402e8ff71b7e133426e80c30c3203247ae85e5006a335a064cdbf09ba04ec2a0841b0d721c9c0ad40c38c360d0c194405d8a9a0174061861b0686150420d80ab1dfa117439384cf07961c641f940c38a1a06d4347405d8512153404b8e3b0e1e31b402e8bcf079608242a0841b0d7216e447f872907fe0fb4223409d831e030c0038133022e032c0a9801b00c60e0c14486750cd205bc2868a65032a117c74780c9013a0ff40564195812e1c3c63680cc818704cc08b80cb0036018c1c18ff71db63b1c061818f051228dc12186750a1a0334564418f850a) (ReplayFast.packedGroup 6 0xa0c092802318ba019c5aa90a081130174159806785b209ca011c07b0cbe01bc011856d0c26168c6e9806680f7065c02e80cc80cf3ebc0e0405d802e044c0cb8283050205dc12c825704aa026c02e807b011219ec33e81c3004604145aa835d003e09fc2cf804110be019c1ab839b004a052408780df053a0902087ca9515b9019e86380670b7a42c2044c07b00ba026c12a8259032e0a0c1158089021e04a4340822116aa0832094c09b032e05840444117820a3dec0a88def05d9043e12c8161190d022602e809b04aa095c12c8177002e01bc011856b17b63adc26d90cf011101ee00b82590cea070c01181050ce2017412a825700f6394c20481770136005c12c825704aa017433886750386008c082807b179e0e6c33b819705060a041dd840b1bf2168c5aa869b022e05f40e2407b9cc6050404d81770c2602ac19a82250daa22242e3833109aa392202ec25504b2005c140807b021e19c47318613088605040ec8335184604a402e410f84d6005c140825504b201ec0d68c230252043c76d819705060f7c1368af114e2059c5844129820a15040bb8125025208140a8805b0a3e14640a084e117b61ad4192426d84d6005c08290d70da606b4611810f032e0a0c3ab86b306f509ae00b81ad1846043c243806e835b0a0412a825900f615040d6806f004615ac2a78bdb0e063adc0a084d11c8506b612c810f04421a0404d819702c30a0c3ab84c120a24162087c25504b2095c0cb82830cf619f40e18b5519aa369c6ca8c6b1b4633f40be8376802f065c1418b15002e3b1c7ac8022802f005c1418197162a3b1c0d64017802e0104141819702c205dc12b809b021e2c5200bc01705060a04034867f0cf6102c27b81970cea09b412b826a84db186436b83e3128a05a44e8426b8506065c7fb8b1482c3065c1418160802f065c1418161050219d41178283032e005c0118f27162908be12b826a802f0a0414181970cea08bc78e8035002e1dba117c22f0d3909ae70f869c832f0a0c129826b04da1cd404fc32d008e154c0468203013e065c4b6426d84d60a040238253179e3c7429d82831d9e401c33b826d0d3a13dc0df806b93ae260c035808c84db401c33e80470a763b3c135828104a62f3c78e828304aa09b462384f7037e06a44c1426d84d60a0c13d90070cfa011c135828104a62f3c78e81bf130609540d4426b84a60a0c14086411df61d2c1918883038605bc33b850a84a7442433f8f96840709ec28241c1854e0aca08cc5130a22190422d84db0e59008e08c832d004506b633a828305020c6c441816e8233046414182810636220c3ab826a82333b6c011c2970045040e18e8102804701bc2b685690502008c32f85a30c262f3c0d6811916c101ee1f5826c804701ec037856d0046040e0a286388047040c011867f019a19fc03785a90b3a0a0c140822b04aa2d5410683eb09021d94045402380de16a42b8856b0506080c011825317b60a240e08015001a0fca144cfeb029a0cda129c50d0dda0ae2101cfaf038200f40a68e531b8a0ae428641c19ca203fa081c06f0ad20a0c14080470206080c1299109179e0c240d688830a1605bc729803d023e16740e0425382060a24334806f008e15c42b482811f5e3e0401f8f5d0842094a144c103200d080e0818283050244241914103820619fc14182811f2e0c6a081c67f0cfa19dc023806f05060a0414485ab020609541f58f970383080c0e0428988fa19f43358677008e01bc140856904a608847c085ae84a72f3c81e8e96820716ac0b78f97110503362e2910480f70a0c1ad406f84a619a4066867f22120a2403d909b02060e5c03785250e59040e5e7909b1db60a042b98701035a1cb426d8635207a09cc04d83eb01130e6c7bd406f84a619a4066867f22120a2403d909b02062f3c76d871b0cf60a040c281d9022608ac5ed83970c321b5c396852106fe18ec81e868f04e638f4121844b0aca20bc41987690ef2022434e83e300920f14001806e811300d404484ff0d76101a081c1410b9a180a03dc0cd04a619fc88482890cd2076403d8137053101ee007854104a6033433f910905120a040ec828300f6107438089330e5a13445c6814d12f501ee06682530cfe442414481d900f60054102407b850206145ed83ff072e02a4055854f0cfe19ec0128103054601ec15584ff081d0aae05583b909f235a203dc02500f6170c27c83b88547008c396429991ee180a144c25305061d5a129c253019a3e5c14181ba84ff368c6ca8d8d18d626c4623425385020a0c18e814b1ac5088621d8422841b368c3318d8d19fa381462341d985060a0418e80cd044219d413586770cea2ea2066c2830502220c19180cd0cea19dc803826a819b0a04129825704b20334141818503b219fc135867f008e394c01e8fdb08f107661298177030a026c13f868103b2102c10680471ca600f46b88478841b2c543ab815f1d5a137c82c872c83b307642208047041909fe0458309008e12042a0820c819b0a0433d86710cca19f4129825704aa06146ac826b1aba33a46af8c5b008e17bc18480cd2181094e0c2816e849305a407e42438e82367a120cdfb0b8108be2d08b14845b1c0c198875716aa4412110c2830502052a106c16f01362c540af85870082111c7908dfa83b337f40208e5302dd052e0a58301060a)) (q (ReplayFast.packedGroup 6 0x1e845ed4179807e38542d58ba1036905be06284450f42398a0acca5901ab05bc04d81590d2a001c79b907908e205e46f781a301b638a47f5814f007a0cc4570838505b604d42c280d502c20b741e58c268347056434a8def14be05420bcc00702b205bc79b847120f203ec0bc80ab0136082c1c7854101b638a47f5814d004a0cc4570838505b60b647918a2505ba0c4c254861f18be20ec8188787103105be0bc80070fd600c419480c482b305e40ac80c502de0ca4018416f82b2068c0d280c50a8205bc7ea8159034603142a080db02a106960ac80c50a8212540d480310346069475984c7035b398c1988e48835303142a0855102763b1c21b89f30965069622180c482df0564062854102b206940b780c502f2001c221843f0a7a06a47318bb901363cc419881ad1c9239e42a78bf117ee2b84102815101560e1422980151b6e04942c08575176625d4536846b12f906b60038ae11f1d06a60d28f31006106960d1813b0061068e29285190a3e14540d1416f82b2031429c816f087e2a1a0d1c32f13b505be0ac875115de031429c843902c337bc0a880db1fa904fe09f8da082b3001c0b081590e9a030409f8179129643cc30a90ee82b3001c0b0813f08e241e43f58179069e05bc4a5814b21e618540ac416f800e05bc09f4161800e36843f5809b20f20584060816f032e052c132894b21e63c3a0cbc70320b105be29f894a82c3001c6d0847120f21fac0bc834f129643cc29f8615029605661978e43210a3c3a0a5cdfb01bb03745ed41498576333a09fccd3044e34ca097c21f0ca62122094c4cf09320d9208cc9590baa256a078c105092a03bc29f8c231de213e44d080f1062e04b402d83ee822f07ec06340c18e9e0302087c67b03fa0a3a083c67b097d040e0b489f481f7150413340f39f422e32076c05500b209a42b7827081bf0f1c58a40c7850e005c147407797d6094c03b83ab21920172044c17302ee1faa03bcbeb008e3cec86291091f2e199c12986b300ee031c0a08e8501da03a45bf80df0112311206fd0ad21fe2b2a044c08900ee2fac0238f3b218a1acc7bb91091f2e19e419683ab0552362c1f08d9a81ab3a3429340c781120cb41d5810281132fac0238f3b218a1acc6bf807797d6011c79d90c5065a3e5c39a83ab0aa624ac4e081bf13c61ab403b8ba480df10fc30d4023933601744458023075614ec18f808d01121f7c01e806f13560b4417a408980ba0eac04680fb138e13cc361895d0f5a26ac6f389c513760a340238e03137e273c4de8989077e0564592402381122c540dd8089011a270c4cd888b138e1b0c01186ef08ee01fa044c9c71386266c02e85030d86175484a89ab028239f404440679d9a3bb202ec27b00ba154c03380c70a090176033888b162a035403f80a31d3e03640778c23074604fc09e83b1075e110c0c28ffd0a1a0a3c02e828681ab2c544e3827b1392008c37980d50a821e844d583a304de372a044c9c500460222033cedb00cd02264e181510a2215044de846908da26fc7ec81071c763cf2033c88b011204ec033807f0a7e024c0a8406780ce022604489c480cf02344e3827b00ce027c4e2406784f627244e180231d8e28cc4cd80671379035606a8553137a27244e386bf04f6222c06c807f0a62008c352852d137613fc76d895d01be266c082812f05de07540d7842b1175037e27482e681ab270c06a820281b343cc61183ad192d031e02389c48147039c58a408984f6027c58a406f811203646e340678d920bfc352838d117610ac0ea4023911601bc03f853f01e603ac0778405162a019c4d580890eae008a044c7031b8e028c7fb40678d4e019c4e1406f81c206ec35280b30ba620fc037808d162a370c763899a80df03844e189c503763ef44cd80b31d16215448389ab0ba620443fe87a90d4a14bc89382d512e627247df8131018d019e2ea8f1b133605544e44023811a270c58a8a1f1786272200bc297004619d402e82830502005c18e814b02dd005e141819700ba008c33a807b0cf61b5c33f8619050219a40338273045e0f8c70f80970a1a005c76d810500de022406f903d0206130438a86990232045a03dc07b0665037e5158bce81130a0c29281410d9e040a037c00f01de0e6c41581a912e9019e00b800f004619d402e867f0c3219a439a81970506096c347850d1db601bc7d78067007a10846e0815718261a8c234896280cf01bc7d780170506065c02e80230cea003c12d8edb0a1a069433480df0112019c199810309820dfc35985a91845040e165904b0745037e08f80ff1c0201ee11686ec80df005c00781a30409008e0378c5d00f6008c33b865f0ce2065c14180df084a110c5aa8d9d147e311c66a8da71b1a365401582e281bf037c0378c5d00f6065c1418faf16aa18747258a61201a0a946f7900881bf01bc62e807b002e008c33b865f0ce201740cb8283050215c42c486130b4616945aa8bcf1b3a403406f806705b2025c1cd877d0d36311c2cb8da681bf102c0e6899080df01ec141828100dd008e03d82830502008c037c06f0ada168c081402381be005c1408e1f1e5201ec0118671032e0a0c6e0837b01de1aca06fc07b002e04140118035001e047c2d180ff0d2a037c5e78faf06ae192470040df8b46111422184b10d5d008e1408e1f00f6197c02e8017032e) (ReplayFast.packedGroup 6 0x14fc13280dc80f30274053813f001a1e8404480de801b1fac04d809d0026029c3ab819708e241e40448dfb0c8a1a2c159800d0185004e053809d0376004c03c87eb013609e403c87eb013611c483c900d069e02ac6fd856f0d1602fc34340ab80f204fc04480a7013a02ac06fc0930146252a055c1410cae01e43f58331028211c483c813f014e02743458a0d023e02ac06ecdc10d4a01fa009c0790fd6029c04e901f03a6007c009805c80f3029c04e8017018e03740bb809b20ea23746f0814101be045c01a83eb028a1504012815b00f22c5206fc0dd02fe005c053809d03a63bd45aa8c09002e03747db856b0136378446e809d018e029c1ae820b0d16047c1db81fd1b52368c6c68cd50cc6183c6b940dd813a029c0dd9104814f037c80780470a76037c7678fdb1eee2f3c196854b013a029c00b8e3b00fe03a430c847d01b903a604d8e53026a00f413140a78caa11f405340dd8d1e44144e780b58e8a02d2053c53b01be011c2a587eb08e2026c72980a7026a00f41598279069e149c0a080dc81bf027403b809f8e6a1d2c04f40b1a14e1cb204ec00b071602c4005809d002e19f41428fb721aa3d5c00040cb9ece106c069409d813a02c63f58007220a17143f58285000e011c058409d8016032c00b809b1f6e15ec04e80d580160002065c6830322407a006c015001a0fcc7d740c98a2a147c0a0842e818b037c3f540c3854e15ec10e40bf813608742bd82b30296048c21e8fae80270dcc00940bd8c0e1a2a05dc0170e2d02ae6df8edb021a0c7a037c035012e063a035c9850045018e0058fdb00c6385403780ab017602f415e806b016102f60318e1500160f9a05dc00b0b2502c61ea81e706fa1a72035d10501823744716808b1dea06ac39b806a8157002c060855301563edc0c88064815715ec0058fdb01361acc0318e150182154c032809d808e02b401e853b0191023e005838a810b12142f3406f801602c2031c063216a02140c14063811e031400785690ada018c005853900de157a047c00b013a3f6c29d856d1e0a058435985af011e011c06582b2813b3f6c29d855d0d96157a047c00b1fb615742f48085857a0272031c5f7018900de00587568063002c018803501360fac2a081510282146428f820b02ee0fcc29280ed018e07c40fd814b01fd00c61f58035013615040bb800b029a00c416680370cea41a421f8063098a03d2031ce63087e150400581ad1f423e6c3ac4037813600d40bb800b059a00dc58a40579bf608da01bc09b029a0fac2a5847f006e37ec82c8a0d01c500de01a83eb08fe021c02b80310016011c145809b029a031c0ff81fb03e207946198541006e018c0cb875480c711fc2a58a250c3e038a01bc21502ee1314268851d0ab6435c09482890c9500c601a809b07d605dc00582cd00c600dc018808680c7026c5dc821b1b76010e83c8471041500de01a809b07d605dc166800b162a011c3aa83eb0016026c01a8177059a2c5402a805904e200dc03e872908623c8a01bc00b011600c623f8b148017001c0188089017e010c031809b006a0fac2a0800b01aa41e4238912b04160e3c047808500b203b43d0808b08fe40c401b83a702fa100c1958170811f0e142a0812502021e8407640058176001405e4063808600c4003806303ea00d405f809b01aa44ac83c82bd092a0c4c18c808902a6023c1f590ef0a823fbc3a686a7018604fc29290590c7a408c47a81510afa0f343c1863080a701e408040458072404a021c043017e00c4003800b013611c483c80d50112011401e8e530416053c0a6912b01e6149c82c870508a611ec56b8e4500a6111c84286790ea5014e21d83af0c3e0d342ec8752808b010c00580d5008a03fc7e082bc808b002c06a8045017d010e05f8031000e002c04d80d50112010c029838f007a0acc0038043017e002c06a80310136014c044838f007a3c940038043017e002c06a80310136014c04484b917b61e1435a4053876a378425c4043815603a405f80070016035489580431f121674075875100a640c2075c48321dd02ae07480630642002c0188007027e02fc04d80d52256010c0cb90591bc214942898089073202ac0848889069a03ac1d7894a81d7111c2d78679160217aa074c0bf0062001c00580d52256010c0ae8897027d030e70d868b008b01145ed4043808600c4005800708e241e406a868b008b29841594043817e002c04d80d51c360872005c063018602fc0038031011203a415e8313052618040058dc700861334085804503163bba061c063018603a659880bf02f20612061c06305de05ec39a82bd06320c4c14990b50c02385470c856d08263f140708db709c6386c7d08fef0de23fec35382c11062268a05fc007070a001c01887eb007e02fc0a082931bfd02fe00380310fd602fc01f81510a7e06d205fc14d16620af4189829301d62b2a018c0c50062003c1944031817e296401840bf82de2ee4003838514b2398c04d8177018a10fc21b844508860564305803d029a3e8470d851d0a2e1c140c08a871d3e2b8410280e90b0204940908127017e1d4c170866d1032030a0c0ce6302b2031421f8e1b11ea3e840bb803d00162964221842503461d4c7f7866d0cb61a9c6cd8cd31b2636946c5818102fa0b8a0d1ce6302b23e842a9875100c905e60bc856b0a82))) (q (q (ReplayFast.packedGroup 6 0x333c0db802b0e123d140688d871f0a0f7402c8d5d023601cc3b38e271caa35ea02cc1fd020e042c0634049999e001472d8cf7036e00ac68a8049023635740fe811e8093091482687910eda0134036403b806234bc6678d91000a18846cb85910b6207441f185cf1046209c3e5876d021a031c01d8d15080233dc0f18d5d0236444a01dc10d1b2e2ffc60180a104ae3934675828b11ba15ac2bd80131ece051c38586b7093a12ac1188d868063001413a87eb0062066c67b4031999e072400cc0c30c09003611e8d7a800b333c00c8d2f0fd60034620802b039200c46978d9118ce026c31080050236357401d8cf7218217b4138821a80773644633844b0c4200ec22f8efd0a22148c1cc403b93d241dc4bc40059b22112c024823f00da1d9c3b68773100a1e7c002856504fa0d446bd403198ce0064697800d1882333c01587eb01362ffc601803b0226037c67b82210062361c6ae81d7056e365c6d09123056a16fc2ce8c8d01d20f4405e403b98ce0064697800d1882333c0e4802b00921fac04d8621011a08846c381d71b2e046c6ae803119ee0d9c1de878b079e1f2c01d803d00c900ee6c38c8d01ca01fc4378711084a1b1c33c848e806300646978c67001a31043f582211b0e075c6cb85bf199e07240f5897f002619e42ce80850d8d003600c800d00b200d4034400d806200ec01a80190fd6016c006808680b712041f5400d811200d41ab87eb013600941cd90d3001a03ec0564043819e3572018c03b00321fac04486210d0a0fac0188205008500c663380191a5e36443108ccf0fd600ec1f58efd0896289c343805900b633dc0d98979124200c2021c035010e177c78e403b806a319c310803b1b22112c4f48c9b08c23bf42f283cb2212021a01dc035003200ec038805903d235743f5809b01122ffc60180ad00860d5c2a0819f144a015c6bd89a506620b146a64071806a01c201dc035007601c600c80698fd6026c3108065815a09c4021403b803234bc66785fb1b2e072c4bf401980323104027827518ce333c5fe8c01018e045c01d81b103ca07fc6ae8d9119ee365c860805104a216442f685f3196e0fe468a822909e21b6c37083db07ae05dc7db8bdb0f321d8c6d08d87002e050407b82c90b5219244d2404f800e048436382850aa60304032403b803231046338ccf02da41b406381171b2e06c40f28d5d0b2216c467b90430f161e5402783eb1f5e2f3c68a803b0be61b9c6c383270722200434682a52245013e0d88c6719ee410c3c587cb1aba00d46678425015210ec6c38033074221bc1e7849d211a0ad4891800f191a036c72880e3004a296c360401980d204346208ccf0056319c310812300e2031c0d880190172035c145885d0cf6013a06bc22b04aa35ec0768cf6817300ac02484490896364433f8221091a122c6c383cf084a02e200cc1b1199e00ac63380491a2a049c21280190892112c6c8867f087612346c383cf0173166472b4019849602440d88019199e00ac024816d01e602e467b87770eea078c3ae87951aba035c094412798ce34541258091036201247d7812701e602e467b877503c61e546ae81298dce448c84683271c01049e224844b034e19fc6c84071818e01dc04680710056188408d8d5d03fa21740274071836200ac02486210456005c08d8d5d03fa078c6cb804f19ee20343c8876d00e20f3c1f08d87044210ec68a8489012211240794123818e1b1c03b808d0d8e401c7968fdb02361b2c6ae8d8703fa078c6cb821319ed0486003837d0d8d047e063810d800e042e03186c68203011c36340ff809209340ab8fcb101903d639a85610b8903ce0288251191d03b682181570f221de400240eb934a0f8c07582fb05fe40ec13e40eba10e158c17c8e3881d3167416f40df837a013411c878881bb180c10e404f9b3e06c46c88d9707c616c42c885db0b9e33dc41381e30eda013c6ae40cb83d233da061c3731af502c66cb80af842618046c340ab81821d3436340a78cbe19d4395409d86d62b0203dc60d18b101e680f910480c316cc25385ce803b002c3ad4013813a029c009800d002e01e42a0801d20ea2c143ab401d8026003433f86190cf61b5c03c80a90cd2005c053809d015e1a3c065807b003a106c81b850d1db602ac1ce83e30d39007604e80a70026003406386690cf619fc03c854107fe02a400b80af0d1e032c2a8813b003a428c52485ff0c321b5c34e83e301ba018405882430186037a06ec05d13761b1406e868881bf261c4d686270d8a1a244dc80dda00a390c1d4837e818702740538013001a19ec33f8079015e1a3c00b90a31492018430c86d70d3a0f8c06385ff01620fec00c8669048616c40d880c313a2264c4fb84af0c4a083c03f869f1a31030e057868f001a005c009867f0cd201e405480cb017f05a476d808c8163279c4df89cd1c0e02c2057c013001a19fc30c867b0dae19a41218079013a031c00b80af08963a3c4f5898f0496094468c8cdf0dc2078c68540798026003433f8669014e027484d8faf00f2394c7ae82430c321a3c210844b13ce26fc0b389631ede02c60b4894880f3027400680130cfe19ec00b8041006a102c03c90750dae186434e83e30a1a02ae4c589ad068226ea03cc09d001a00f41598013014e08b43ab8faf0161003600980a7013a04fc3ab800d00f2) (ReplayFast.packedGroup 6 0xc88286691c4219ec12186190dae17bc2c585b1001a1a741f1863710422014315862908961a3c2ff85e30802093c686400d800617bc0d881e521461a3c86085e2801300142e2863f001a3c047a58009050a004c84d8faf192e00648828e210cf6108401a8003022212ea00cc54f013600567db88dd1bc203240c94009801a3d2c780863f01121fac04d8027003204c43818eb71ba6132c26d86d10d9a11843fa841f068a19e42888b47040e36dc7e48009002a2cdc7288f78803318fc00c40278fd63d2c1f54019843e107c26d812e801b025c31f8449036200142e2871b000600345d782430fd644142f7867f0cf6186436b85b10c5220bc4128637079e0f8c34e803500aa021c00782050159003604b863f0e06099487680ad02821062002c32d07560034108800d0e9600146078c0b0a762e541d5832d051a0234186801912c6257c1df8027005a02ec62e85c90f762562016c95b12ae0d046c0402787561d2c649809c80330eac099400d800a0cb4060804708510016060828d0a762e5400280030e96011c4de870d137e26ec23383bf001a1f9c2268621190e008a006ce8b1832423a002c3ab065a128a001c0031b3e0034002832d0032009c3a5828d0c82368c069802c804f00140068019037e0dac0134019800a0034018805d02a60062018c00d000a0cb40018d9f01560a3432080308017002c3aa400593f600f40068039018235ec3a28004807b003401c80c1138900e600680338aa6012a002c0051b4500c606989cf18cd00b605a8c66805701740df802780ee0cb41ba808c8033368c169809513fd0036363800b0d8e00346bd80058006367c1b98d2f0cd20a2c1b98d2f0006367c12f8c6702ae0012006c6c70006367c5ff8c031af6003476d895d02ae319c02e8edb0e4e008c08284c10e52034c22c863f0dd61382006c05d02aa008a003c95d04ee255a002c0031b3e19a48878c670516096468a809104ba33dc028822b018e06c47f180b70b661ddc6cb875f021e0ba46ae40038032001400181db000d000e697800d005a000c6978019006200143108027005500b600c8003000a18845868684804f000c6c88019006200144bf81df03ba07840cf8c411aba03ac6cb4019806233dc0198d2f004e0064620402799ee00cc0138d2f000a00e40fc81f51b2e357401e802d18cd00f63108003000a07e43428d2f007a0de44e24027800a37f46c380031b2200cc69780310c4225fc342849703f20624620802707ba0ef2019c033000f001c0634033800a00cc62081f3016100ae4b790bb1329000e02180031a5e00c40328465000600ac0218049008a17146208d5d0f1a046c4e1808d025635bc070807f0e4a271a024c02b1882010c0248d5d023601dc0464049808600c4024897300ee02340b1832d12a901260158045988200140fb81dd1b2e02bc67b40438006023a01ec03902e6025c167803d1b5e0b34819403da186014c7a7402b800a000c69781f91b2e16c401581f503be357467b803d1b423a0c4108e271d3a35ea01ec045000900b60028d030f26201c74190131b4100ae571800480070014001802b1881000e0868005005a061c67b804d0062031c0f781f31aba365c08d803d0456095c37e8c671af61e4407f876d000601b201ecf8105162174080402d9a2a00b408f40078062001c3638da3003603044c1402d800a00cc620803103de07cc0ed8d5d02d633dc08d804d048a06643c8876d011a01b403a8d6f005a0f3c7088d8680670014015c1f1005500c600281b1030500ae09080c6800b333c0028031005600cc620805503622ffc6018ce31b2e06e40e7804319ed00ce0e881c9036e0162015c00500561fac6978089006200cc1308cf71af60dcc01d8605188100ee02a806f07d600d45b18205207a11cc7a74033999e001401880491b0e00cc04b87eb1a5e2ffc6018baf1bc21c2471d81471d12289440d8f5d07d633dc08a80df188100ae0158031000a0434145885d0d8e011c23e8a048057333c01d8c41006200140b6822b04b6095c67b8d150b6a41342f980970f1601246c383910b322004346800f021a00ac84680c71aba082489182b50b3a323401e8db71c5237bc08482eb066900ae667822b00763104002825b19ee41343c5803104ae012408687931012201c3c8876d1a2a17cc2da8d7b0056368c4148d9703fa41aa015cd8707221f2c026802b02da1cd4003810f1b2e16440e383e1046214c440080730ba21af419f4049887601047ae403b800a013c01d4031806231040248057009f013c08b40578c4200140188c410092016c69780690d0a25fc065800500623104024862100b634bc3f580690d0a25fc6678d970b2202240378035012e01545ff8c03047201c47a783cf015a0d5c2128daf0a82015c03090331b0e024c52b83311c8501c601a8ccf024a0c5c6468149055e26546d08d4d040a42b41504069840223ec07a8da300160196061897280b7333c02d8d2f0fd6072c0d98d9703da33da02dc1b1199e0f0402d8d97037233dc0ba825b16320b640a1405b878232345ff8c0311f600d414880f51b4619ec73581491b4101666978d971cb633da024c0050062310401dcd5d199e448c15a800f191a036c03740319b2200c4697803b0092300c002825717fe33ac31080a111ba3d9c0a3870b1c9a15ac72d8cf7009a)) (q (ReplayFast.packedGroup 6 0x154c23480250082005401183c3103e146c463801a801700ac0058017805e003e00280248017003429a8009004e01142a9874309de00947eb8023101e204436987e31d223bdc018803b053e04c4009862108a20052004c00b0586008c00480bf0016003c1a5844f0f4e023414d800c801f22c408e89f8801704ec754803510fe002c019808c801700d402389a3049226a401a800980020032003c00721ba3b1c4b34007800a011c0468163000e002c7ed8020800f3c6401c4001801e00640008f19003a001a000c00f0032000c87880010096003c00b853f01de12c400480d8802f005c359804906d100760018169011a059c1828017001e00642e28f1901e2256c2bb89570d66241c1a08d6110b20c5c3e2838112a9000600780190001000e001808d02d204dc00c800321ba259c7448028803304740264007a1ba259a001c1411d3e01fc27480470b8a39f44a586b321ba259c6d48017003a255c00184bd068e001c3e140178aa6007c00b8ec70022213400c401f8e92154c0b48167007a007c04683051d8e15dc028401f8aa6005c01b803d0e46007a01ec169011a059c0a08f031d3e06544b64017860a003c3a484ef0aa602fc25e816700321b0c2bb90950a5e004408c8465145e05042e6803b0c160e5c4b485dd002e1904342401b82ca0232008c6a700223b6c00d403382d204744d1401b809e0234008801b114a04740814011809e00cc029801b007a00441b889690692355201ec047003627d400d85bb009d00ce01e8ec7003600ca01ec01b0d42010c2e2801d007a05746d4405386160bec4b8405180a6256a00dc04f00a2006c00b90c880a300140288ec7003101460278ec700a2015400190dd12b50156763804f000a01544b3836f12d9015686e804e80a33b1c0278305000a171402890dd00a7259c4b684ef1615014600b86cf0a261bfc2c786b3033a35fa027c045004a00142e2802f0a5e008c00186cf0062144c2928eb10086215c07887fb00ce01fa026c0050067003401c90dd00490086006807f00721f7c07080b31d162154019811d026e00842fa8884806700140194039800a25a2006c00d115600e408e896a80730034023808d02c600e2001ce7300060a7a025c169011900364fb8039017e1402003c00d000d0126006806a808f003403b4045801a0172021c00d02a9008e006802280830034236403f801a283a01ec00d098100ee00690be807300344e34035801a266a018c00d135500be00689c2805700344de4027801a2572012c00d1389005600689be802700344c44011801a0c8a004c443001a002430087eb004a026421d8041002a1494291851f0a2a011c3b58013027a05040a680270ade15cc58a8685002243941d88bd0801318040068009008e1d5c2218017004a011c28c851f0a2a16dc0664015888600340b981770012011c01587572209002600a844302e6002200ac015004a149401785a50c220e5c053402f8c02002200ac0150886022200ac0250a4a148c28c851f0a2a00bc30886330c1200c42178601002900be01786130b5a16a4009403182820092017c025005e110c30087ea805f149428c851f0a2a34dc052864101b900b600680a2804b18042218013088200942568150804b110c00980250b521a4c35b402b801a08cc0c64025801a110c21a843b0082110461a802b099e126c24a802d08e20ffc0bb809b0026031c0128f7500fa3afa016c49501063842015c443086a11040238527001a180483c8013002e15445e68bb10136086c10b80a30d69000e32d8002800300343ad8000800719a40014029801a287c26b875b0cd20c7c864402797b61faa00dc00d0639006658a800d80c60352002c047000a054c06082d31e5a44448858fa71eee27844ea89ff00fe0684045801b1891001603b809f00ee02341968019000a01dc0068fdb065a084403f86a50e8a36a455d86930d2214ec78a400d851a0014305853b1d9e01dc046832d008e154c4de89c7137e257428289bb09e603e40064005800a00aa006c00d211d006602e81bf06e900362338415077e1244298839f093d000e320901f005e199c330874d0c7e19040048003007e00646968d2b004e017c851800d19c218bc61540279a0e349c62c8247132e26245458026803300bc393874d0c82006403d85470dda08ec4cb8989004f261486e8f2912ad006631f86410006428c00c82231851006631f8641005e1984004803f00be034c33381730006088c2a38d1319be344411a8093005231da006c42d19c1002600a8009000a17140068019018e1d340e991048033003400a80050b8a19a403c400d801a005600b87eb0012004c23880150c82026c0cb8f511f16005c002854f04e22b6c39984cb09be1b440409063179e057c58a80191c8a1a1200cca25029a3dea00ac641002e1fac04d819708e2004c00480050e6623b434286410136065c39984df09962b6c7a889ef1f16005c2a786b10ad608640a08fa1144a3fac1f584d7025a2c52004c0090c82005c3f5809b002a098400981970e6623b43f580890d0a00ec10340158012005c0448641002a0b5c39740158e9a0024320801704e2001400a8013018a039c35940158012190400b87eb01362d640cb87330d9a004c59086b080130024006c7eb0136153c00a80128013004c00c8285001206c400285c50e36) (ReplayFast.packedGroup 3 0x2c00081630002002c0048169000a259a000c00b00120234001800d000e023400180470002002c00489a313f213ac016807e800f02340018007008e0004004800f12ce268c1f489f8801f0234001800b0012003607e816712d9000e006800f0016002486e80110006256a008c0010012002c86e8c4f12b1003e0068009008e259c86e800a800f011c2e2400180160034003800100164374004824912d90016002800b00120bf2005c00d001615040048027008a008c007802f0b8a009400a80310df204e4008801306b215240b287b5011a213c07882948023188c0084015807e2c12005c009004e002c0158045002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27816 : (runProg 6 (evenMask 217) (s27816,get4 s27816 0) p27816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h56 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u30 := (R u62 (R u26 (R u22 Z1537 22) 26) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1035,Z4923,Z1035,Z1035⟩,⟨Z1881,(R (R Z6587 u30 30) u94 94),Z1881,Z1881⟩,(R u113 Z2719 113)⟩,⟨⟨Z182,(R (R Z4003 u8 8) u72 72),Z182,Z182⟩,⟨Z1234,Z5234,Z1234,Z1234⟩,⟨Z2087,Z7246,Z2087,Z2087⟩,Z2887⟩,⟨⟨(R u107 Z545 107),Z4520,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1424 26),Z5402,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2297 45),Z7552,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u26 (R u22 Z900 22) 26),(R (R (R Z4796 u8 8) u72 72) u124 124),(R u26 (R u22 Z900 22) 26),(R u26 (R u22 Z900 22) 26)⟩,⟨(R Z1647 u30 30),(R (R Z5783 u56 56) u124 124),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u113 Z2518 113),(R (R (R Z7775 u30 30) u94 94) u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1096 22),Z4995,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1931 109),Z6792,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2787⟩,⟨⟨(R u65 Z232 65),(R (R Z4032 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1302 u90 90),Z5267,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2176,Z7405,Z2176,Z2176⟩,(R u62 Z2952 62)⟩,⟨⟨Z594,Z4648,Z594,Z594⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5548 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z7634 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3232⟩,⟨⟨Z968,(R (R Z4843 u8 8) u72 72),Z968,Z968⟩,⟨Z1754,Z5856,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3860,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1159,Z5021,Z1159,Z1159⟩,⟨(R u70 Z1987 70),(R (R Z6852 u30 30) u94 94),(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2822⟩,⟨⟨Z340,(R Z4109 u124 124),Z340,Z340⟩,⟨(R (R u26 Z1333 26) u30 30),Z5302,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u43 Z2224 43),Z7448,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4740 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,(R Z5676 u56 56),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7688 u30 30) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3274⟩,⟨⟨Z997,(R (R Z4862 u8 8) u72 72),Z997,Z997⟩,⟨Z1807,Z6227,Z1807,Z1807⟩,(R u113 Z2614 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,(R Z5053 u56 56),Z1186,Z1186⟩,⟨Z2047,(R (R (R Z7137 u30 30) u94 94) u95 95),Z2047,Z2047⟩,Z2871⟩,⟨⟨Z459,Z4294,Z459,Z459⟩,⟨Z1395,(R Z5369 u56 56),Z1395,Z1395⟩,⟨(R u107 Z2241 107),(R (R Z7503 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3067⟩,⟨⟨(R Z776 u95 95),(R (R Z4776 u8 8) u72 72),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1590,(R Z5739 u56 56),Z1590,Z1590⟩,⟨(R Z2486 u80 80),(R (R Z7739 u30 30) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3325⟩,⟨⟨Z1019,(R (R (R Z4880 u8 8) u72 72) u124 124),Z1019,Z1019⟩,⟨Z1853,(R (R Z6457 u30 30) u94 94),Z1853,Z1853⟩,(R Z2675 u124 124),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1039,Z4929,Z1039,Z1039⟩,⟨Z1885,(R (R Z6596 u30 30) u94 94),Z1885,Z1885⟩,Z2731⟩,⟨⟨(R Z190 u72 72),(R (R Z4008 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1250 u72 72) u86 86),Z5250,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R Z2098 u72 72),(R (R (R Z7257 u30 30) u94 94) u95 95),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2891⟩,⟨⟨(R u107 Z554 107),Z4550,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1429 26),(R Z5409 u124 124),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2308 45),(R (R Z7579 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z933 u90 90),(R (R Z4816 u8 8) u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R Z5792 u56 56),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨Z2522,(R (R Z7779 u30 30) u94 94),Z2522,Z2522⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u22 (R Z1119 u6 6) 22) u30 30),(R Z4999 u124 124),(R (R u22 (R Z1119 u6 6) 22) u30 30),(R (R u22 (R Z1119 u6 6) 22) u30 30)⟩,⟨Z1949,(R (R Z6809 u30 30) u94 94),Z1949,Z1949⟩,(R Z2808 u56 56)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (R Z4036 u8 8) u56 56) u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1309 26),Z5276,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2197,Z7422,Z2197,Z2197⟩,Z2960⟩,⟨⟨Z611,Z4692,Z611,Z611⟩,⟨Z1477,(R Z5578 u124 124),Z1477,Z1477⟩,⟨Z2329,(R (R Z7653 u30 30) u94 94),Z2329,Z2329⟩,Z3242⟩,⟨⟨Z984,(R (R Z4848 u8 8) u72 72),Z984,Z984⟩,⟨Z1769,(R Z5865 u56 56),Z1769,Z1769⟩,⟨(R u113 Z2556 113),(R (R Z7796 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1163,Z5030,Z1163,Z1163⟩,⟨Z1996,Z6868,Z1996,Z1996⟩,Z2831⟩,⟨⟨Z345,Z4120,Z345,Z345⟩,⟨Z1368,Z5328,Z1368,Z1368⟩,⟨(R u107 Z2228 107),(R (R Z7454 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u109 Z663 109),(R (R Z4744 u8 8) u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,(R Z5694 u56 56),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7699 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3283⟩,⟨⟨Z1001,(R (R Z4867 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R (R Z6314 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628,Z3632⟩⟩,⟨⟨⟨Z141,(R (R Z3895 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1195 u95 95),Z5198,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2051,(R (R Z7142 u30 30) u94 94),Z2051,Z2051⟩,Z2875⟩,⟨⟨(R u78 Z486 78),Z4474,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1409 u95 95),Z5375,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u43 Z2245 43),(R (R Z7522 u30 30) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3075⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1596,Z5746,Z1596,Z1596⟩,⟨(R u113 Z2506 113),Z7752,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩,⟨⟨Z1023,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1023,Z1023⟩,⟨Z1862,Z6476,Z1862,Z1862⟩,(R Z2679 u124 124),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1068,Z4936,Z1068,Z1068⟩,⟨Z1889,(R (R Z6600 u30 30) u94 94),Z1889,Z1889⟩,Z2763⟩,⟨⟨(R u1 Z206 1),(R (R Z4016 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R Z5255 u124 124),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7264 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z559,Z4570,Z559,Z559⟩,⟨Z1438,Z5521,Z1438,Z1438⟩,⟨(R u109 Z2315 109),(R (R Z7599 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u62 (R Z3180 u30 30) 62)⟩,⟨⟨Z944,(R (R Z4820 u8 8) u72 72),Z944,Z944⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5807 u56 56),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7783 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1151,Z5005,Z1151,Z1151⟩,⟨(R Z1965 u6 6),(R (R Z6839 u30 30) u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R Z2812 u56 56)⟩,⟨⟨Z315,(R (R Z4046 u8 8) u72 72),Z315,Z315⟩,⟨(R u26 Z1316 26),(R Z5282 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2203,Z7429,Z2203,Z2203⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨Z615,(R Z4700 u124 124),Z615,Z615⟩,⟨Z1510,Z5653,Z1510,Z1510⟩,⟨(R u45 Z2334 45),(R (R Z7657 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3262 u95 95)⟩,⟨⟨Z989,(R (R Z4853 u8 8) u72 72),Z989,Z989⟩,⟨Z1775,Z5976,Z1775,Z1775⟩,⟨(R u49 Z2576 49),Z7832,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z5036,Z1167,Z1167⟩,⟨Z2020,(R (R Z7073 u30 30) u94 94),Z2020,Z2020⟩,Z2836⟩,⟨⟨(R Z349 u72 72),Z4232,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1381,Z5352,Z1381,Z1381⟩,⟨(R u107 Z2233 107),(R (R Z7458 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R Z4748 u8 8) u72 72) u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1582,Z5701,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7704 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3310⟩,⟨⟨Z1005,(R (R Z4871 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1838,Z6348,Z1838,Z1838⟩,Z2652,Z3641⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z3982 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1199 u95 95),(R Z5205 u124 124),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R (R Z2073 u8 8) u56 56),Z7172,(R (R Z2073 u8 8) u56 56),(R (R Z2073 u8 8) u56 56)⟩,Z2879⟩,⟨⟨Z500,Z4494,Z500,Z500⟩,⟨(R u26 Z1414 26),(R Z5379 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2250 43),(R (R Z7532 u30 30) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4787 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1632,Z5763,Z1632,Z1632⟩,⟨(R u113 Z2510 113),Z7765,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3368⟩,⟨⟨Z1027,(R (R (R Z4891 u8 8) u72 72) u124 124),Z1027,Z1027⟩,⟨Z1869,(R (R (R Z6572 u30 30) u94 94) u95 95),Z1869,Z1869⟩,(R u49 Z2687 49),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1090 u86 86),(R Z4975 u56 56),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1913,Z6779,Z1913,Z1913⟩,(R Z2783 u86 86)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4028 u8 8) u72 72),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1292,Z5260,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7292,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z579,Z4586,Z579,Z579⟩,⟨Z1456,Z5541,Z1456,Z1456⟩,⟨(R u109 Z2321 109),(R (R Z7603 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u62 (R Z3184 u30 30) 62)⟩,⟨⟨Z959,(R (R Z4838 u8 8) u72 72),Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5829 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7788 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,(R Z5009 u124 124),Z1155,Z1155⟩,⟨Z1981,(R (R (R Z6848 u30 30) u94 94) u95 95),Z1981,Z1981⟩,Z2818⟩,⟨⟨(R Z323 u8 8),Z4056,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1323 26),Z5291,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2211 43),(R (R Z7435 u30 30) u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z4734 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5667,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2357 109),(R Z7666 u95 95),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u62 Z3267 62)⟩,⟨⟨Z993,(R (R Z4858 u8 8) u72 72),Z993,Z993⟩,⟨Z1781,Z6012,Z1781,Z1781⟩,(R u113 Z2602 113),Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1178,Z5046,Z1178,Z1178⟩,⟨Z2041,(R (R Z7109 u30 30) u94 94),Z2041,Z2041⟩,Z2867⟩,⟨⟨(R u65 Z434 65),(R Z4242 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z5360 u124 124),Z1388,Z1388⟩,⟨(R u107 Z2237 107),Z7474,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3057⟩,⟨⟨Z750,(R (R Z4772 u8 8) u72 72),Z750,Z750⟩,⟨Z1586,Z5716,Z1586,Z1586⟩,⟨Z2482,(R (R Z7735 u30 30) u94 94),Z2482,Z2482⟩,(R Z3314 u126 126)⟩,⟨⟨Z1009,(R (R Z4876 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1847,Z6384,Z1847,Z1847⟩,Z2661,Z3656⟩⟩,⟨⟨⟨Z175,(R (R Z3994 u8 8) u72 72),Z175,Z175⟩,⟨Z1206,Z5226,Z1206,Z1206⟩,⟨Z2080,Z7226,Z2080,Z2080⟩,Z2883⟩,⟨⟨(R u43 Z519 43),Z4510,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1419,Z5392,Z1419,Z1419⟩,⟨(R u107 Z2272 107),(R (R Z7536 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4792 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1642 16),(R Z5776 u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2514 113),(R (R (R Z7771 u30 30) u94 94) u95 95),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3388⟩,⟨⟨Z1031,(R (R Z4897 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1876,(R (R Z6582 u30 30) u94 94),Z1876,Z1876⟩,(R u113 Z2712 113),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1036,Z4925,Z1036,Z1036⟩,⟨Z1882,(R (R Z6588 u30 30) u94 94),Z1882,Z1882⟩,(R u113 Z2720 113)⟩,⟨⟨Z187,(R (R Z4004 u8 8) u72 72),Z187,Z187⟩,⟨Z1236,Z5247,Z1236,Z1236⟩,⟨Z2089,(R (R Z7248 u30 30) u94 94),Z2089,Z2089⟩,Z2888⟩,⟨⟨(R u107 Z547 107),Z4532,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1425 26),Z5403,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2300 45),Z7561,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z4798 u8 8) u72 72),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1669,(R Z5785 u56 56),Z1669,Z1669⟩,⟨(R u113 Z2519 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1099 22),Z4996,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1939,Z6794,Z1939,Z1939⟩,Z2801⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1304 u90 90),Z5268,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2177,Z7406,Z2177,Z2177⟩,(R u26 Z2956 26)⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨(R Z1464 u124 124),Z5558,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z7643 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3234⟩,⟨⟨Z979,(R (R Z4844 u8 8) u72 72),Z979,Z979⟩,⟨Z1755,(R Z5859 u56 56),Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R Z7793 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1160,Z5023,Z1160,Z1160⟩,⟨(R u70 Z1988 70),(R (R Z6853 u30 30) u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2823⟩,⟨⟨Z341,(R Z4110 u124 124),Z341,Z341⟩,⟨Z1360,(R Z5304 u124 124),Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z7451,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u109 Z657 109),(R (R Z4741 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,Z5682,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7695,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u62 Z3276 62)⟩,⟨⟨Z998,(R (R Z4863 u8 8) u72 72),Z998,Z998⟩,⟨(R u107 Z1815 107),Z6296,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2616 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,(R Z5055 u124 124),Z1187,Z1187⟩,⟨Z2048,(R (R Z7138 u30 30) u94 94),Z2048,Z2048⟩,Z2872⟩,⟨⟨(R u26 Z469 26),Z4402,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1401,Z5372,Z1401,Z1401⟩,⟨Z2242,Z7506,Z2242,Z2242⟩,Z3069⟩,⟨⟨(R u16 Z783 16),(R (R Z4777 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1591,Z5742,Z1591,Z1591⟩,⟨(R u49 Z2490 49),(R (R Z7740 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3327⟩,⟨⟨Z1020,(R (R Z4882 u8 8) u72 72),Z1020,Z1020⟩,⟨Z1856,(R (R Z6458 u30 30) u94 94),Z1856,Z1856⟩,(R Z2676 u124 124),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1041,Z4931,Z1041,Z1041⟩,⟨Z1886,(R (R Z6597 u30 30) u94 94),Z1886,Z1886⟩,Z2734⟩,⟨⟨(R Z192 u72 72),(R (R Z4010 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1251 u72 72) u86 86),Z5251,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R Z2099 u72 72),(R (R Z7258 u30 30) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2892⟩,⟨⟨(R u107 Z556 107),Z4556,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1431,Z5411,Z1431,Z1431⟩,⟨(R u45 Z2311 45),(R (R Z7588 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u62 Z3160 62)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z4817 u8 8) u72 72),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R Z5793 u124 124),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2523 49),(R (R Z7780 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,Z5001,Z1148,Z1148⟩,⟨Z1955,(R (R Z6820 u30 30) u94 94),Z1955,Z1955⟩,(R Z2809 u56 56)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (R Z4038 u8 8) u72 72) u124 124),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u26 Z1310 26),Z5279,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2198,Z7424,Z2198,Z2198⟩,(R u26 Z2962 26)⟩,⟨⟨(R Z612 u80 80),(R Z4694 u56 56),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1489 u30 30),Z5580,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2330 45),(R (R Z7654 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩,⟨⟨Z985,(R (R Z4849 u8 8) u72 72),Z985,Z985⟩,⟨Z1771,(R Z5867 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R Z7810 u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1164,(R Z5032 u56 56),Z1164,Z1164⟩,⟨Z2006,Z6876,Z2006,Z2006⟩,Z2833⟩,⟨⟨Z346,Z4210,Z346,Z346⟩,⟨Z1371,Z5329,Z1371,Z1371⟩,⟨(R u107 Z2229 107),(R (R Z7455 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u109 Z664 109),(R (R Z4745 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,Z5697,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7700 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3298⟩,⟨⟨Z1002,(R (R Z4868 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R (R Z6315 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2648,Z3633⟩⟩,⟨⟨⟨Z161,(R (R Z3974 u8 8) u72 72),Z161,Z161⟩,⟨(R Z1196 u95 95),Z5199,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2054,(R (R Z7144 u30 30) u94 94),Z2054,Z2054⟩,Z2876⟩,⟨⟨(R u78 Z492 78),Z4480,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1411 u95 95),Z5376,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u43 Z2246 43),Z7525,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3076⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R (R Z4781 u8 8) u72 72) u124 124),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1625,(R Z5749 u56 56),Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z7761,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3355⟩,⟨⟨Z1024,(R (R (R Z4886 u8 8) u72 72) u124 124),Z1024,Z1024⟩,⟨Z1864,Z6561,Z1864,Z1864⟩,(R Z2680 u124 124),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,Z4942,Z1082,Z1082⟩,⟨Z1890,(R Z6622 u95 95),Z1890,Z1890⟩,Z2772⟩,⟨⟨(R u1 Z207 1),(R (R Z4020 u8 8) u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u26 Z1255 26),Z5257,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7270 u95 95),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨Z1444,Z5527,Z1444,Z1444⟩,⟨(R u109 Z2316 109),(R (R Z7600 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 (R Z3181 u30 30) 62)⟩,⟨⟨Z945,(R (R Z4821 u8 8) u72 72),Z945,Z945⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5811 u56 56) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7785 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1152,Z5006,Z1152,Z1152⟩,⟨(R u70 Z1973 70),Z6843,(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2815⟩,⟨⟨Z318,(R (R Z4047 u8 8) u72 72),Z318,Z318⟩,⟨(R u26 Z1317 26),Z5284,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2204,Z7430,Z2204,Z2204⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z616 u80 80),Z4708,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1513 u94 94) u95 95),Z5657,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7658 u30 30) u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R Z3263 u95 95)⟩,⟨⟨Z990,(R (R Z4854 u8 8) u72 72),Z990,Z990⟩,⟨Z1778,Z5984,Z1778,Z1778⟩,⟨(R u49 Z2579 49),Z7842,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,Z5042,Z1168,Z1168⟩,⟨Z2021,(R (R Z7086 u30 30) u94 94),Z2021,Z2021⟩,Z2837⟩,⟨⟨(R Z350 u72 72),Z4234,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1383,Z5353,Z1383,Z1383⟩,⟨(R u107 Z2234 107),(R (R Z7459 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z724,(R (R Z4750 u8 8) u72 72),Z724,Z724⟩,⟨Z1583,(R Z5704 u56 56),Z1583,Z1583⟩,⟨Z2435,Z7728,Z2435,Z2435⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z1006,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1006,Z1006⟩,⟨Z1840,Z6356,Z1840,Z1840⟩,(R Z2653 u56 56),Z3651⟩⟩,⟨⟨⟨Z165,(R (R Z3983 u8 8) u72 72),Z165,Z165⟩,⟨(R Z1200 u95 95),Z5207,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2076,Z7191,Z2076,Z2076⟩,Z2880⟩,⟨⟨(R u78 Z503 78),Z4496,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1415 26),Z5381,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2252 43),(R (R Z7533 u30 30) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4789 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1633 16),(R Z5764 u56 56),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2511 113),Z7768,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3382⟩,⟨⟨Z1028,(R (R Z4893 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1870,(R (R Z6574 u30 30) u94 94),Z1870,Z1870⟩,(R u49 Z2694 49),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1091 u86 86),(R Z4976 u124 124),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u109 Z1918 109),Z6781,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2784 u86 86) u126 126)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4029 u8 8) u72 72),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1293,Z5262,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7398,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2946⟩,⟨⟨(R u16 Z582 16),Z4620,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1460 u90 90),Z5542,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2322 109),(R (R Z7604 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3211⟩,⟨⟨Z960,(R (R Z4839 u8 8) u72 72),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5831,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7789 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1156,Z5011,Z1156,Z1156⟩,⟨(R u70 Z1982 70),(R (R Z6849 u30 30) u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2819⟩,⟨⟨(R Z324 u8 8),Z4080,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u26 Z1327 26),Z5293,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2213 43),Z7442,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2999⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4735 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1517 u94 94),(R Z5669 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7673,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u62 Z3268 62)⟩,⟨⟨Z994,(R (R Z4859 u8 8) u72 72),Z994,Z994⟩,⟨Z1782,Z6028,Z1782,Z1782⟩,(R u113 Z2603 113),Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1180,(R Z5047 u56 56),Z1180,Z1180⟩,⟨Z2043,(R (R Z7128 u30 30) u94 94),Z2043,Z2043⟩,Z2868⟩,⟨⟨(R u65 Z440 65),Z4250,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z5362,Z1389,Z1389⟩,⟨(R u107 Z2238 107),Z7478,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3061⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z4773 u8 8) u72 72),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1587,Z5727,Z1587,Z1587⟩,⟨(R Z2483 u80 80),(R (R Z7736 u30 30) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z1016,(R (R Z4877 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1849,Z6400,Z1849,Z1849⟩,Z2666,Z3668⟩⟩,⟨⟨⟨Z176,(R (R Z3995 u8 8) u72 72),Z176,Z176⟩,⟨(R u22 Z1212 22),Z5227,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2081,(R (R Z7229 u30 30) u94 94),Z2081,Z2081⟩,Z2884⟩,⟨⟨(R u43 Z522 43),Z4512,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1420,(R Z5393 u56 56),Z1420,Z1420⟩,⟨(R u107 Z2273 107),(R (R Z7537 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z883,(R (R Z4793 u8 8) u72 72),Z883,Z883⟩,⟨Z1643,(R Z5779 u56 56),Z1643,Z1643⟩,⟨(R u113 Z2515 113),(R (R (R Z7772 u30 30) u94 94) u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3432⟩,⟨⟨Z1032,(R (R (R (R Z4898 u8 8) u56 56) u72 72) u124 124),Z1032,Z1032⟩,⟨Z1877,(R (R Z6584 u30 30) u94 94),Z1877,Z1877⟩,(R u113 Z2713 113),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1037,Z4926,Z1037,Z1037⟩,⟨Z1883,(R (R Z6590 u30 30) u94 94),Z1883,Z1883⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z188 u72 72),(R (R Z4006 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1245,Z5248,Z1245,Z1245⟩,⟨Z2092,Z7253,Z2092,Z2092⟩,Z2889⟩,⟨⟨(R u107 Z548 107),Z4534,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1426 26),(R Z5404 u56 56),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2301 45),Z7562,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z4814 u8 8) u72 72),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R Z5787 u124 124),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2520 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1102 22),Z4997,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1943,(R (R Z6797 u30 30) u94 94),Z1943,Z1943⟩,Z2803⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1305 u90 90),Z5269,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2178,Z7410,Z2178,Z2178⟩,(R u62 Z2958 62)⟩,⟨⟨Z605,(R Z4680 u56 56),Z605,Z605⟩,⟨(R (R Z1465 u90 90) u124 124),Z5561,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2327 109),Z7646,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3235⟩,⟨⟨Z980,(R (R (R Z4845 u8 8) u56 56) u72 72),Z980,Z980⟩,⟨Z1756,(R Z5861 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R Z7794 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,(R Z5025 u56 56),Z1161,Z1161⟩,⟨(R u70 Z1989 70),(R (R Z6854 u30 30) u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2828⟩,⟨⟨Z342,(R Z4111 u124 124),Z342,Z342⟩,⟨Z1361,Z5306,Z1361,Z1361⟩,⟨(R u107 Z2226 107),Z7452,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u109 Z659 109),(R (R Z4742 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1576,Z5688,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7697 u30 30) u94 94) u95 95),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u62 Z3277 62)⟩,⟨⟨Z999,(R (R (R Z4864 u8 8) u56 56) u72 72),Z999,Z999⟩,⟨(R u107 Z1818 107),Z6304,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,Z5194,Z1190,Z1190⟩,⟨Z2049,(R (R Z7140 u30 30) u94 94),Z2049,Z2049⟩,Z2873⟩,⟨⟨(R u26 Z475 26),Z4470,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1407 u95 95),Z5373,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u43 Z2243 43),Z7507,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3070⟩,⟨⟨(R u16 Z784 16),(R (R Z4778 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1592,(R Z5743 u56 56),Z1592,Z1592⟩,⟨(R u49 Z2495 49),(R Z7744 u95 95),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3339⟩,⟨⟨Z1021,(R (R Z4883 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1858,(R (R Z6459 u30 30) u94 94),Z1858,Z1858⟩,Z2677,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,Z4932,Z1042,Z1042⟩,⟨Z1887,(R (R Z6598 u30 30) u94 94),Z1887,Z1887⟩,(R u62 (R u22 Z2743 22) 62)⟩,⟨⟨(R Z193 u72 72),(R (R Z4011 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1252 u72 72),Z5252,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2100 u72 72),(R (R Z7261 u30 30) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2893⟩,⟨⟨(R u107 Z557 107),Z4560,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1432,(R (R Z5412 u56 56) u124 124),Z1432,Z1432⟩,⟨(R u45 Z2312 45),(R (R (R Z7597 u30 30) u94 94) u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 Z3169 62)⟩,⟨⟨Z936,(R (R Z4818 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1676 u80 80) u95 95),Z5802,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u49 Z2524 49),(R (R Z7781 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1149,Z5003,Z1149,Z1149⟩,⟨Z1960,Z6824,Z1960,Z1960⟩,(R Z2810 u56 56)⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R Z4039 u8 8) u72 72) u124 124),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R u26 Z1311 26),Z5280,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2201,(R (R Z7425 u30 30) u94 94),Z2201,Z2201⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨(R Z613 u80 80),(R Z4696 u56 56),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1490 u30 30),(R (R Z5581 u56 56) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2331 45),(R (R Z7655 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3260 u95 95)⟩,⟨⟨Z986,(R (R Z4850 u8 8) u72 72),Z986,Z986⟩,⟨Z1772,(R (R Z5870 u56 56) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R Z7813 u95 95),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R Z5033 u124 124),Z1165,Z1165⟩,⟨Z2017,Z6877,Z2017,Z2017⟩,Z2834⟩,⟨⟨(R Z347 u72 72),Z4214,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1377,Z5332,Z1377,Z1377⟩,⟨(R u107 Z2230 107),(R (R Z7456 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4746 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1580,(R Z5698 u56 56),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7701 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3299⟩,⟨⟨Z1003,(R (R Z4869 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1833,(R (R Z6316 u30 30) u94 94),Z1833,Z1833⟩,(R Z2650 u56 56),Z3635⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3975 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1197,Z5201,Z1197,Z1197⟩,⟨Z2060,(R Z7150 u95 95),Z2060,Z2060⟩,Z2877⟩,⟨⟨(R u78 Z496 78),Z4484,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1412 u95 95),Z5377,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2247 43),Z7526,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3077⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4783 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1630,(R Z5758 u124 124),Z1630,Z1630⟩,⟨(R u113 Z2508 113),Z7762,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨Z1025,(R (R Z4889 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1866,Z6563,Z1866,Z1866⟩,Z2681,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1083,(R Z4948 u56 56),Z1083,Z1083⟩,⟨(R u45 Z1892 45),(R (R Z6739 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2781 u126 126)⟩,⟨⟨(R Z218 u6 6),(R (R Z4024 u8 8) u72 72),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u26 Z1258 26),Z5258,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7282,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z576 16),(R Z4576 u56 56),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1445,Z5531,Z1445,Z1445⟩,⟨(R u109 Z2317 109),(R (R Z7601 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u62 (R Z3182 u30 30) 62)⟩,⟨⟨Z957,(R (R (R Z4822 u8 8) u56 56) u72 72),Z957,Z957⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5813 u56 56),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7786 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3825,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1153,Z5007,Z1153,Z1153⟩,⟨(R u70 Z1976 70),Z6844,(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2816⟩,⟨⟨Z320,(R (R Z4048 u8 8) u72 72),Z320,Z320⟩,⟨(R u26 Z1321 26),(R Z5288 u56 56),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2205,Z7431,Z2205,Z2205⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R Z617 u80 80),(R (R Z4712 u56 56) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5658,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7659 u30 30) u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3264⟩,⟨⟨Z991,(R (R (R Z4855 u8 8) u56 56) u72 72),Z991,Z991⟩,⟨Z1779,(R (R Z5994 u30 30) u94 94),Z1779,Z1779⟩,⟨(R u49 Z2588 49),Z7851,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1175,(R Z5043 u56 56),Z1175,Z1175⟩,⟨Z2032,Z7091,Z2032,Z2032⟩,Z2838⟩,⟨⟨(R Z351 u72 72),Z4236,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1384,Z5356,Z1384,Z1384⟩,⟨(R u107 Z2235 107),(R (R Z7460 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 Z727 16),(R (R Z4768 u8 8) u72 72),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1584,Z5708,Z1584,Z1584⟩,⟨(R u16 Z2455 16),(R (R (R Z7733 u30 30) u94 94) u95 95),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z1007,(R (R (R Z4873 u8 8) u72 72) u124 124),Z1007,Z1007⟩,⟨Z1841,(R (R Z6366 u30 30) u94 94),Z1841,Z1841⟩,(R Z2654 u56 56),Z3653⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z3984 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,Z5223,Z1201,Z1201⟩,⟨Z2077,(R (R Z7193 u30 30) u94 94),Z2077,Z2077⟩,Z2881⟩,⟨⟨(R Z509 u90 90),(R Z4498 u56 56),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1416 26),Z5382,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2269 107),(R (R Z7534 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4790 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1634,Z5767,Z1634,Z1634⟩,⟨(R u113 Z2512 113),(R (R (R Z7769 u30 30) u94 94) u95 95),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3384⟩,⟨⟨Z1029,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1029,Z1029⟩,⟨Z1873,(R (R Z6576 u30 30) u94 94),Z1873,Z1873⟩,(R u49 Z2700 49),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1093 u86 86),Z4991,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1924 109),(R (R Z6784 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2785 u86 86) u126 126)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4030 u8 8) u72 72),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1296,Z5263,Z1296,Z1296⟩,⟨Z2155,Z7399,Z2155,Z2155⟩,(R u62 Z2947 62)⟩,⟨⟨Z589,Z4628,Z589,Z589⟩,⟨(R (R Z1461 u90 90) u124 124),Z5546,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2323 109),Z7628,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3216⟩,⟨⟨Z962,(R (R Z4840 u8 8) u72 72),Z962,Z962⟩,⟨Z1731,(R Z5853 u56 56),Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R (R Z7790 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3858,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1157,Z5016,Z1157,Z1157⟩,⟨(R u70 Z1984 70),(R (R Z6850 u30 30) u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2820⟩,⟨⟨(R Z325 u8 8),Z4104,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R (R u26 Z1329 26) u30 30),Z5298,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u43 Z2214 43),(R (R Z7444 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4737 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1518 u95 95),Z5671,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2360 109),Z7680,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3270⟩,⟨⟨Z995,(R (R Z4860 u8 8) u72 72),Z995,Z995⟩,⟨Z1784,(R (R Z6134 u30 30) u94 94),Z1784,Z1784⟩,(R u113 Z2604 113),Z3596⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1181,(R Z5048 u124 124),Z1181,Z1181⟩,⟨Z2044,Z7133,Z2044,Z2044⟩,Z2869⟩,⟨⟨(R u65 Z449 65),Z4252,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z5363,Z1390,Z1390⟩,⟨(R u107 Z2239 107),Z7482,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3063⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z4774 u8 8) u72 72),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1588,(R Z5728 u56 56),Z1588,Z1588⟩,⟨(R Z2484 u80 80),(R (R Z7737 u30 30) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3321⟩,⟨⟨Z1017,(R (R Z4878 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1850,(R (R Z6414 u30 30) u94 94),Z1850,Z1850⟩,Z2667,Z3671⟩⟩,⟨⟨⟨Z177,(R (R Z3996 u8 8) u72 72),Z177,Z177⟩,⟨(R (R Z1226 u8 8) u56 56),Z5229,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2083,Z7238,Z2083,Z2083⟩,Z2885⟩,⟨⟨(R u43 Z531 43),Z4514,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1422,Z5396,Z1422,Z1422⟩,⟨(R u107 Z2275 107),(R (R Z7538 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u26 (R u22 Z894 22) 26),(R (R Z4794 u8 8) u72 72),(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨(R u16 Z1644 16),(R Z5780 u124 124),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2516 113),(R (R (R Z7773 u30 30) u94 94) u95 95),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3437⟩,⟨⟨Z1033,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1033,Z1033⟩,⟨Z1879,(R (R Z6585 u30 30) u94 94),Z1879,Z1879⟩,(R u113 Z2714 113),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,Z4928,Z1038,Z1038⟩,⟨Z1884,(R (R Z6594 u30 30) u94 94),Z1884,Z1884⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z189 u72 72),(R (R Z4007 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),Z5249,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2097 u72 72),Z7255,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2890⟩,⟨⟨(R u107 Z551 107),Z4536,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1428 26),(R Z5408 u56 56),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2307 45),(R (R Z7569 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z932 u86 86),(R (R Z4815 u8 8) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1673 u94 94) u95 95),Z5791,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2521 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3472⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u22 Z1108 22),(R Z4998 u56 56),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1944,Z6801,Z1944,Z1944⟩,Z2807⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,Z5271,Z1306,Z1306⟩,⟨Z2179,(R (R Z7414 u30 30) u94 94),Z2179,Z2179⟩,(R u62 (R u26 Z2959 26) 62)⟩,⟨⟨Z607,Z4690,Z607,Z607⟩,⟨Z1466,(R Z5577 u56 56),Z1466,Z1466⟩,⟨(R u109 Z2328 109),(R (R (R Z7652 u30 30) u94 94) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3239⟩,⟨⟨Z983,(R (R (R Z4846 u8 8) u72 72) u124 124),Z983,Z983⟩,⟨Z1768,(R (R Z5863 u56 56) u124 124),Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R (R Z7795 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3569⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z1162,(R Z5026 u124 124),Z1162,Z1162⟩,⟨Z1990,(R (R Z6855 u30 30) u94 94),Z1990,Z1990⟩,Z2830⟩,⟨⟨Z343,(R Z4112 u124 124),Z343,Z343⟩,⟨Z1365,(R (R Z5307 u56 56) u124 124),Z1365,Z1365⟩,⟨(R u107 Z2227 107),(R (R (R Z7453 u30 30) u94 94) u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u109 Z660 109),(R (R Z4743 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1577,Z5693,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7698 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u62 Z3280 62)⟩,⟨⟨Z1000,(R (R (R Z4865 u8 8) u72 72) u124 124),Z1000,Z1000⟩,⟨(R u107 Z1819 107),(R (R Z6313 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2626,Z3620⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨Z1193,Z5197,Z1193,Z1193⟩,⟨Z2050,(R (R Z7141 u30 30) u94 94),Z2050,Z2050⟩,Z2874⟩,⟨⟨(R u26 Z479 26),Z4472,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R Z1408 u95 95),Z5374,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u43 Z2244 43),(R (R Z7513 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3074⟩,⟨⟨(R u16 Z787 16),(R (R Z4779 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1594,(R Z5744 u124 124),Z1594,Z1594⟩,⟨(R u49 Z2505 49),(R Z7746 u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩,⟨⟨Z1022,(R (R Z4884 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1859,(R (R Z6460 u30 30) u94 94),Z1859,Z1859⟩,(R Z2678 u124 124),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1044 22),(R Z4934 u124 124),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1888,(R (R Z6599 u30 30) u94 94),Z1888,Z1888⟩,(R u62 (R u22 Z2754 22) 62)⟩,⟨⟨Z194,(R (R Z4012 u8 8) u72 72),Z194,Z194⟩,⟨(R (R Z1253 u72 72) u86 86),Z5253,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2101 u72 72),(R (R Z7263 u30 30) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2916⟩,⟨⟨(R u107 Z558 107),Z4568,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1433,(R Z5414 u56 56),Z1433,Z1433⟩,⟨(R u109 Z2314 109),(R (R Z7598 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u62 Z3179 62)⟩,⟨⟨Z941,(R (R Z4819 u8 8) u72 72),Z941,Z941⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5803 u56 56),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2525 49),(R (R Z7782 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1150,Z5004,Z1150,Z1150⟩,⟨Z1964,(R (R Z6830 u30 30) u94 94),Z1964,Z1964⟩,(R Z2811 u56 56)⟩,⟨⟨Z300,(R (R (R Z4040 u8 8) u72 72) u124 124),Z300,Z300⟩,⟨(R u26 Z1315 26),(R Z5281 u56 56),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2202,Z7428,Z2202,Z2202⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z614 u80 80),(R Z4698 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1509,(R Z5585 u124 124),Z1509,Z1509⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7656 u30 30) u94 94),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R Z3261 u95 95)⟩,⟨⟨Z988,(R (R Z4851 u8 8) u72 72),Z988,Z988⟩,⟨Z1774,Z5972,Z1774,Z1774⟩,⟨Z2574,(R Z7817 u95 95),Z2574,Z2574⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1166,Z5035,Z1166,Z1166⟩,⟨Z2018,Z6883,Z2018,Z2018⟩,Z2835⟩,⟨⟨(R Z348 u72 72),Z4224,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1378,Z5339,Z1378,Z1378⟩,⟨(R u107 Z2232 107),(R (R Z7457 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1581,(R Z5699 u124 124),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7703 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3300⟩,⟨⟨Z1004,(R (R Z4870 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1837,Z6332,Z1837,Z1837⟩,(R Z2651 u56 56),Z3639⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z3976 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1198 u95 95),(R Z5204 u56 56),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R (R Z2072 u8 8) u56 56),Z7167,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,Z2878⟩,⟨⟨(R u78 Z498 78),Z4492,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1413,(R Z5378 u56 56),Z1413,Z1413⟩,⟨(R u43 Z2248 43),(R (R (R Z7531 u30 30) u94 94) u95 95),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3078⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4785 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1631 16),Z5760,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2509 113),Z7764,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3359⟩,⟨⟨Z1026,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1026,Z1026⟩,⟨Z1867,(R (R (R Z6569 u30 30) u94 94) u95 95),Z1867,Z1867⟩,(R u49 Z2682 49),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1089 u86 86),Z4971,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u45 Z1904 45),(R (R Z6755 u30 30) u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R Z2782 u86 86) u126 126)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4026 u8 8) u72 72),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1267,Z5259,Z1267,Z1267⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7288,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z577 16),(R Z4580 u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1447,Z5537,Z1447,Z1447⟩,⟨(R u109 Z2320 109),(R (R Z7602 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨Z958,(R (R (R Z4823 u8 8) u72 72) u124 124),Z958,Z958⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5828 u56 56),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7787 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,(R Z5008 u56 56),Z1154,Z1154⟩,⟨(R u70 Z1979 70),Z6847,(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2817⟩,⟨⟨(R Z321 u8 8),Z4054,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u26 Z1322 26),(R Z5289 u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2206,Z7434,Z2206,Z2206⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z618,(R Z4720 u56 56),Z618,Z618⟩,⟨(R (R Z1515 u94 94) u95 95),Z5662,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2356 109),(R Z7665 u95 95),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u62 Z3265 62)⟩,⟨⟨Z992,(R (R (R Z4856 u8 8) u72 72) u124 124),Z992,Z992⟩,⟨Z1780,(R (R Z5996 u30 30) u94 94),Z1780,Z1780⟩,(R u49 Z2591 49),Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1177,(R Z5044 u124 124),Z1177,Z1177⟩,⟨Z2035,(R (R Z7098 u30 30) u94 94),Z2035,Z2035⟩,Z2839⟩,⟨⟨Z406,(R Z4240 u56 56),Z406,Z406⟩,⟨Z1385,(R Z5359 u56 56),Z1385,Z1385⟩,⟨(R u107 Z2236 107),(R Z7466 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u16 Z732 16),(R (R Z4770 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1585,Z5711,Z1585,Z1585⟩,⟨Z2456,(R (R Z7734 u30 30) u94 94),Z2456,Z2456⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z1008,(R (R Z4875 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1843,(R (R Z6368 u30 30) u94 94),Z1843,Z1843⟩,Z2660,Z3654⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z3986 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u22 Z1203 22),Z5224,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2078,(R (R Z7218 u30 30) u94 94),Z2078,Z2078⟩,Z2882⟩,⟨⟨Z512,(R Z4500 u56 56),Z512,Z512⟩,⟨(R u26 Z1417 26),(R Z5387 u124 124),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2270 107),(R (R Z7535 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4791 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1635 16),(R Z5770 u56 56),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2513 113),(R (R (R Z7770 u30 30) u94 94) u95 95),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3385⟩,⟨⟨Z1030,(R (R (R Z4895 u8 8) u72 72) u124 124),Z1030,Z1030⟩,⟨Z1875,(R (R Z6580 u30 30) u94 94),Z1875,Z1875⟩,(R u113 Z2708 113),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1094,Z4994,Z1094,Z1094⟩,⟨(R u109 Z1930 109),Z6788,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2786 u86 86) u126 126)⟩,⟨⟨(R u65 Z231 65),(R (R Z4031 u8 8) u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1301 u90 90),(R Z5265 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2175,(R (R Z7402 u30 30) u94 94),Z2175,Z2175⟩,Z2949⟩,⟨⟨Z593,(R Z4636 u56 56),Z593,Z593⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5547 u56 56),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2324 109),Z7632,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3220⟩,⟨⟨Z967,(R (R Z4841 u8 8) u72 72),Z967,Z967⟩,⟨Z1742,(R Z5854 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2551 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3859,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1158,(R Z5018 u124 124),Z1158,Z1158⟩,⟨(R u70 Z1985 70),(R (R Z6851 u30 30) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2821⟩,⟨⟨Z326,(R Z4108 u56 56),Z326,Z326⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5300 u124 124),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u43 Z2222 43),Z7447,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4739 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,Z5675,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7687,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3271⟩,⟨⟨Z996,(R (R Z4861 u8 8) u72 72),Z996,Z996⟩,⟨(R u43 Z1789 43),(R (R Z6198 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2605 113),Z3610⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1184,Z5050,Z1184,Z1184⟩,⟨Z2046,Z7135,Z2046,Z2046⟩,Z2870⟩,⟨⟨Z455,Z4276,Z455,Z455⟩,⟨Z1394,Z5368,Z1394,Z1394⟩,⟨(R u107 Z2240 107),(R (R Z7492 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3065⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z4775 u8 8) u72 72),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1589,Z5738,Z1589,Z1589⟩,⟨(R Z2485 u80 80),(R (R Z7738 u30 30) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3322⟩,⟨⟨Z1018,(R (R (R Z4879 u8 8) u56 56) u72 72),Z1018,Z1018⟩,⟨Z1852,(R (R Z6416 u30 30) u94 94),Z1852,Z1852⟩,Z2673,Z3672⟩⟩,⟨⟨⟨Z181,(R (R Z4002 u8 8) u72 72),Z181,Z181⟩,⟨Z1232,Z5230,Z1232,Z1232⟩,⟨Z2086,(R (R Z7239 u30 30) u94 94),Z2086,Z2086⟩,Z2886⟩,⟨⟨(R u107 Z542 107),Z4516,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1423,(R Z5399 u56 56),Z1423,Z1423⟩,⟨(R u107 Z2277 107),(R Z7544 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u22 Z895 22),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u16 Z1645 16),Z5782,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2517 113),(R (R (R Z7774 u30 30) u94 94) u95 95),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3439⟩,⟨⟨Z1034,(R (R (R Z4902 u8 8) u72 72) u124 124),Z1034,Z1034⟩,⟨Z1880,(R (R Z6586 u30 30) u94 94),Z1880,Z1880⟩,(R u113 Z2718 113),Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27816 ok27816)
