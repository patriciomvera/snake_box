import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s21455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112161125400640) (lf 57349) (lf 57349)) (node (lf 128654337392778) (lf 3490037804) (lf 128654337392778) (lf 128654337392778)) (node (lf 729111) (lf 7674611221371986198536) (lf 729111) (lf 729111)) (node (lf 1720444884563640382) (lf 1153051258388316202) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 92919001391241) (lf 756683905188560912) (lf 92919001391241) (lf 92919001391241)) (node (lf 7010591510958326464662) (lf 1144014369366474806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 1098971775351734284) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 46732801122323) (lf 83571205570584) (lf 46732801122323) (lf 46732801122323)) (node (lf 8412634141899923931268) (lf 122609505796108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960491) (lf 8707610881700160389140) (lf 7449960491) (lf 7449960491)) (lf 3539325)) (node (node (lf 1368227) (lf 900806791724908574) (lf 1368227) (lf 1368227)) (node (lf 12322920481182758551566) (lf 1099000916571226162) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17248952529) (lf 8707745998485074772004) (lf 17248952529) (lf 17248952529)) (lf 1144003926154002462))) (node (node (node (lf 1597579) (lf 1080973874818842696) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 8322023468) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2023575) (lf 8707800026287440527368) (lf 2023575) (lf 2023575)) (node (lf 3211529) (lf 8781713126461723738162) (lf 3211529) (lf 3211529))) (node (node (lf 111062084075659) (lf 927820693310439440) (lf 111062084075659) (lf 111062084075659)) (node (lf 11511025036863824265240) (lf 1144026463994478656) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7047258181) (lf 140750239547404) (lf 7047258181) (lf 7047258181)) (lf 3211601)) (node (node (lf 10268893331) (lf 7527091320773662916632) (lf 10268893331) (lf 10268893331)) (node (lf 99135164195684672269221896) (lf 1044951121959649300) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792233005) (lf 9002839851673342902292) (lf 68726792233005) (lf 68726792233005)) (lf 878301992559493136)) (node (node (lf 125355399856260) (lf 7527091324072197799966) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843434573) (lf 950373883738456132) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724936101521842143284) (lf 1153055656032239652) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 13087244332))) (node (node (node (lf 11074084997) (lf 1080980471888609364) (lf 11074084997) (lf 11074084997)) (node (lf 16308920467) (lf 109955995140142) (lf 16308920467) (lf 16308920467)) (node (lf 1007699) (lf 801722100888010764) (lf 1007699) (lf 1007699)) (node (lf 3178789) (lf 8707800059272789360708) (lf 3178789) (lf 3178789))) (node (node (lf 81605370723245044590043142) (lf 1143993478645547024) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 69823350956087) (lf 7822347340931912024140) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547813) (lf 140753461166092) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 101715094462613) (lf 7600977376260437671960) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663051) (lf 1062965521542905892) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 7674593222366639472676) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 819744752580083736)) (node (node (lf 22542605918217) (lf 8855337962174994251806) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178595529) (lf 140753327775852) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577896633) (lf 8707800042780114944038) (lf 16577896633) (lf 16577896633)) (lf 139648916504622))) (node (node (node (lf 13356032135) (lf 7526956208386795044880) (lf 13356032135) (lf 13356032135)) (node (lf 34638441930791) (lf 113254932676660) (lf 34638441930791) (lf 34638441930791)) (node (lf 6241820749) (lf 1071946878649925644) (lf 6241820749) (lf 6241820749)) (node (lf 3440941) (lf 1153055660998295662) (lf 3440941) (lf 3440941))) (node (node (lf 44531361898509) (lf 8855148807692109463576) (lf 44531361898509) (lf 44531361898509)) (node (lf 1614019) (lf 1044951121154342920) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 7674611224670521081870) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408241)) (node (node (lf 105014031999119) (lf 756691607138664478) (lf 105014031999119) (lf 105014031999119)) (node (lf 130306155323595) (lf 950373881993625642) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856913489) (lf 7231925407792333471780) (lf 62129856913489) (lf 62129856913489)) (lf 107212987269150)) (node (node (lf 15637749925) (lf 92363272060968) (lf 15637749925) (lf 15637749925)) (node (lf 1728659) (lf 140746615259144) (lf 1728659) (lf 1728659)) (node (lf 2056315) (lf 8560118005998136262698) (lf 2056315) (lf 2056315)) (lf 139648916504628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116559171977280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 4295393324) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827033) (lf 1153014972222357512) (lf 1827033) (lf 1827033)) (node (lf 9445881521099733975230) (lf 7674674294856513683506) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7379382255801213173892) (lf 918813493921415184) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9076653869361651826838) (lf 8855392018564662329398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 1044932977064558604) (lf 1990887) (lf 1990887)) (lf 3178821)) (node (node (lf 10182981059645083369476) (lf 83567179055128) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 5302198343) (lf 129757338238988) (lf 5302198343) (lf 5302198343)) (node (lf 15906726059) (lf 8560054943508725055508) (lf 15906726059) (lf 15906726059)) (lf 3441023)) (node (node (lf 29140078370853) (lf 1144001175226794014) (lf 29140078370853) (lf 29140078370853)) (node (lf 131405666967695) (lf 936849883133509688) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577896691) (lf 8707800041680603316260) (lf 16577896691) (lf 16577896691)) (lf 92369915904040))) (node (node (node (lf 1089541) (lf 927853686511222860) (lf 1089541) (lf 1089541)) (node (lf 1966224) (lf 1144024264971190316) (lf 1966224) (lf 1966224)) (node (lf 5973385289) (lf 8707908112678497615880) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 1153055656971763762) (lf 3178765) (lf 3178765))) (node (node (lf 9887797105876965343236) (lf 1143993478645448720) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416524441) (lf 1080980466318344256) (lf 12416524441) (lf 12416524441)) (node (lf 7315693605) (lf 1098986069003108364) (lf 7315693605) (lf 7315693605)) (lf 3490133)) (node (node (lf 10671546515) (lf 819738703387082776) (lf 10671546515) (lf 10671546515)) (node (lf 114912455614601) (lf 950350791846445092) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057823949) (lf 8707745989688981749780) (lf 132507057823949) (lf 132507057823949)) (lf 89619862355984)) (node (node (lf 88859811084653856798556166) (lf 819742001921966110) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465169) (lf 140751649931332) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 8707628905994274553894) (lf 2023543) (lf 2023543)) (lf 13086654510))) (node (node (node (lf 13221798021) (lf 131954482577520) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864371) (lf 8322023470) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810635) (lf 1062930883167813644) (lf 1810635) (lf 1810635)) (node (lf 3309861) (lf 1153051260133146692) (lf 3309861) (lf 3309861))) (node (node (lf 113809185431687) (lf 954842294161932304) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638307647519) (lf 9371900864724097204300) (lf 34638307647519) (lf 34638307647519)) (node (lf 7449927719) (lf 6125057700878335901710) (lf 7449927719) (lf 7449927719)) (lf 3178857)) (node (node (lf 119309428007061) (lf 927825094444171288) (lf 119309428007061) (lf 119309428007061)) (node (lf 13758980235) (lf 1098994318561935396) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735759) (lf 1153012775078117412) (lf 140203907735759) (lf 140203907735759)) (lf 900827138058944536)) (node (node (lf 57727112241161) (lf 8855355976573503766558) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724066449) (lf 140753864745076) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248985305) (lf 8781713119864653971494) (lf 17248985305) (lf 17248985305)) (lf 10939269172))) (node (node (node (lf 79791760533807327459983364) (lf 9371630615761105649680) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 93696104730989123407757334) (lf 139646432968756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810645) (lf 828753594659684364) (lf 1810645) (lf 1810645)) (lf 3195187)) (node (node (lf 5435957261) (lf 756688303771942936) (lf 5435957261) (lf 5435957261)) (node (lf 46734412161093) (lf 116008409006092) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145191) (lf 8781587005880947834894) (lf 16175145191) (lf 16175145191)) (lf 3178869)) (node (node (lf 999903581552427150) (lf 819741997224263710) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 130306960629957) (lf 1062972119015325738) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657386792527921232) (lf 8781451909986754379812) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 819744752982736926)) (node (node (lf 12416524425) (lf 92367298609192) (lf 12416524425) (lf 12416524425)) (node (lf 102762089264516544363790356) (lf 1153002877594271752) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089211) (lf 8707718980185845383210) (lf 2089211) (lf 2089211)) (lf 900819991971561526)))) (node (node (node (node (lf 1335429) (lf 10939760704) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 918834384642424876) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728711) (lf 7674674271766769500168) (lf 1728711) (lf 1728711)) (node (lf 3187075) (lf 9002866889763781591090) (lf 3187075) (lf 3187075))) (node (node (lf 7379454317793767399556) (lf 819734300642885648) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339772813353) (lf 954873077803057216) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925315) (lf 140749434142732) (lf 1925315) (lf 1925315)) (lf 3342661)) (node (node (lf 14295441557) (lf 83567179104280) (lf 14295441557) (lf 14295441557)) (node (lf 15503843527) (lf 950349690858405902) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 6789203541226405904404) (lf 16846250155) (lf 16846250155)) (lf 734170311808974864)) (node (node (lf 88255274414894044227608610) (lf 918821190502875166) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8781650092566125297862) (lf 1062965522885083192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 8707908128071660404772) (lf 16846315699) (lf 16846315699)) (lf 100066497314860))) (node (node (node (lf 4630585349) (lf 112163273277516) (lf 4630585349) (lf 4630585349)) (node (lf 30240126951443) (lf 113258019799084) (lf 30240126951443) (lf 30240126951443)) (node (lf 14564368585) (lf 9003074032256896827400) (lf 14564368585) (lf 14564368585)) (node (lf 3326221) (lf 8707908139066776682552) (lf 3326221) (lf 3326221))) (node (node (lf 1171471) (lf 8855256889685120040976) (lf 1171471) (lf 1171471)) (node (lf 2056383) (lf 139646433460288) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 1098992666072973324) (lf 15906709733) (lf 15906709733)) (lf 3473751)) (node (node (lf 12282159239) (lf 954846689523925016) (lf 12282159239) (lf 12282159239)) (node (lf 119310502109321) (lf 950357388916310052) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957302051020) (lf 1153049057888632852) (lf 131957302051020) (lf 131957302051020)) (lf 734173610880778264)) (node (node (lf 127005875314855) (lf 927828389891932190) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843418129) (lf 1071972723750453328) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023655) (lf 1153019372282200102) (lf 2023655) (lf 2023655)) (lf 13086752814))) (node (node (node (lf 9597689991) (lf 139651063988348) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 113258019799086) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056415) (lf 765702099425329164) (lf 2056415) (lf 2056415)) (node (lf 3227943) (lf 8781713142954398154832) (lf 3227943) (lf 3227943))) (node (node (lf 711647915559436422) (lf 711652306961285144) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12819292319) (lf 1004392885984198664) (lf 12819292319) (lf 12819292319)) (node (lf 16040911047) (lf 8707601871202370748430) (lf 16040911047) (lf 16040911047)) (lf 3342697)) (node (node (lf 7969822186296669536392) (lf 9372026936926361485336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1679437) (lf 950352991003951142) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374758) (lf 7674611236765148987428) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 954852741401444376)) (node (node (lf 57728185999369) (lf 8855364983772758523934) (lf 57728185999369) (lf 57728185999369)) (node (lf 941365585509941392) (lf 801715503818178568) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248886969) (lf 1153055656166457382) (lf 17248886969) (lf 17248886969)) (lf 113260637044788))) (node (node (node (lf 79791760605869320014209028) (lf 711647910256951312) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 135802102669491) (lf 116556554731572) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826975) (lf 140748628738060) (lf 1826975) (lf 1826975)) (lf 3359031)) (node (node (lf 14026940559) (lf 7822176175558769311768) (lf 14026940559) (lf 14026940559)) (node (lf 117111747322053) (lf 122606955347980) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789388489) (lf 6567779561946705330196) (lf 132506789388489) (lf 132506789388489)) (lf 3187075)) (node (node (lf 204817) (lf 927828389891768350) (lf 204817) (lf 204817)) (node (lf 1062970472298815690) (lf 140752455024682) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17248952559) (lf 7674674287159932289060) (lf 17248952559) (lf 17248952559)) (lf 900827138461597726)) (node (node (lf 1400875) (lf 9371765736944066543656) (lf 1400875) (lf 1400875)) (node (lf 134704470204565) (lf 7674584199774221926408) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065756268) (lf 1153029268155433002) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 954863187500105782)))) (node (node (node (node (lf 1335431) (lf 918844286085726280) (lf 1335431) (lf 1335431)) (node (lf 34637770711055) (lf 112155286831148) (lf 34637770711055) (lf 34637770711055)) (node (lf 2023647) (lf 7674728314962298044424) (lf 2023647) (lf 2023647)) (node (lf 3285391) (lf 9002947954557074407474) (lf 3285391) (lf 3285391))) (node (node (lf 2885804043) (lf 819734300642934800) (lf 2885804043) (lf 2885804043)) (node (lf 31339772715033) (lf 927853678659469376) (lf 31339772715033) (lf 31339772715033)) (node (lf 8929278100447367282850) (lf 1062950674377408524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490125)) (node (node (lf 1237015) (lf 83571205636120) (lf 1237015) (lf 1237015)) (node (lf 57729796874309) (lf 950352989795991572) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 9002812830075578630164) (lf 68726792478765) (lf 68726792478765)) (lf 107212047761424)) (node (node (lf 92370051022980) (lf 86869740519454) (lf 92370051022980) (lf 92370051022980)) (node (lf 8781650092016033906830) (lf 140751649833016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 64329148440629) (lf 8781713118765142343716) (lf 64329148440629) (lf 64329148440629)) (lf 116559171977260))) (node (node (node (lf 2483200005) (lf 113260637421646) (lf 2483200005) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 109955995041838) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564270233) (lf 1062927584632881164) (lf 14564270233) (lf 14564270233)) (node (lf 3178773) (lf 1153055657374416952) (lf 3178773) (lf 3178773))) (node (node (lf 43433863667727) (lf 927820693310537744) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451705614506) (lf 918844283468480584) (lf 137451705614506) (lf 137451705614506)) (node (lf 16443613413) (lf 1071986461069115404) (lf 16443613413) (lf 16443613413)) (lf 3440993)) (node (node (lf 31337759285257) (lf 7527172385566955733016) (lf 31337759285257) (lf 31337759285257)) (node (lf 8560226109437932765320) (lf 1004407181514620964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574799) (lf 1153055654958497812) (lf 69826572574799) (lf 69826572574799)) (lf 89620398587928)) (node (node (lf 8486322021408760414342) (lf 1144001175226941470) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 101553901283135817486237712) (lf 140753059438696) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114783975) (lf 1153022670817132582) (lf 17114783975) (lf 17114783975)) (lf 131952334995502))) (node (node (node (lf 10134610055) (lf 684626311687372816) (lf 10134610055) (lf 10134610055)) (node (lf 11363716797751741530132) (lf 1080963973643681844) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1126021967398977738) (lf 882795691481792524) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3195179) (lf 1153051262549065832) (lf 3195179) (lf 3195179))) (node (node (lf 927828394254614662) (lf 711652308303462424) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 139650796011678) (lf 950360685572194312) (lf 139650796011678) (lf 139650796011678)) (node (lf 1908841) (lf 7674593210272011567118) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 1802388) (lf 756691602306826270) (lf 1802388) (lf 1802388)) (node (lf 59928551661581) (lf 950357389318963242) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983758) (lf 9002776810074652622884) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1144021517937393688)) (node (node (lf 15637749927) (lf 954849990743326750) (lf 15637749927) (lf 15637749927)) (node (lf 696403) (lf 1044909887320064008) (lf 696403) (lf 696403)) (node (lf 1153056760913395896) (lf 9002812842170206535722) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 131952334995508))) (node (node (node (lf 110511187370119) (lf 7822131135164449013776) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802102669479) (lf 927841584031465526) (lf 135802102669479) (lf 135802102669479)) (node (lf 942183) (lf 936842186350477324) (lf 942183) (lf 942183)) (lf 3277113)) (node (node (lf 12013707411) (lf 900803493190008856) (lf 12013707411) (lf 12013707411)) (node (lf 125908377247941) (lf 116011227922444) (lf 125908377247941) (lf 125908377247941)) (node (lf 8855486620552901755048) (lf 7674584206371291693076) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3416479)) (node (node (lf 319523) (lf 1144001175226777630) (lf 319523) (lf 319523)) (node (lf 61028331806791) (lf 1044951123972915250) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248952557) (lf 1153022670682914852) (lf 17248952557) (lf 17248952557)) (lf 1080953531370700830)) (node (node (lf 10994736874783114616866) (lf 1080956277062369320) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 9002984002601856041108) (lf 7674593206973476683784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 9003056036550084984874) (lf 2089087) (lf 2089087)) (lf 1144014371850010678))))) (node (node (node (node (node (lf 90119) (lf 112163272884288) (lf 90119) (lf 90119)) (node (lf 24741897609229) (lf 100059182383148) (lf 24741897609229) (lf 24741897609229)) (node (lf 974919) (lf 8560054936911655288840) (lf 974919) (lf 974919)) (node (lf 141304358953151) (lf 1153052357899960362) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 110511187435657) (lf 756683905725431824) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653869361651925158) (lf 7527172402059630149686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 140748897206284) (lf 1876163) (lf 1876163)) (lf 3506497)) (node (node (lf 46732801155093) (lf 1143997876691894296) (lf 46732801155093) (lf 46732801155093)) (node (lf 8412670170696942895236) (lf 127557509644300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 6567806583544469602324) (lf 16040960235) (lf 16040960235)) (lf 3359103)) (node (node (lf 1400995) (lf 918821190502826014) (lf 1400995) (lf 1400995)) (node (lf 12322920481182758518798) (lf 140751649783858) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9445818464107210014928) (lf 9002893903664964468772) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 1144021518340046878))) (node (node (node (lf 1335443) (lf 109964250021960) (lf 1335443) (lf 1335443)) (node (lf 16174620817) (lf 139646432968748) (lf 16174620817) (lf 16174620817)) (node (lf 9076798002143725928598) (lf 8781587002582412951560) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227913) (lf 9003074055346641010738) (lf 3227913) (lf 3227913))) (node (node (lf 42332338626571) (lf 954842291477315600) (lf 42332338626571) (lf 42332338626571)) (node (lf 101717107875993) (lf 954876376337989696) (lf 101717107875993) (lf 101717107875993)) (node (lf 7047258149) (lf 936856480001851404) (lf 7047258149) (lf 7047258149)) (lf 3375445)) (node (node (lf 10671562903) (lf 7600878297068635340824) (lf 10671562903) (lf 10671562903)) (node (lf 99135754527527676485877768) (lf 1062965520469164052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 110016382146554406048989228) (lf 1153022669609173012) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 89619861864464)) (node (node (lf 1368103) (lf 7600878300367170224158) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 1044951125180874820) (lf 5436465225) (lf 5436465225)) (node (lf 16443662549) (lf 6789167522324991524902) (lf 16443662549) (lf 16443662549)) (lf 139648916504620))) (node (node (node (lf 13221568645) (lf 1144030864524427348) (lf 13221568645) (lf 13221568645)) (node (lf 1089971177395601554) (lf 112155286831150) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1007691) (lf 828743699054886924) (lf 1007691) (lf 1007691)) (node (lf 3195173) (lf 8707908145663846449220) (lf 3195173) (lf 3195173))) (node (node (lf 87420906365067) (lf 900799098633388048) (lf 87420906365067) (lf 87420906365067)) (node (lf 35738356146207) (lf 8855365009061525962828) (lf 35738356146207) (lf 35738356146207)) (node (lf 15369543845) (lf 140753863868428) (lf 15369543845) (lf 15369543845)) (lf 3162467)) (node (node (lf 101715094462601) (lf 7822338305145354944536) (lf 101715094462601) (lf 101715094462601)) (node (lf 5302231115) (lf 1062972118612672548) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735787) (lf 8707610890496253411364) (lf 140203907735787) (lf 140203907735787)) (lf 878301993096364056)) (node (node (lf 57727112241189) (lf 900806795214782494) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858284177) (lf 140753327874156) (lf 114912858284177) (lf 114912858284177)) (node (lf 17249001705) (lf 1153035864956862502) (lf 17249001705) (lf 17249001705)) (lf 139651063988270))) (node (node (node (lf 1122313) (lf 7822104113566684741648) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 116553870213172) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369941) (lf 1098968476816801804) (lf 8389369941) (lf 8389369941)) (lf 3457325)) (node (node (lf 1140973577) (lf 711652312329994264) (lf 1140973577) (lf 1140973577)) (node (lf 1630403) (lf 1044957718224109576) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 8707628892800135020558) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457393)) (node (node (lf 122056462221454) (lf 9371702681051725103134) (lf 122056462221454) (lf 122056462221454)) (node (lf 130305886871749) (lf 1044951123436044330) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695761) (lf 7674647265562168016932) (lf 62129722695761) (lf 62129722695761)) (lf 89620801241118)) (node (node (lf 101716168319113) (lf 92362466770984) (lf 101716168319113) (lf 101716168319113)) (node (lf 1744981) (lf 7674485120582419595272) (lf 1744981) (lf 1744981)) (node (lf 8523849851) (lf 8707691958588081111082) (lf 8523849851) (lf 8523849851)) (lf 139651063988276)))) (node (node (node (node (lf 1106053) (lf 116561319460928) (lf 1106053) (lf 1106053)) (node (lf 1351139264859291684) (lf 112155286732844) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1777863) (lf 7674647250169005228040) (lf 1777863) (lf 1777863)) (node (lf 9408965512754617893054) (lf 8707691962986127622194) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7379454313395251101828) (lf 79173159059472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 9076653868811560468630) (lf 1080963974449463350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 1062947375842476044) (lf 1892547) (lf 1892547)) (lf 3195205)) (node (node (lf 10268876947) (lf 1080947480969199640) (lf 10268876947) (lf 10268876947)) (node (lf 13893181639) (lf 134154579509260) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 8707628896098669903892) (lf 16846282987) (lf 16846282987)) (lf 3473791)) (node (node (lf 29140078338053) (lf 819741997224329246) (lf 29140078338053) (lf 29140078338053)) (node (lf 113813078204559) (lf 950373882933149752) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 8781587017975575740452) (lf 16846332147) (lf 16846332147)) (lf 92369916002344))) (node (node (node (lf 872488965) (lf 954875282128011340) (lf 872488965) (lf 872488965)) (node (lf 16107503760) (lf 112158508154924) (lf 16107503760) (lf 16107503760)) (node (lf 5973385241) (lf 8781695088973470040072) (lf 5973385241) (lf 5973385241)) (node (lf 3195149) (lf 1153025970560024632) (lf 3195149) (lf 3195149))) (node (node (lf 81000834017446539126980612) (lf 819734301314039824) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717040758936) (lf 116556554731584) (lf 101717040758936) (lf 101717040758936)) (node (lf 7852564549) (lf 140750642249740) (lf 7852564549) (lf 7852564549)) (lf 3539285)) (node (node (lf 12282159251) (lf 9371765728147973521432) (lf 12282159251) (lf 12282159251)) (node (lf 128107132035269) (lf 1004393987374891044) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080994218402152652) (lf 1153029266679037972) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 107212048400400)) (node (node (lf 88859811120682653817520134) (lf 9371765731446508404766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436448841) (lf 140752455237700) (lf 5436448841) (lf 5436448841)) (node (lf 8523800631) (lf 8781415882289246978086) (lf 8523800631) (lf 8523800631)) (lf 100066497314862))) (node (node (node (lf 1006706695) (lf 1144046257687216240) (lf 1006706695) (lf 1006706695)) (node (lf 29140480991253) (lf 1144024264971190318) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056413) (lf 1098959680723648524) (lf 2056413) (lf 2056413)) (node (lf 3326245) (lf 8707908152260916215888) (lf 3326245) (lf 3326245))) (node (node (lf 113810124972175) (lf 9371900831738748370960) (lf 113810124972175) (lf 113810124972175)) (node (lf 69823216672815) (lf 116007603634184) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040927463) (lf 6272631653468280750094) (lf 16040927463) (lf 16040927463)) (lf 3211625)) (node (node (lf 828746454143238280) (lf 9371873814539030609944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15772278987) (lf 1099000915631702052) (lf 15772278987) (lf 15772278987)) (node (lf 140203773485263) (lf 6567806592340562624548) (lf 140203773485263) (lf 140203773485263)) (lf 918841536568459288)) (node (node (lf 31338833158153) (lf 918821193724297246) (lf 31338833158153) (lf 31338833158153)) (node (lf 132505178579089) (lf 666607512983797768) (lf 132505178579089) (lf 132505178579089)) (node (lf 17248985273) (lf 9003074048749571244070) (lf 17248985273) (lf 17248985273)) (lf 13086752820))) (node (node (node (lf 79791760605864921497911300) (lf 711647908914774032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091763) (lf 918844280247222324) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810637) (lf 936839987327189004) (lf 1810637) (lf 1810637)) (lf 3424565)) (node (node (lf 5435957257) (lf 6715371531134182948888) (lf 5435957257) (lf 5435957257)) (node (lf 97926681079912863791333380) (lf 116009482878988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404873) (lf 8781713106670514438158) (lf 132506789404873) (lf 132506789404873)) (lf 3195253)) (node (node (lf 253977) (lf 86865713922078) (lf 253977) (lf 253977)) (node (lf 8707854109071898132676) (lf 1071972721200316458) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107241) (lf 9002812838871671652388) (lf 132507192107241) (lf 132507192107241)) (lf 878301993499017246)) (node (node (lf 15637881001) (lf 1144006672784932904) (lf 15637881001) (lf 15637881001)) (node (lf 102762974726248130400632852) (lf 6272631650169745866760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056435) (lf 7674728333653995716650) (lf 2056435) (lf 2056435)) (lf 918841538581725238)))) (node (node (node (node (lf 1597573) (lf 13087244352) (lf 1597573) (lf 1597573)) (node (lf 34637770743823) (lf 927841584031383596) (lf 34637770743823) (lf 34637770743823)) (node (lf 2023635) (lf 8707691939896383438856) (lf 2023635) (lf 2023635)) (node (lf 3195139) (lf 1153025970157371442) (lf 3195139) (lf 3195139))) (node (node (lf 1138699) (lf 79169132544016) (lf 1138699) (lf 1138699)) (node (lf 31339772813337) (lf 1080973869248479296) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925283) (lf 855785088431357964) (lf 1925283) (lf 1925283)) (lf 3408201)) (node (node (lf 117108257235077) (lf 918817891967991832) (lf 117108257235077) (lf 117108257235077)) (node (lf 13893165191) (lf 1004392886386851854) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 7010564470111323176980) (lf 15772246187) (lf 15772246187)) (lf 878285499884830736)) (node (node (lf 88255274378863047984037892) (lf 927828389891833886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8191291231262545068174) (lf 1062972119954849848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 8781695104366632828964) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939269164))) (node (node (node (lf 1409392645) (lf 1144026466477916236) (lf 1409392645) (lf 1409392645)) (node (lf 63225610018867) (lf 139646433460268) (lf 63225610018867) (lf 63225610018867)) (node (lf 1777877) (lf 1153051256106614792) (lf 1777877) (lf 1777877)) (node (lf 3244303) (lf 1153049060304551992) (lf 3244303) (lf 3244303))) (node (node (lf 25840603766799) (lf 819734305340571664) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466539) (lf 7600977402648716738632) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 1062977062656868364) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 1253401) (lf 1080947480969347096) (lf 1253401) (lf 1253401)) (node (lf 128106595131529) (lf 1004400584444756004) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233612) (lf 8781713109969049321492) (lf 130307833233612) (lf 130307833233612)) (lf 878288798956634136)) (node (node (lf 819747502366670982) (lf 954849988058808350) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7583965257) (lf 140751650029648) (lf 7583965257) (lf 7583965257)) (node (lf 2023607) (lf 7674674288259443916838) (lf 2023607) (lf 2023607)) (lf 109964249595950))) (node (node (node (lf 10134560903) (lf 5829855753602429288464) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 100059853537332) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728715) (lf 801730896981164044) (lf 1728715) (lf 1728715)) (node (lf 3309863) (lf 1153051260938453072) (lf 3309863) (lf 3309863))) (node (node (lf 927820697673220230) (lf 711652307095502872) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 17114325175) (lf 1004393985495842824) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 9002749776382260445198) (lf 16040911015) (lf 16040911015)) (lf 3178861)) (node (node (lf 972878684850667656) (lf 1143997876692549656) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 59928820162629) (lf 950373881725190182) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796814) (lf 8560054952304818077732) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1080971123154092056)) (node (node (lf 11342766245) (lf 927828392979054622) (lf 11342766245) (lf 11342766245)) (node (lf 1080978823360118928) (lf 828737101985054728) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17248755897) (lf 6789203553321033809962) (lf 17248755897) (lf 17248755897)) (lf 113262784528436))) (node (node (node (lf 84122371432583) (lf 7379409277394614468624) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015777091751) (lf 139646433460276) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520221225040) (lf 801734195516096524) (lf 193520221225040) (lf 193520221225040)) (lf 3424567)) (node (node (lf 14026940553) (lf 83566373732376) (lf 14026940553) (lf 14026940553)) (node (lf 125907840344261) (lf 116010422517772) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145161) (lf 6789140490831622602772) (lf 16175145161) (lf 16175145161)) (lf 3219847)) (node (node (lf 532505) (lf 954849988058644510) (lf 532505) (lf 532505)) (node (lf 1062970472097464516) (lf 950360688390766642) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194321) (lf 8707691955289546227748) (lf 16175194321) (lf 16175194321)) (lf 918841536971112478)) (node (node (lf 25841543503883) (lf 918826688061112360) (lf 25841543503883) (lf 25841543503883)) (node (lf 9003002018649834406084) (lf 8707601867903835865096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436586065756252) (lf 8560226092389193351210) (lf 1711436586065756252) (lf 1711436586065756252)) (lf 1080963977066709046)))) (node (node (node (node (lf 1597575) (lf 918844288233209928) (lf 1597575) (lf 1597575)) (node (lf 61027123585063) (lf 113254932676652) (lf 61027123585063) (lf 61027123585063)) (node (lf 1826967) (lf 8707745983091911983112) (lf 1826967) (lf 1826967)) (node (lf 3293443) (lf 1153035865762168882) (lf 3293443) (lf 3293443))) (node (node (lf 11476787339) (lf 79169132593168) (lf 11476787339) (lf 11476787339)) (node (lf 35737953542185) (lf 954875276826345536) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876069) (lf 1098979471933243404) (lf 1876069) (lf 1876069)) (lf 3359055)) (node (node (lf 2080579607) (lf 1143997876691959832) (lf 2080579607) (lf 2080579607)) (node (lf 44535120437257) (lf 950360686377500692) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 1153019371074240532) (lf 68727060930637) (lf 68727060930637)) (lf 89619861766160)) (node (node (lf 125355601207458) (lf 1144001175226843166) (lf 125355601207458) (lf 125355601207458)) (node (lf 1712209) (lf 140752455139384) (lf 1712209) (lf 1712209)) (node (lf 68727329300565) (lf 9003074047650059616292) (lf 68727329300565) (lf 68727329300565)) (lf 116561319460908))) (node (node (node (lf 4630683653) (lf 113262784905294) (lf 4630683653) (lf 4630683653)) (node (lf 11289920813158002606098) (lf 112155286732846) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777817) (lf 738671705165299724) (lf 1777817) (lf 1777817)) (node (lf 3195157) (lf 7674728344649111994430) (lf 3195157) (lf 3195157))) (node (node (lf 81604190059559036492267526) (lf 954842291477413904) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1564735) (lf 9371864833728054919240) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1099008059235991564) (lf 15906676933) (lf 15906676933)) (lf 3473761)) (node (node (lf 3825410057) (lf 7600959361861928157208) (lf 3825410057) (lf 3825410057)) (node (lf 8560262138234951729288) (lf 950373881590972452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574767) (lf 6272640672762163413028) (lf 69826572574767) (lf 69826572574767)) (lf 107212584632344)) (node (node (lf 1035927981061849222) (lf 7527172388865490616350) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912858317001) (lf 1071986467847127148) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783927) (lf 7674728331454972461094) (lf 17114783927) (lf 17114783927)) (lf 131954482479150))) (node (node (node (lf 11208351879) (lf 6715299469142098378768) (lf 11208351879) (lf 11208351879)) (node (lf 11363716797751741415444) (lf 100063880069172) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 761941) (lf 936838887815544844) (lf 761941) (lf 761941)) (node (lf 3244331) (lf 1153055660595642472) (lf 3244331) (lf 3244331))) (node (node (lf 1187857) (lf 7379409281792660979736) (lf 1187857) (lf 1187857)) (node (lf 4362592313) (lf 950367282642059272) (lf 4362592313) (lf 4362592313)) (node (lf 62129453998121) (lf 8707610878401625505806) (lf 62129453998121) (lf 62129453998121)) (lf 3309935)) (node (node (lf 1302559) (lf 6715371534432717832222) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114947140) (lf 950360687853895722) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 1153014974101405732) (lf 1974385) (lf 1974385)) (lf 756694358199435294)) (node (node (lf 101716168335497) (lf 9371900839435329765406) (lf 101716168335497) (lf 101716168335497)) (node (lf 1745107) (lf 1062924286097981448) (lf 1745107) (lf 1745107)) (node (lf 1108019664322756792) (lf 1153019372550635562) (lf 1108019664322756792) (lf 1108019664322756792)) (lf 131954482479156))) (node (node (node (lf 84122371432581) (lf 8855148803294062952464) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617327796375) (lf 954863182198341686) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 1044928579017981964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 12013723795) (lf 918817891967926296) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289221) (lf 122608297689100) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 8707601874500905631764) (lf 1925227) (lf 1925227)) (lf 3441021)) (node (node (lf 352291) (lf 86864908632094) (lf 352291) (lf 352291)) (node (lf 61028331806735) (lf 1062965522482430002) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177937) (lf 8707718976887310499876) (lf 16175177937) (lf 16175177937)) (lf 1080971123556745246)) (node (node (lf 90068884478223274941366282) (lf 92367298756648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002017000365523092) (lf 8781397851398063046664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884832141422) (lf 1153049059365027882) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 1144021519950659638))))) (node (node (node (node (node (lf 155655) (lf 113260637044800) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 4295344172) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104419557378146326) (lf 8707628889501600137224) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141304358887615) (lf 1153055656434892842) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 110512261177481) (lf 819734300642869264) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653869361651925142) (lf 8855337975369133785142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876131) (lf 828760191729549324) (lf 1876131) (lf 1876131)) (lf 3522881)) (node (node (lf 10182836929063844724740) (lf 83566373748760) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8412670172895966150788) (lf 127558314950668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846266603) (lf 6789167512429386874900) (lf 16846266603) (lf 16846266603)) (lf 3383707)) (node (node (lf 1466531) (lf 954849988058660894) (lf 1466531) (lf 1466531)) (node (lf 12322920480632667160590) (lf 140752455090226) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1990771) (lf 1153029267752779812) (lf 1990771) (lf 1990771)) (lf 92369915838504))) (node (node (node (lf 1597587) (lf 1144024267454660680) (lf 1597587) (lf 1597587)) (node (lf 1376400) (lf 918844280247222316) (lf 1376400) (lf 1376400)) (node (lf 1777753) (lf 9002947931467330224136) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 1153051258925187122) (lf 3293449) (lf 3293449))) (node (node (lf 42334217707533) (lf 1080943082922737680) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639145) (lf 1080977167783411776) (lf 12416639145) (lf 12416639145)) (node (lf 7852630117) (lf 1044942872669356044) (lf 7852630117) (lf 7852630117)) (lf 3391829)) (node (node (lf 10268893319) (lf 7822239225953552613400) (lf 10268893319) (lf 10268893319)) (node (lf 128106595147973) (lf 140751649538068) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824868412175078228012) (lf 9002866873271107174420) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 107212047908880)) (node (node (lf 30239724216359) (lf 7822239229252087496734) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843434569) (lf 1044957722250641476) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443547861) (lf 7231889380094826070054) (lf 16443547861) (lf 16443547861)) (lf 139651063988268))) (node (node (node (lf 11074183301) (lf 1144030866671910996) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579237) (lf 113254932676654) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827037) (lf 882786895388639244) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 8781713136357328388164) (lf 3227941) (lf 3227941))) (node (node (lf 113809185431691) (lf 918813497142902800) (lf 113809185431691) (lf 113809185431691)) (node (lf 69823350956079) (lf 8855392030659290234956) (lf 69823350956079) (lf 69823350956079)) (node (lf 7449944167) (lf 6051198666989325418510) (lf 7449944167) (lf 7449944167)) (lf 3195235)) (node (node (lf 101715094446217) (lf 918817895189413912) (lf 101715094446217) (lf 101715094446217)) (node (lf 13893214411) (lf 1071972720797663268) (lf 13893214411) (lf 13893214411)) (node (lf 132507192090831) (lf 8781397866791225835556) (lf 132507192090831) (lf 132507192090831)) (lf 89620398735384)) (node (node (lf 31338833174537) (lf 9371846796239801221150) (lf 31338833174537) (lf 31338833174537)) (node (lf 132505178595473) (lf 140753461993582) (lf 132505178595473) (lf 132505178595473)) (node (lf 17249001657) (lf 8707908129171172032550) (lf 17249001657) (lf 17249001657)) (lf 100066497314868))) (node (node (node (lf 40134926082057) (lf 8855121781696298680336) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258023) (lf 131948912050228) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369933) (lf 140748494503948) (lf 8389369933) (lf 8389369933)) (lf 3457327)) (node (node (lf 1140957193) (lf 756688303235072024) (lf 1140957193) (lf 1140957193)) (node (lf 1663171) (lf 140751649439752) (lf 1663171) (lf 1663171)) (node (lf 13282160193960348811304) (lf 8781451897892126474254) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3482023)) (node (node (lf 122058542669974) (lf 86864505962526) (lf 122058542669974) (lf 122058542669974)) (node (lf 130306155323589) (lf 1044957720505810986) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662171728) (lf 8560090981101837107236) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 107212987285534)) (node (node (lf 128105521160357) (lf 819747494782418984) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327135043605) (lf 7674512142180183867400) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816755) (lf 9002839863767970807850) (lf 17114816755) (lf 17114816755)) (lf 100066497396790)))) (node (node (node (node (lf 1138821) (lf 131952334995520) (lf 1138821) (lf 1138821)) (node (lf 34637770743847) (lf 116553870114860) (lf 34637770743847) (lf 34637770743847)) (node (lf 2023641) (lf 8707664918298619166728) (lf 2023641) (lf 2023641)) (node (lf 17249067249) (lf 9002839868166017318962) (lf 17249067249) (lf 17249067249))) (node (node (lf 7379454317793297612932) (lf 1143993478645383184) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515577) (lf 918844280247222336) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 1071954575231434764) (lf 1892515) (lf 1892515)) (lf 3227973)) (node (node (lf 14295408787) (lf 83571205586968) (lf 14295408787) (lf 14295408787)) (node (lf 15503794375) (lf 17181597708) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 9002776801278559600660) (lf 16040943819) (lf 16040943819)) (lf 3506559)) (node (node (lf 55528894341157) (lf 86865713987614) (lf 55528894341157) (lf 55528894341157)) (node (lf 131405532717199) (lf 1004417078461595704) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 9002947946860493013028) (lf 16443662515) (lf 16443662515)) (lf 1144006675268616232))) (node (node (node (lf 1409359877) (lf 954875284275494988) (lf 1409359877) (lf 1409359877)) (node (lf 16107503760) (lf 1144026463994478636) (lf 16107503760) (lf 16107503760)) (node (lf 729161) (lf 1153049057083326472) (lf 729161) (lf 729161)) (node (lf 3244301) (lf 8707746009480191049784) (lf 3244301) (lf 3244301))) (node (node (lf 9887797121270128132100) (lf 7600878292670588829712) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564851) (lf 1144030862041055296) (lf 1564851) (lf 1564851)) (node (lf 7852564517) (lf 1044949469739221004) (lf 7852564517) (lf 7852564517)) (lf 3359063)) (node (node (lf 10671546503) (lf 900803493190172696) (lf 10671546503) (lf 10671546503)) (node (lf 114912455598217) (lf 950352990869733412) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957302051044) (lf 9002947938064399990804) (lf 131957302051044) (lf 131957302051044)) (lf 1144003925214478352)) (node (node (lf 88859811120685952352403462) (lf 900806791725056030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7583965261) (lf 1044951125986181200) (lf 7583965261) (lf 7583965261)) (node (lf 2023667) (lf 1153014974235623462) (lf 2023667) (lf 2023667)) (lf 107214597963822))) (node (node (node (lf 2617319431) (lf 1144046259834699888) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 927853678659469358) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827027) (lf 140747420631052) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 9003056057440805912656) (lf 3162407) (lf 3162407))) (node (node (lf 113810124955787) (lf 1080943083728535568) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823216672799) (lf 950340894362599432) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257831) (lf 6567779558648170446862) (lf 15638257831) (lf 15638257831)) (lf 3260777)) (node (node (lf 972861642219094152) (lf 9371900836136794882072) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893197963) (lf 140751649669156) (lf 13893197963) (lf 13893197963)) (node (lf 140203773452495) (lf 6789167521225479897124) (lf 140203773452495) (lf 140203773452495)) (lf 927831143637172248)) (node (node (lf 57728185999397) (lf 9371864810638310735902) (lf 57728185999397) (lf 57728185999397)) (node (lf 132505178546321) (lf 738665108095467528) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443580601) (lf 1153051258119880742) (lf 16443580601) (lf 16443580601)) (lf 109962102112308))) (node (node (node (lf 79791760605869319544422404) (lf 711647909451644944) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107957927) (lf 112158508154932) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 1062940778772611084) (lf 1827023) (lf 1827023)) (lf 3506485)) (node (node (lf 9731956873) (lf 756688304577249304) (lf 9731956873) (lf 9731956873)) (node (lf 97926681115941660810297348) (lf 122606552645644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257833) (lf 6125057704176870785044) (lf 15638257833) (lf 15638257833)) (lf 3252619)) (node (node (lf 253969) (lf 900806791724892190) (lf 253969) (lf 253969)) (node (lf 990906280989769924) (lf 1098994318964588586) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175194349) (lf 1153019372147982372) (lf 16175194349) (lf 16175194349)) (lf 89620801388574)) (node (node (lf 15637749897) (lf 92363272126504) (lf 15637749897) (lf 15637749897)) (node (lf 119311307415701) (lf 6567779555349635563528) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 8707746001783609655338) (lf 2056427) (lf 2056427)) (lf 927841589735833654)))) (node (node (node (node (lf 1138823) (lf 139648916504640) (lf 1138823) (lf 1138823)) (node (lf 61027123585067) (lf 100063880069164) (lf 61027123585067) (lf 61027123585067)) (node (lf 1728663) (lf 1153022668803866632) (lf 1728663) (lf 1728663)) (node (lf 3219847) (lf 8707746006181656166450) (lf 3219847) (lf 3219847))) (node (node (lf 1006739467) (lf 954842291477266448) (lf 1006739467) (lf 1006739467)) (node (lf 35737953558569) (lf 109959484866624) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990851) (lf 882806686598234124) (lf 1990851) (lf 1990851)) (lf 3457353)) (node (node (lf 14295408773) (lf 954846689523826712) (lf 14295408773) (lf 14295408773)) (node (lf 8486430125394151096454) (lf 950352989393338382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 7674647256766074994708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 734173610343907344)) (node (node (lf 88255274414891845003001860) (lf 954849988058710046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092566125297806) (lf 1098994319904112696) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 9003056033251550101540) (lf 2007157) (lf 2007157)) (lf 13086752812))) (node (node (node (lf 2483134469) (lf 1144026468625399884) (lf 2483134469) (lf 2483134469)) (node (lf 11289650596080848748562) (lf 100059182432302) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14564368537) (lf 1153055654153191432) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 9003074058645175894072) (lf 3293455) (lf 3293455))) (node (node (lf 43432789811215) (lf 900799095143661584) (lf 43432789811215) (lf 43432789811215)) (node (lf 2056371) (lf 7822338331533634011208) (lf 2056371) (lf 2056371)) (node (lf 15638241477) (lf 1099005860212703244) (lf 15638241477) (lf 15638241477)) (lf 3375457)) (node (node (lf 1677893641) (lf 83571205734424) (lf 1677893641) (lf 1677893641)) (node (lf 8560262142083443769540) (lf 950360687451242532) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957302001868) (lf 9003074038853966594068) (lf 131957302001868) (lf 131957302001868)) (lf 89620398571544)) (node (node (lf 1035927981128999074) (lf 1080950779504230430) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5436416017) (lf 1062977070374420584) (lf 5436416017) (lf 5436416017)) (node (lf 17114783987) (lf 8707691956389057855526) (lf 17114783987) (lf 17114783987)) (lf 112163272884270))) (node (node (node (lf 11208302727) (lf 684626311150501904) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864341) (lf 918834384642424884) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056403) (lf 828752495148040204) (lf 2056403) (lf 2056403)) (node (lf 3326247) (lf 1153055658985029712) (lf 3326247) (lf 3326247))) (node (node (lf 927828394321764490) (lf 711652307498156056) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 17114325151) (lf 950352988990685192) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 1153011674090078222) (lf 15503777959) (lf 15503777959)) (lf 3342701)) (node (node (lf 972878684850651272) (lf 756691601769955358) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 44535388872717) (lf 1044957720237375526) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374734) (lf 8707628904894762926116) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 89620399226904)) (node (node (lf 12416524455) (lf 9371873817837565493278) (lf 12416524455) (lf 12416524455)) (node (lf 1080978823360086160) (lf 882780298318807048) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153056760913527000) (lf 8560090984400371990570) (lf 1153056760913527000) (lf 1153056760913527000)) (lf 116559171977268))) (node (node (node (lf 110510650499207) (lf 7526983229984559317008) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015777091735) (lf 900819985864589366) (lf 105015777091735) (lf 105015777091735)) (node (lf 843877) (lf 828755793682972684) (lf 843877) (lf 843877)) (lf 3178809)) (node (node (lf 114358941237384) (lf 819738698689380376) (lf 114358941237384) (lf 114358941237384)) (node (lf 112713432342661) (lf 116010825220108) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175145129) (lf 7010501419716539875348) (lf 16175145129) (lf 16175145129)) (lf 3375485)) (node (node (lf 532497) (lf 1080950779504066590) (lf 532497) (lf 532497)) (node (lf 1062970472298815684) (lf 1004403883919212594) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 141303419347177) (lf 8781478931584518651940) (lf 141303419347177) (lf 141303419347177)) (lf 927848736225869854)) (node (node (lf 58827026571307) (lf 927833887450071080) (lf 58827026571307) (lf 58827026571307)) (node (lf 8117540287063797563540) (lf 8781388844198808289288) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436586065690716) (lf 8707800044979138199594) (lf 1711436586065690716) (lf 1711436586065690716)) (lf 1080971125167358006)))) (node (node (node (node (lf 1204363) (lf 927851487487967304) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 116553870213164) (lf 61026049777679) (lf 61026049777679)) (node (lf 2023623) (lf 8781532959386884407304) (lf 2023623) (lf 2023623)) (node (lf 3514795) (lf 8707908135768241799218) (lf 3514795) (lf 3514795))) (node (node (lf 13624270987) (lf 900799095143563280) (lf 13624270987) (lf 13624270987)) (node (lf 35737953542169) (lf 1080976068271767616) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315726437) (lf 140749836845068) (lf 7315726437) (lf 7315726437)) (lf 3457359)) (node (node (lf 3691192343) (lf 819738699360550936) (lf 3691192343) (lf 3691192343)) (node (lf 57729259970569) (lf 950367283447365652) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 7674674278363839266836) (lf 68727060930605) (lf 68727060930605)) (lf 107212047810576)) (node (node (lf 1026913085091496068) (lf 819741997895434270) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523156041) (lf 1062972120357503038) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329169461) (lf 1153051257985663012) (lf 68727329169461) (lf 68727329169461)) (lf 131954482479148))) (node (node (node (lf 4630814725) (lf 1144027565989544014) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 8321925166) (lf 12282388627) (lf 12282388627)) (node (lf 761931) (lf 747678904554258444) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 1153052359242137662) (lf 3375385) (lf 3375385))) (node (node (lf 81605370723237347941498886) (lf 1080943082922835984) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35738356211759) (lf 8855365006862502707272) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676901) (lf 140753326931980) (lf 15906676901) (lf 15906676901)) (lf 3490145)) (node (node (lf 84628054252196339615170568) (lf 7822320290746845429784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8560262142083443769480) (lf 1004417077119418404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856700463) (lf 6567788577942053109796) (lf 62129856700463) (lf 62129856700463)) (lf 89620398637080)) (node (node (lf 1384489) (lf 7600959365160463040542) (lf 1384489) (lf 1384489)) (node (lf 132505178595533) (lf 1099008065611399276) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 8707745999584586399782) (lf 16577781943) (lf 16577781943)) (lf 10939760686))) (node (node (node (lf 13355835527) (lf 684626312492679184) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 109955995140148) (lf 1499191) (lf 1499191)) (node (lf 761933) (lf 1044925280483049484) (lf 761933) (lf 761933)) (node (lf 3309867) (lf 9003083094431732973676) (lf 3309867) (lf 3309867))) (node (node (lf 9346855575561) (lf 7526983234382605828120) (lf 9346855575561) (lf 9346855575561)) (node (lf 175926223028280) (lf 950373879711924232) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282160193960349040712) (lf 8781397854696597929998) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342703)) (node (node (lf 2080563215) (lf 756691603112132638) (lf 2080563215) (lf 2080563215)) (node (lf 100344827885064449117683724) (lf 950363986388828202) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946281) (lf 6789203550022498926628) (lf 62129856946281) (lf 62129856946281)) (lf 878294296917508126)) (node (node (lf 12416524453) (lf 1080950780309930014) (lf 12416524453) (lf 12416524453)) (node (lf 1728707) (lf 1071931485486940168) (lf 1728707) (lf 1728707)) (node (lf 1153056760108089528) (lf 7231952432688632627242) (lf 1153056760108089528) (lf 1153056760108089528)) (lf 10939760692))) (node (node (node (lf 110510650499205) (lf 711647914283483152) (lf 110510650499205) (lf 110510650499205)) (node (lf 135801968418983) (lf 1080963973643763766) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 1062942977795899404) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 945853788350218387) (lf 927825091356885016) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8412670172896167502018) (lf 116011630624780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 9002749779680795328532) (lf 7449976939) (lf 7449976939)) (lf 3473789)) (node (node (lf 417827) (lf 819741997224280094) (lf 417827) (lf 417827)) (node (lf 12322920481182758551622) (lf 1062972119552196658) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17248952553) (lf 9002866882067200196644) (lf 17248952553) (lf 17248952553)) (lf 89620801880094)) (node (node (lf 10994736873683535806474) (lf 1144006672785080360) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 729159) (lf 6789167505832317108232) (lf 729159) (lf 729159)) (node (lf 1720444884832141374) (lf 8781713122063677227050) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 109962102112320))))) (node (node (node (node (node (lf 548883) (lf 113262784528448) (lf 548883) (lf 548883)) (node (lf 59926403964941) (lf 8321876012) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777875) (lf 8781415865796572561416) (lf 1777875) (lf 1777875)) (node (lf 9445881521099734106334) (lf 7231952437086679138354) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 110512261243017) (lf 79169132527632) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076626847213796245654) (lf 8855355989767643299894) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925351) (lf 882803388063301644) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 83418980840614172431630340) (lf 819738698689396760) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1630279) (lf 129756532932620) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 7231889370199221420052) (lf 15906726091) (lf 15906726091)) (lf 3408255)) (node (node (lf 1351717) (lf 1080950779504082974) (lf 1351717) (lf 1351717)) (node (lf 131405666967755) (lf 950367285863284792) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 8560226089090658467876) (lf 7852679219) (lf 7852679219)) (lf 107213658357800))) (node (node (node (lf 7158066364012550996100) (lf 1144024269602144328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1966248) (lf 954873077803057196) (lf 1966248) (lf 1966248)) (node (lf 729173) (lf 1153035862943596552) (lf 729173) (lf 729173)) (node (lf 3326217) (lf 1153052358436831282) (lf 3326217) (lf 3326217))) (node (node (lf 9887652990688889487364) (lf 79173159125008) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416639129) (lf 113258019799104) (lf 12416639129) (lf 12416639129)) (node (lf 7315693637) (lf 1062957271447273484) (lf 7315693637) (lf 7315693637)) (lf 3424597)) (node (node (lf 12282175639) (lf 8855256894083166552088) (lf 12282175639) (lf 12282175639)) (node (lf 110514274869385) (lf 140752454844436) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873101) (lf 1153025968144105492) (lf 132507057873101) (lf 132507057873101)) (lf 927848735286345744)) (node (node (lf 88859811120685952419553314) (lf 8855256897381701435422) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7583965263) (lf 1062965523690389572) (lf 7583965263) (lf 7583965263)) (node (lf 134706416615636) (lf 7674611237864660615206) (lf 134706416615636) (lf 134706416615636)) (lf 10939170862))) (node (node (node (lf 13221666949) (lf 131952335093872) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 116553870213166) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 1044916484389896204) (lf 1810643) (lf 1810643)) (node (lf 3260709) (lf 9003074065242245660740) (lf 3260709) (lf 3260709))) (node (node (lf 87420906365063) (lf 927820696397660176) (lf 87420906365063) (lf 87420906365063)) (node (lf 69823350956063) (lf 954875279510765644) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047274535) (lf 6124985643284297842702) (lf 7047274535) (lf 7047274535)) (lf 3309923)) (node (node (lf 119307280490633) (lf 9371864807339775852568) (lf 119307280490633) (lf 119307280490633)) (node (lf 15772262603) (lf 1071979317867429924) (lf 15772262603) (lf 15772262603)) (node (lf 132507192058063) (lf 9002758795676143108132) (lf 132507192058063) (lf 132507192058063)) (lf 107212584779800)) (node (node (lf 57728185999399) (lf 7822338308443889827870) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178579145) (lf 140753864646772) (lf 132505178579145) (lf 132505178579145)) (node (lf 17248985321) (lf 8781695105466144456742) (lf 17248985321) (lf 17248985321)) (lf 107214597963828))) (node (node (node (lf 79790579942186610048679940) (lf 684626316519211024) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 93696104730989123407855638) (lf 8322023476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804045) (lf 801731996492808204) (lf 14832804045) (lf 14832804045)) (lf 3162419)) (node (node (lf 44531361882121) (lf 756688303369289752) (lf 44531361882121) (lf 44531361882121)) (node (lf 1613893) (lf 140752454746120) (lf 1613893) (lf 1613893)) (node (lf 13282160193960214593576) (lf 8781478919489890746382) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506545)) (node (node (lf 122058542669966) (lf 86864908615710) (lf 122058542669966) (lf 122058542669966)) (node (lf 130306960662733) (lf 1062965521945559082) (lf 130306960662733) (lf 130306960662733)) (node (lf 1657386792662138960) (lf 8707664933691781955620) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 89620801290270)) (node (node (lf 128104447385737) (lf 92363272077352) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762974726248130400632900) (lf 8707529810309797806088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816747) (lf 1153022671085568042) (lf 17114816747) (lf 17114816747)) (lf 107214598045750)))) (node (node (node (node (lf 1204357) (lf 131954482479168) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 100059853537324) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777815) (lf 1153019370268934152) (lf 1777815) (lf 1777815)) (node (lf 17249059056) (lf 1153022671622438962) (lf 17249059056) (lf 17249059056))) (node (node (lf 7379454317793767399558) (lf 79168327237648) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737953558581) (lf 927851479636181056) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990891) (lf 1098976173398310924) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 10268876933) (lf 819738698689445912) (lf 10268876933) (lf 10268876933)) (node (lf 13490512007) (lf 17181696012) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 1153014973027663892) (lf 16040943787) (lf 16040943787)) (lf 3539327)) (node (node (lf 88253503491431971867082756) (lf 900806791724957726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 131405532684431) (lf 1044951124375568440) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 1153035864822644772) (lf 16577880243) (lf 16577880243)) (lf 1144021519011135528))) (node (node (node (lf 2483101701) (lf 1080976073842098252) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 954876376337989676) (lf 1466419) (lf 1466419)) (node (lf 729113) (lf 8781713103371979554824) (lf 729113) (lf 729113)) (node (lf 3293453) (lf 1153029269094957112) (lf 3293453) (lf 3293453))) (node (node (lf 9887797121270329483268) (lf 7822239221555506102288) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1564843) (lf 131949717749824) (lf 1564843) (lf 1564843)) (node (lf 6778560549) (lf 1062963868517138444) (lf 6778560549) (lf 6778560549)) (lf 3424599)) (node (node (lf 12282224791) (lf 918817891968090136) (lf 12282224791) (lf 12282224791)) (node (lf 128107668906181) (lf 1004396186398179364) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218402152652) (lf 1153035863748902932) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 1144021517400522768)) (node (node (lf 100616656707719) (lf 918821190502973470) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436448785) (lf 1062965524495695952) (lf 5436448785) (lf 5436448785)) (node (lf 2089207) (lf 8707664934791293583398) (lf 2089207) (lf 2089207)) (lf 10939269166))) (node (node (node (lf 2617368583) (lf 139648916504700) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412501) (lf 954875276826345518) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827019) (lf 747687700647411724) (lf 1827019) (lf 1827019)) (node (lf 3211559) (lf 1153049061915164752) (lf 3211559) (lf 3211559))) (node (node (lf 113810124955783) (lf 6198817661073102192664) (lf 113810124955783) (lf 113810124955783)) (node (lf 69823216607263) (lf 950349690455752712) (lf 69823216607263) (lf 69823216607263)) (node (lf 16577847527) (lf 6789140487533087719438) (lf 16577847527) (lf 16577847527)) (lf 3309929)) (node (node (lf 972878684850667668) (lf 1080947481775046680) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8634004080183119200394) (lf 140752454975524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372026984762366017742) (lf 7010528450110397169700) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 927848735823216664)) (node (node (lf 57727112224777) (lf 7822347315643144585246) (lf 57727112224777) (lf 57727112224777)) (node (lf 1080978823360118984) (lf 765686706262343688) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443449529) (lf 1153052357631524902) (lf 16443449529) (lf 16443449529)) (lf 109964249595956))) (node (node (node (lf 79791760605869320014209030) (lf 6715326490739862650896) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101717107957911) (lf 113258019799092) (lf 101717107957911) (lf 101717107957911)) (node (lf 2089183) (lf 1098969576328445964) (lf 2089183) (lf 2089183)) (lf 3522869)) (node (node (lf 114908697059465) (lf 7527028270378879615000) (lf 114908697059465) (lf 114908697059465)) (node (lf 97926681115943859833552900) (lf 116009885581324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145189) (lf 6272631656766815633428) (lf 16175145189) (lf 16175145189)) (lf 3449251)) (node (node (lf 532511) (lf 918821190502809630) (lf 532511) (lf 532511)) (node (lf 1062963875027697860) (lf 140751649718314) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194345) (lf 7010591500505180471332) (lf 16175194345) (lf 16175194345)) (lf 107212987432990)) (node (node (lf 8560118005452542083208) (lf 819747495453573160) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121510330671253) (lf 7231862342004387381256) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347548) (lf 9002893906963499352106) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 927848737836482614)))) (node (node (node (node (lf 1204359) (lf 139651063988288) (lf 1204359) (lf 1204359)) (node (lf 61026049810447) (lf 109955995140140) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827015) (lf 7674701293364533772296) (lf 1827015) (lf 1827015)) (node (lf 3252619) (lf 1153029268692303922) (lf 3252619) (lf 3252619))) (node (node (lf 2885787659) (lf 79173159075856) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558553) (lf 1144024264971190336) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990819) (lf 1044936275599491084) (lf 1990819) (lf 1990819)) (lf 3391821)) (node (node (lf 954846693886673028) (lf 1080947480969248792) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1646665) (lf 950350790772703252) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 8707664924895688933396) (lf 1941613) (lf 1941613)) (lf 878288798419763216)) (node (node (lf 88255274414894044026257412) (lf 1080950779504132126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8781650092566125265038) (lf 1099000916973879352) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329415253) (lf 1153049058962374692) (lf 68727329415253) (lf 68727329415253)) (lf 112163272884268))) (node (node (node (lf 4630618117) (lf 954876383787122766) (lf 4630618117) (lf 4630618117)) (node (lf 11289920813158069854242) (lf 4295393326) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1777865) (lf 738668406630367244) (lf 1777865) (lf 1777865)) (node (lf 3326223) (lf 1153051259327840312) (lf 3326223) (lf 3326223))) (node (node (lf 43433863553039) (lf 918813493921579024) (lf 43433863553039) (lf 43433863553039)) (node (lf 2056363) (lf 8855355999663247949896) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 140753058463756) (lf 15638241445) (lf 15638241445)) (lf 3408225)) (node (node (lf 3825410069) (lf 1143997876692058136) (lf 3825410069) (lf 3825410069)) (node (lf 7969930299079227113608) (lf 1004403882979688484) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 1153051256911921172) (lf 1957999) (lf 1957999)) (lf 107212584615960)) (node (node (lf 1035920284480454790) (lf 86869740617758) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7583965201) (lf 140753059340392) (lf 7583965201) (lf 7583965201)) (node (lf 16577880247) (lf 8781478932684030279718) (lf 16577880247) (lf 16577880247)) (lf 116559171977262))) (node (node (node (lf 13355786375) (lf 684626311284719632) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 927841584031383604) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 855774093314916364) (lf 2056395) (lf 2056395)) (node (lf 3162411) (lf 8781713156148537688168) (lf 3162411) (lf 3162411))) (node (node (lf 927828394321764486) (lf 6715326495137909162008) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 140200551833759) (lf 950357387037261832) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076870068535266164902) (lf 6567788565847425204238) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211631)) (node (node (lf 1810581) (lf 756691601904173086) (lf 1810581) (lf 1810581)) (node (lf 59928820162573) (lf 140751649685542) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144046262788341966) (lf 8781415881189735350308) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 1144003925751349272)) (node (node (lf 11342766217) (lf 8855392005370522796062) (lf 11342766217) (lf 11342766217)) (node (lf 1080978823225868432) (lf 936823494652559368) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1153056760913526968) (lf 8707664936990316838954) (lf 1153056760913526968) (lf 1153056760913526968)) (lf 116561319460916))) (node (node (node (lf 92919001325703) (lf 7600770206279531741200) (lf 92919001325703) (lf 92919001325703)) (node (lf 101717107859607) (lf 918834384642506806) (lf 101717107859607) (lf 101717107859607)) (node (lf 876647) (lf 855777391849848844) (lf 876647) (lf 876647)) (lf 3211577)) (node (node (lf 3422724115) (lf 83567179038744) (lf 3422724115) (lf 3422724115)) (node (lf 125908377215173) (lf 122607894986764) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638012073) (lf 7231862348601457147924) (lf 15638012073) (lf 15638012073)) (lf 3391869)) (node (node (lf 303139) (lf 86869740453918) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 950367285460631602) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 9002839860469435924516) (lf 16175177961) (lf 16175177961)) (lf 954852741804097566)) (node (node (lf 10994466657705893576714) (lf 954855485616947240) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 9003002018649834406036) (lf 1153011673687425032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585663037532) (lf 8707908131370195288106) (lf 1711436585663037532) (lf 1711436585663037532)) (lf 100066497888310)))) (node (node (node (node (lf 1335435) (lf 954873085252239432) (lf 1335435) (lf 1335435)) (node (lf 61027123585039) (lf 131948912050220) (lf 61027123585039) (lf 61027123585039)) (node (lf 1630359) (lf 8560226073697495678984) (lf 1630359) (lf 1630359)) (node (lf 3178761) (lf 1153049059901898802) (lf 3178761) (lf 3178761))) (node (node (lf 13624500363) (lf 918813493921480720) (lf 13624500363) (lf 13624500363)) (node (lf 31339638497305) (lf 112158508154944) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852597349) (lf 1062953972912341004) (lf 7852597349) (lf 7852597349)) (lf 3490127)) (node (node (lf 3691241495) (lf 7379517368183718068248) (lf 3691241495) (lf 3691241495)) (node (lf 57729796874249) (lf 1004417076045676564) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722466349) (lf 8707691946493453205524) (lf 62129722466349) (lf 62129722466349)) (lf 819744752043212816)) (node (node (lf 1026913085091496068) (lf 7379517371482252951582) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465229) (lf 140751649882174) (lf 5436465229) (lf 5436465229)) (node (lf 13724904574675183108148) (lf 1153052357497307172) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 10939760684))) (node (node (node (lf 10000343173) (lf 1144027568137027662) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 100059853537326) (lf 16308953267) (lf 16308953267)) (node (lf 1007709) (lf 765693303332175884) (lf 1007709) (lf 1007709)) (node (lf 3424537) (lf 1153055657777070142) (lf 3424537) (lf 3424537))) (node (node (lf 81605370723245044590043146) (lf 79173159223312) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 35738356211743) (lf 954873080487510088) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443547845) (lf 1099009158747635724) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 84122774184073) (lf 900803496679899160) (lf 84122774184073) (lf 84122774184073)) (node (lf 8560262142083443753096) (lf 1044957720103157796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438094895) (lf 6789149506826970382372) (lf 69826438094895) (lf 69826438094895)) (lf 107212584681496)) (node (node (lf 31338833174565) (lf 7822320294045380313118) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858316945) (lf 1099008066416705644) (lf 114912858316945) (lf 114912858316945)) (node (lf 17249001717) (lf 8560226090190170095654) (lf 17249001717) (lf 17249001717)) (lf 13087244334))) (node (node (node (lf 11208417415) (lf 7379382255796850196496) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 112155286831156) (lf 31339772796967) (lf 31339772796967)) (node (lf 1024093) (lf 1062939679260966924) (lf 1024093) (lf 1024093)) (node (lf 3326251) (lf 1153055660864077932) (lf 3326251) (lf 3326251))) (node (node (lf 1140973581) (lf 7822131139562495524888) (lf 1140973581) (lf 1140973581)) (node (lf 565315) (lf 1004417075240370184) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 6789167509130851991566) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375473)) (node (node (lf 4228112399) (lf 7822176178857304195102) (lf 4228112399) (lf 4228112399)) (node (lf 100344827939109294114897932) (lf 950367284923760682) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946257) (lf 7010564478907416199204) (lf 62129856946257) (lf 62129856946257)) (lf 89620801224734)) (node (node (lf 11342749833) (lf 1144001175227432990) (lf 11342749833) (lf 11342749833)) (node (lf 1990867) (lf 1098953083653816328) (lf 1990867) (lf 1990867)) (node (lf 1153055660596461752) (lf 7674674290458467172394) (lf 1153055660596461752) (lf 1153055660596461752)) (lf 13087244340))) (node (node (node (lf 110511187370117) (lf 9371657637358869921808) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015642742935) (lf 100063880151094) (lf 105015642742935) (lf 105015642742935)) (node (lf 1925349) (lf 1071950177184858124) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 1220629) (lf 954846689523761176) (lf 1220629) (lf 1220629)) (node (lf 7822338331541218279556) (lf 116012436029452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742763) (lf 1153011674492731412) (lf 7315742763) (lf 7315742763)) (lf 3506557)) (node (node (lf 1351843) (lf 86865713938462) (lf 1351843) (lf 1351843)) (node (lf 12322785372643846045710) (lf 1098994319501459506) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16175145169) (lf 1153025969217847332) (lf 16175145169) (lf 16175145169)) (lf 107212987924510)) (node (node (lf 10994736874783047434250) (lf 1144006672785571880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 974937) (lf 7231889363602151653384) (lf 974937) (lf 974937)) (node (lf 1720444884832075838) (lf 9003074050948594499626) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 109964249595968))))))
set_option maxRecDepth 524288 in
private def p21455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b431686290dda1bc43228657032606f4121848905660ab46008c1703ee08340da8bf89d6b024c04b8c011d6714241004eb181b6029a757c4b10a5539ae7358bd69d5b07541134eab830a12041214ea981f63a960c2824304831204247853281f704145f880fb056630041018bd681f704145f880f917ca00e41208017030a05dc56e8adf0a4a0acc15682b51802305c7498a0104ae309474a8c210c22196c3768645032606f42e685cf183e03ec751c1c317f13a5625c85a70b9e11a41fa845906d2141c2994e93841a2fe40ea81b29d1707540dc4e6b812e029a613c57d184d39a6187802695f7025c0564a5585be0f941764a0d830a005c1214525820a2fc42568c25020a2fc42518524941704145f8803517ad11de32b864d03f207dc23b800303511bae5fc810517e2190401a84a91cca06fc0e1852518211ba621884228da715ac27c40fb84da06042c685c10486005c07d81b90d9b135421145df808e39ea2ebc5d7081a177a315c6f30c5519de32d84d101ad08de0bc825f046d184e309800885df0b7c25583e505dd19a60bf8e6886d30da41b184588ccf1bc4333465988ae0dc20cfc17f096e067a328c17f033d0c1617083048c7718142a8463980b606da30cc4c1033705fc0cd46178de21932292c5cd183d148e04b83590a4607f2252c4a505be00dc1ac82ef0b3a1492083c1070c99134630b8650871f0b8c02e838f09a20c5230ac2b31801184627f81f88b43141428384588b3f055c22c44fb82620a220d0c17f098216340d0800f0485041e30886c909bd04160bf8e931822282c5f28105048e3a2c12a81071816300461281bd03a607842c6817b09822fe460f81a1098e003c1218bd7055a097460b850d034e13ec29ac64f033b1bcc32c4105820a074c083419983a605fc0cc819d08fa11fc7514199801600340db84870401041e7478c1902fe066c74a8198820b282c5f28e93182205fc5fc8179020e30942608105182e09840cd81bd03c2307c5eb84c70a1a069c32786150cb219a427d8c010da603dc11a44fb812e07fc27d850109fe308c610856d0a5914361068c010436086429a433f82fe0682082c107184a13045fc817914162f947498c1102fe068401482ad181603dc12f82350cce184431c8e6b0209041e5fc8e931822167c605810704c20ab460b410985c201242618302820f2fe45058be51d26041c0de81e1183e127c263810907c60f9460c82e10092130c181831709c61b3430c867914a904265fc817f02123064024850c8213041c0f08c1f098e127c0de817914162f9401d85a10ab6137c36486cb0c221854326863b067e001408445a194162f9401d82e705be041c0f08c1f098e3a4c24f81bd02f21ba4308864d034e295433b86790c2a186434586eb0d9a0bb42d08a0d09bd295652a8c10941b16545058add15f6308428e8ea514192bee25e852d0a06142457d46e985be127c34486c90dd20bbc26f85a106a23aaa083ca0b17ca3a4c6088e8f18320b7c255803b07ca3a9c60f84c7038e3aa42d081070c9a184434486c905de137c1a8855b1d57146c2988c20820f30440e384c702f22f9419f8005044e156c26f86cb0c2a18ec73581069d53071c26386eb0c2a1b2c26f855b044d3a9e0bf84b703353a9623483fa8ceb1bc432b459f82f2282c5f28e93182203dc2c3825f0472199c30886e90cea3a3c60c84ab07ca167a33ace931822097c0bc858714162f9407b82390cce184433a81bd14ab39ac1504a0b82fe01145058c21097a0682505cbd70a2e0114749817f141630040d081991d1612dc26184c103a630641b78359056630445fc8c0b04be29542d98287081e176a751c1b7002a0802505c2070a2e01147498c1102fe06840cc8481096e130c26081d3183230941ac836f141609246058e670b660ab42ed8375881e0a221b7c37508920dba750c2e1060a009c2358e9f86920dc274ec017061e045c21c833c9d371acc3174e9988d20fda74bc62d0dda1a32749c1dd02fe3a3c60c8e9303363a560228be517ae00a400682df02fe11fc24d84bd09823084612835907ca0bbc34686170c5a08046008097040e02b2749c1dd1d2305fc0cc4e8f82fe0124261819c9d1b1bb43224e8b9d162f947468c1103ba066c2608c25049e1b4a746c2470da53a2e0228199034207742608c11184a0924369c2b3181514d65f18c230136143c10045238a46195c37886d28a6314c423f853481af05ec027820f0351035606a801501ad3a2602684c703513a1e07a8bf117c630045eb8c1701be080c0af886a9d0b061401380f902b13a0e04f84589d03027422c46958dca1a5260ec0c702c52bee57d821118460c6460e4afb98020c645ff432f82f205dc0bd8d3a864b0cbc192842295f32be457d84229cff14441004e7d8bda17ac24c433f898e06aa19cc33f08160ce273dc2e107e212fc1824e7982fe143626181a08a17143428584589cef10e40a946a58d6e139e37c86a489cb139c23a84e49ceb1be435b469f82fe06040f7461d8c3a1a7a739c46d06160d141dd83928aaf0d141b545558aae121c2aa4e71854e10ec0a9415584021444289845882970554207814a8d431a2c37986a09cdf131428085409cdb04a40b44e6b97ca04dc6084e69808a0682733c0f9048539960bb81929cc7398c01a802f17a9398e62c802b17dd) (ReplayFast.packedGroup 6 0x285c0328ec08ce311c44f086cd0f2616cc2d88a0f037236e40d28a0482cb11c4217860d1442288c22f85e30ce2283c2d9812f02ca058c15d80cb140a286c29f85ff0e061c1435a86f508e60e8c50b84371da919c63068a231442117c217811d0ce21c1431e86b50dea11cc76e8a1700ca0eac77a4edd8c1a288c21784f31dba3bf4031813d1dff03fc0ac4efd886e0e6c510845f067a107476a4efb853e2822760cc15011a00fc0218ed91dde3b047174ef9861a108a77bc3c50796286c50c830905d20c8277aca19027a3bce07f8eee9de323dc0b5896b0c5e0aaa338c671023a16ac60c8a049ddf11ac0ac4eed943e288469783c9143214c428d8d369dd70eb428d8e529dd3199450d833d06760f241738ee91431199618583c30679186e1d386650c353ba628d834306b53b9e00b81169dcb0d141b84ee382d625aa770c4f30ba9059e238816685af11bc16b4edf88de1e4c3ca85e108b20c3c16a812902ce02740134edd889211ac5fc8a19073e286a16bc12f05ae059276dc10314113b66234811502b1053e210814e9daf11b418584229dab17e42f1860f0be613cc4aac5950bb51afe23889548d331afc34c4ed38d521bfa768c59d1411031e06180c7004d3b3e1e68083029a3b3620f833c9d971a1416e4ec98246020c0a64ec78e0a1c0c2fe4ec58b660a9c2ee4bf988e20c2c1e18bf88ccb032c50d43e987b20fa2110c6e50cca0882761c5af0bb13b0650c82e91439186e1d683b3074e286450b8e731435002600486b30c353ad60e88bf697f7107c0a646a98d7e1aa25facc2b17ea070c5fd469b8e0a1a6a759c1831d6530661658eb48803175460c84d484d310041ff826887e70f6c1f941f987b607e2371c6e50dc53afe20784210bb109e616a846f04f13af623882789d7711c40b24eb99cf61ad275ac1a504d13ac632b867e82d311c4097816885070d1422c4281850210841414ea98222049c21a814e8c5f11c431740d58712035274cc0831ced3a4e03d8073004d3a1e2f186f69cf71c143384e7586121ab638286ad080916e62da85b9093139c61ed8e988d0b1a1c342469d8dca1a72187c471061d39ae21683b308e5309e1ef8458984b0f141cb4c238bfa220644084728ce71bbc339463f8dde18fa610c5b10b5a126260ec7030e0a307215fc2bf0e05307633e82dc98330f7c2f28592982f11bc2f482d50c152fe6065839287ef0f6c23383f697c70f6c1fb43f385e20fca5ebc46b077e0d141b64adf896214b235ec3db07e513be35f86bc861f0b540b24091861e108a047c08f0016024226ac4ef09a91b4e26584b10da5282e21d814e940314ec2ff4477887611da4f0c12d18392556061816291cb10dc27985dc91031ad43c3c7050e051e162d582c10bf91bde2d582cd0bf91bae15585dc8c5316ac16086288dab16ac31446cd8f0a1e1c4f0817302de05d44728955110210ec0918471183a05940b180c30d4e053403d802707c20ab407e46a7821e042c013468d86160cf232bc6f90ded193635486bf0dfe17ca322c6ef0d4d18be168812f02c918a62f1827d0bfa179e37b86f90e0d150e091814e8a1b39d437b44d58b5e11bc27484990bce150c3034477824e053a15fc7050cf909f62f185f284f3048c0b241fd886617620fcc46705e20fd20fbc06b0c9a1bc430f41938302064c13c842309aa07f20c9c181036a06462d886cc831f098426481f681f712e429940ab855a03ec0c78c17015630440c2810517e20acc60082db13c206fc0e68bf9183e0fbc5f182131409063e60b80ab182206140828bf102ee2b7456f81bd056630040c88bf90a1a11dc3788641031e09441298be5184a282c15a8193095e12a460c8c21008e0da473d4191837a07640828bf1183e128c1598c01182e02ac608817715be064413d827d05b6281410a8c2314160ad40c986450dda18b40fc860914460b3c0b2896a83f315c411480db1cd5064660b80ab182206140828bf102ee0afc0dd84d31846140410a81f9140a280c32d828f0dda19140c842bf982e2b7c02d805f17c6084c5028a03057e05a44b2461588d60db2308c48f0a5914960938e70894b10ec2d785da87df13340ec8638831f04145f881771416063a192c5710c0a183a135c43709ee176a0fec061036d07de0bb81bf0436069a056c09b040102ae056826d17f209ac60b827104de061429282b31802083407d81f718422f5c0828bf102ee305c5fc820d0c22197c33d86d50cba1acc317865b0dda1a3432286570de213fc56e8adf006a025c50081930dd6070c6128c1f04ae12946138be5183208a41708047064a12d406d830106a202aa0fbc10517e205dc5eb80351d6a07dc32d865d0dda1acc322862f0326070c60f85771d6208a207dc62917ad02b60828bf1015a308407d82050c2903ee0568c21020a2fc407d8eb7184a12b40c2817715ba2b7c5eb803505660ab415a82431802305c24084950b1e13fc04b8e9303fa280432d865f04ae1bb433d8be50c8a1a3436a8193094a06f460c82ab008e10ec0a0842302ca3a1c02e80271d4202741f78458815b3aa40564eb7830a16341214e93842608347498be300b62fe2754c0fb030a164412140ad81f606140828bf115ba2b7c754835106d230645eb84af007a3ad431480ac8d1f1acc3474629820a2fc41018614815b06140828bf102ee)) (q (ReplayFast.packedGroup 6 0xed41d183ab110e286c50c810f1df711ac5eb83451def0c0c25d83709da33b4450e4a1f8236285c50e845b084e28847778a1907560ba423986b709ce287a2abc3bd0aad3bd630685af0bb93bc61548eed8102052a774c1230d7e27843534e7f8b5e181a50fced107cd164e11f859292d716ac72944c389860c1236ec12302c5046e08d80650dba020c043822492ab10840a948f78d3a1aea3cac12302a51b7650e845b084e288436e879512aa139c35b88f7073611ca47bca1900ca10e450e845b084e13cc19e830b14360e7c239479580ca10e40a6812312d61e541e688f68f2b019421c814d083e1e4e279833c8dbb01943c98795078e11ac21c8eef09e6042c087833d06721b740138411082e0c341798349141339f422c411b8236287247bc16d110d046e50f811b110e0edc22d8427144211cc35b84e70cae25547778a190a3623dc2fb4671824a19c247bced11441046e50f88f70236089a47bca1f14420194041843908b6109c23986b70d2e139c4aa88f7029a052c50c8531083e146c7748a090b9a17442ce8e5e92ab03fc73f48f781060f2411382a909ee2552032c065110e05c447b4ee3819e058a764c04702b13b1e23181030b3a0faa750c45706e50bde21885a505ee1af274ec2d50d2b17a4304409180b2024220ec33b083a1772285c3470931101622185fa8647101434a832286970d2c2a28390871b00fc044434f8a160e341a74a2386160e4a507c34906d91ac626f86b10d95255621b8c19067a0b9c20e895507cd1bb602182fe8c7b12e4296461b868e116208cc1310dd90196032822302310d0635283e6823323dc08c8a1f0c363b8a08dc3b3074e285c50d8085086e13dc332411991ee05ac4b58341023603bc0b1812f141e059c08c80631d92288415d842f14120a4c16a813d144618f42f185ab1d8d046e76488f702d625ac4f08471085e0d0403287930f2a2884778811b1d4228741ed8469022a043401380c302ce0ac41118459069a3a72750ca191dea088c74eca1914360d0c22f8a1f079e10dc27b84730d6a1adc34d86971dd2107c1838ea102c5046e47b834102d625ac7648ef11432288422f842f00ca3b1450e8ef514363bb409d8ef7079a046c50b869305d23a7277bca191442287c298851b17cd3bd622f83c3142e1b9e17486e707d13bb61bb82231432288450f8531079e146c7768d1f0b963b4469a4ef19442117c21787930f2a11cc35b84e71de239fc50e4ef188d63bbc4f0847107b6045408680270692030c22c82b102cd3b2647b80ff1d8a3b22373c4e70d6e11ca30ec61d0dcd3b7e09480269ca7178c2fe46ef8a36159208dc3cd1dee285a08cc1190236058c4b54341868223dc3c987951ca628740b5896b13c23b1476c810d004e282435f82930ddd3b7625f83009db702ac12281049dab0d141c84ecf8a7a0e0a764cedb14391ae62518e64868323dc0b5896b068210bc510845f1ca628743178a0f023a3b1407f813d0c7e1ae42394ec588d20562760c12901f9394e47b8e531442117c21784730d6e139c73fced107d5394e76d88f68683018c47b842f00ca04d40b5834112d530962858552868327843c987951442117c23986b70682195c50e83db08d23b6461282231432288422f8a1f0a62146c72985f51dbe183a612ced913c23bbc07a810d0186009a1a0c6b50d6e1a6c27383e905ce309460c8a19142e11ac5eb836d1cfe03d450d83411d4302c41bf4e9d89ce0fa2004c0090d8913ee25a8300835f06bc27d4e79809239e2745c34306f93a2622185f49cff0c1c1848a1b019639b61a283929ccf14ec1658600984b0b9c1748c19142d0d861b08458983313dc19c40af8c923a6c05746f98b66176a379c30b0669015e02b84228de30be435e46ef825e283a376c12b004d1b960238ea08a47129c29146dd80163a720aac18302a91b6621c8ece8da316ac60c44d58c1a1352363c46d18491b0e0c08e8a8d0f0724744423b82fa08ea11cc17d047108d60be8234835305e40d441ad82f206b20d3c179034d07ee0bd81fa83ff05ec0ff42eb85be0baa176c2df05d9065e0bb819687d70f641f543e787b20f9a0cac177032919be343866e8c471bb431146b18de61ac2309c6f30c251a2e379868a8c871bcc32146638dca198a357c6ef0d5d19ae377866a8d2f1be434b467b8cf61b72359c67b0da11a4633d86908c6b1acc31a46258d66189233cc6d90cf111ee37886c308f51b16363847a8d631b1423d44058d621012357c6af0809302e26381ab82f206aa1f9c43108ce0fca5f8c43b1d89281621c8ec888ef0a9c23b42ef80760bba056c183015918e60c0863893c311c44f048e5830639fa17ec2e105f90c0e17083028b270f7c2c940fd87c203f20dcc181037106ee0c081ba836f06040db41b5830206d20d9c18103650fee1ed83fa87eb0f6c1fa43f987b60fe21a7c2e5069d0bfe17082fe86030b84180439388da0e4a18ac2e3062908060c18200872b11b41ca439188da0e421cbc46d072d0e6623683988c1711bc305460788de181a082c10517e102ae0558c0a848706141214705830a399a0b1c47102c51826237860882d30b440b443ef83020fba381c4711cd919c601386a702420532032cef1044e23dc0b5896b02e2221c3668efb00c9059621b84f30bb5019623889e111ee1b340b2867111ca) (q (ReplayFast.packedGroup 6 0x3f1e23484589f8b11b418586e89f870eac49f4fc18dea1e1c7434375881a0dd27dfcee914093ef61cf8aa49f77032c0b14fb98bc6308a1a0c3ab05d20d042394ab78a4217c221ac435156d3ac637186808ddf0b7475885f087630ec429e8edf0c3a1bba76fc53d1dbd3ede0868115004d3ed617183dd08453ece28f85649f63351421a8edd156d19c620786708243330c1268c9081fb048407e414f881a053a7d7c44b02b13eb60c28181050d2fee2058bfa9f570cf419b84b506093ea60b78fa782ea21f27d2c17502de21e2038c17502de21b2037c06f000201c27c4c7fb0ff21a9a089cd45156e044c76e4f0d824e020415181529d8f1da43b580269ccf049403c814c956f04447384a238786288a2dac5bb0b6a090a230c4611e19214e0b7817510a50d3e224834e947f0b3c51f4ab395662ada68cc5ab1ccd04a60948162943b11ac50e4bbf88de2efa507c45b1f1117de25f85f68b23178c3c2458f80823462218c46b141d10ae2158ec6872f163c24784890aa616443054313872e0e5418984309f4739ac1d986bb0dc615a2374c3db0dd10df61d1830906f93e8622c834f813a0d3a7cfc34306fd2efe1ee82e3087616bc21147978f2e1e84418851f10912df65be8b43049a2efa7cec2e105ca11ac1e5836c8c9b167432683ea8f3b10cc79647978f2e146c290879c8f2f20bc28e87969e8b11ac6904d4588d23d12615c65704f92fd66158bf50392073c6a24d2185c20b941b94cfd99e234841228cfc9b8f15441cc4d938a7a14e43e14c2b9856371c0e08d929f370f347cc482985c20b8c21c833a903b20a41cf83ab103920a641483a310353d1621a8f449f330b84171808308720cda7cbc3c51f2d3d4621c8f509f2f0b941718f029e0f0b841718f069f2b10cc23483f49f2710ec1ee82e30b66049c2114f9182da1c927c7c16b0edd3e3640182e910153e2e3068e7e9f13109c23946ef87621bba1e0c3c10de517de1f883028be317c421f85f69f0f14742b24f858136143a4fec9fd12ba0b344f74b5582da21723dfc00b001a03623dec7bd0f7e126259fc4cd03a612dc328800b036d2cae4db816b12692b8e0b588ec95a7177c19a468782f21a1a568cad316562cfc0e48ad095a72d5456981c315c52d560e081cf16a93ca620d840902992e76243820096d33ca426f4b3982e6233a584c17311a12be659c84170832106c2048b9d15f12bc65b48af1040a2c225b4c20304122da2597caed165e081c5a14f8396e2080c5874f81899a06d232dc2091785188e03386230cb53dfe324862500cd2e761048b9c9efb106423784090c1e15f42ed4f7b88de15e4307422d8aee08b2053c0a7032d3de64d982e913593dde26981b480b7016c0d940b5948a02d44494a3f858e0b3451f4e6f86f639ba7bac055036d3dce02a81b29ee313340db49f181ba012c03349639ee2258c16489f09ee30b3c165895a9edf10b454840a79d1a029a7b1c04d1ec53db626981b69ed701340d54f698c82185c0d34f67809e08747b14f658276019a7b1c4c9035127d64fa839f13e53d8627086b30ca93d7e21d85dc811b10dc21d808c9d2f00dc1758e9701513d7628480ac9e5713142518f2b1eb700d47324f598d22189a7abc53f0bfd0dfe18483a306fd347629e83a707012b0e0b5816f12612af67ab8d1d1ae2092c7044ab7957a2adc1d18ac29eaf3d5c68a82511ac53d5e122824719f13d567aa8251048e359a7aacd730496382a559c3ad074e0ecc5594abd873e0eac55e413f80a604fc79f4f538a8e0c441c842f988ce0d141de852905f20daa199c333096a010c1814f5181061b640a684f1083e0c1419b4f4f885a0e8c2394f4d885a3d2e22f8472925b24b41f9892e9e930e9c29c8f470bf60ffc201847311ee0df27a3c70b0e1a1a74277837d07fa11ca089c43500f6044c0a64f4582220fd27a1c6e30d753d066af815f19993cfe01f808c9e7b00e401e8035188938ae1d983ab105d38361268d389ad738ac1228d7e9a33077c7484d119a2234641028203191534666b3820718a534466eb8d4b041231ca678cd111a3235ac12a8cf09a33094c1288d189a23383468882571ab93cee25e819a9e7311742394f3788ba0eb42394f3588ba0eac2394f33819e03340134f31891612442a94f2f88fe154a796c4690d7929b622f845d14d90f561ea81f907a510c61a6802683f310c40fc40c79e4a031c0b34f2b89c23ca6359864a9e4f103c20f833a9e4b04a475d4f2389c201ac790c6250d9d0e261c483d29e3f1a6c1cf8edf86860e02336c12d1dbd0c8e184832284b30fac33682589e3b395470d824d1b1d3a36746862c9e3714842fa4ee780163b9a78cc0451e2f130419f4f15801a007408b488191021802789c45b07d53c462d58c229e1f03e408b4f0d85d20fa2769ced304f93c2e2c787049e130034100466d8d5219b2783c43709e60cd2782c00d0111143e28782009e0715241c8454d89ee17722a5c54d0a961262780c0cd02c53bf62e5814a8d5f047c74385ab0d5e1c2208dc34906e5019608d80651da304447624a218bd2182a50fc083029528761e5837094371034210814c943312fc1814a1786123a2a443c43b09ea0aa42ee411b8236287c4438a208dcf116c21383ab0dcd03260648026910f03fc50b8a1d08b6109c0328ed107d6139c35b84730736) (ReplayFast.packedGroup 6 0x282c543814d0b961744154860d086a016c0ac846b07ae228c51b8a5d14a627b45329013034a136c6df48a38246058c06583d71dc6022c02182d700b605d44518899113a223c44188a5113e06941d98a8985d236ea543c12302c611c421d85af1f5e056473f84471fc52a160918163019629f6454817514d129662d98286880b3d3c29f86b50d361e1c202837c934f16bc34a492789ee40c2458c3b518451fd61628fbc8fe71fcc545464d88c610a432647f394b229f43f987f508be05bc0b98175134e249c4588fbf20ee3b445428a87151210b483ec59d068141ee23e84cb0b4e175283cc1032041218e22e839f10c519c63388152a0ef11ac7748158a06310dc19e4f65894240c26a0c0e51ec906a60d48d410392307a0d4c187039e307a083c107035130066f5831d1801398e0188e62a0eb16cc153843b17e21764259902c9dc70494771507383da052a838c10f02b141be04e80d2815f082405788c8a0db000c348862700d1037e18e8e96814f025406f82090952029a7ffc47d1ffd41ae2c08228a0d3048c0a9906781da058a26ac56f09a941960f08ea68a9b10ec154854ca0c700b424f831d07ca0bb4500ca0909c5232e15b8e8284ef07740cd419380be09dc0c948c9895208247ad48bb8d361e1c74584030bf5225609382848c37186c45d44cd88fa13342d385da90f3178c50048638a7e0d0c7a38f568c37186c4658fa50c5e225230dc16f10f209e4431438588060e122f2c61b0931018603081b689ab13542f28f8a915f30744b548a384f23e9244ac8af112a0af445188c8a0c33cf435a48a392d61c3c34288a320bf0a3c16e505d85a23af282dc12500f239da431c17310c5416625885d6a0af12d4181505586a60c6c1755053802a00340455051895a095c01c8194a09f128c0ca504d837e0652825c4391cd2009c03c833688c3139c2304875916e05bc43a5049a09209441258e0ea093348c1228d1a80e301c44c6816d11352d5642c81751221214e4298b5511b1411e00b801d01a53d66250831d00de3d6417550458dfe13bc50750438082067a110c70b034a0882230ceff08c14106025802b01ba01aa81fc49d098e0c7c2b184e0a07b128434382eb0d16193a81dc153082a106c22c50379fd22e0a79ec69b0f0e40da67bc46b05620a0a679c015036d316621d85d880673cf40198c3b00763162019c033006e33da379ccf3049e35da1ddc3bb0de534e669c8e3904a2368281cc3db20713f1676b8fc520730f7c2d3503787060e042018404a06b107c0b146138bd2181a051c2df0c9e194c34586130c4a0bac051806aa06700ac24e835920630c74175502f80b20174211814908663b9a7ebc5af0c1a221a289c513040116de0b7806486bf0a0424485b706bd3eb63f286f1824e16cc1538fac8b4b169421986f09e27109c7894f53884e3d4a2c9c5b70b250d8e1b18fd688c310a42304e678872399a291c17b0a454006800836ca05b16342d3502b8666010c18184bf0bb540a635a8f4e9db70a741498a7e98233b6c608502787c2045a812c4c10b4d3e8e26d8fa2a04716747f6502188be109c3264c2b98561ada80fc4b70cd140761568288a03712e42d3500d8a3a401e2f185f49fd30f841ef82428d8b1b148038a928d8b0ecc80645ed8a3a17d21fbc43307ed166e27983388b2f165c2cd86c48a8b17b42a283bd88da0d141de8fe91da913c620f828889d713c42758498a0330d24050501788be17d2809d013116a0edc54950159ab636741038c64a0270ed41d988bca023117c13e4f5388b60f9a1fac345077a0dc217cc3db08da0d141de8f5305f10a0e236828285f70bec1fa500f89c20bac504c68b0d95155e2368f53184d034621880d085f30be4504434b877a0d147a9846d06160d2c613852905e6155a613c4991cfa309a781c3c51e050c4618886c6a00f0ecc8034d8791ee3d3a60fcc1f1b0e07046df500d874e2a3a7e7c047066d3ef622e8fce92ab0eb47de440d881a2552805c2e701fe0fa2804c3b3075a2a32803c3a315493b7625d830487f73a44747811507f517de02385f697c70fd476e8be2a00b01147484efb877e3bea801cf430acd0e760228fca86430c241ce83208c3b0e9418480b90a7a1872800c4bb0a5939b61df8e6c94830b3c520492f82d624ba7ffc4870a593ff6231864c9ff713bc7a74ecf86123b3a7fcc3c905e20db27fbc5790a613fd621c83c906793fce10b81fe9def3bdc1b64ff187960dba7f7c345077e0dc27f6c51d0be1285e1ce8a169fd70bc46a24fe9882211627f3c51d0ddd3f9617883388c3b159c30e838286b711942fa844306b53f8e1c784228b7716ec1698a209fc312ec17e4fab86160f0c7d54f1b88ca3c6a7efce131a4e092c6bf462d89a218b2734c2e31cd13f7628b85f09d073a0c0aa4edf8d0e01340fb43a1874202e476f4fdb9b4234e41258e289fb3092c6424fd19e4e05321a6c2e5069a1a9a6e3c48b05c612441728dc689870144068443d969e2c9c1258b848093012426140c9808a032202fc1b3036a017c0c8435f836e017c142435d86ba10f41af44fb9faa3f42195c32b09f53f5e25d85070a553f5609b813b17cd3f4e7aa8d1f19f6091468b4fd19a3e04d46094fcf86860e7c29f8fcd9e8e180219fc39f1e71032625e833e818b03140644fcb898219427e4c18904b5)))) (q (q (ReplayFast.packedGroup 6 0x5c40ba8a730e8d2fd63928bf51075337622e83430bc63d225ebcbd7150e337441d872499bb2a1c5fac021003629cc536ca6d0e492f5e0b6817102ea1d1c5438021003629cc3b74bbf878e3c1a56fc7270f752a2e2d78a891e62305a544c5af0c1a3a72543c49109063e742968f44950b1adc19f4a7d9062218c4284a6d82e61c4a52dc1730e951c4e0ba87128ea705cc3a9483f9b3a32f41018e00907705bc0ba8716906f05bc3b9482985763af21a0c42706811bce53e8cf104920934379437f87460dfa403cce519ce097c66e44f7810e13dc41447ef8b3a18a23bac29505b91d3e0ba861a8e4f0f3478346158c2a1d3c0b988068c2b201c30a883f177e048c3ba4615907610ec40386150fde16cc53687748c2b178c1708d45106e116c213880705ca0b04788817507361c9c30a8a5a8eeb05bc3ba4a7d99e233f4123824b1aed079e0f3904294e7048c538c0d302c529be2d98a6d88e204bc7da4a6b81fe11da52dc39b1f32207252bc45508a2108a52acc5518ea081464c44c989fa132251ec5a115bd00ee24f831d007528e673b84391d9928ce260902c9463078c7e54a2b8a62140c296847d09762f5c2a94a159f961752504c59d1e25281e0918fba92ef3d5468f4901872e090a445c1230e391f861658fbc8f43016c47942f5867a0ce417a8e688f3f1e7c480817300c91e7e032879f02ea222a3cfc0650f421e7c3f08a3302de25dc091907720ba3eec5038a2b142a28c42d587f48fc309e43f04913808e0caa454c4331ce1229e043830a914b04940a944e98b6213a42ee48a388da108a450c0311ec9227e21985dc913b139c789488f9da2169a441c3c906e11f8e2378f7700be115473f47e182de25da3efc03f022d1f6602382fe85f3119c17c43fb8c320fea2b5c4b10ad614b23ebc20f009e035c05d86350ca518de25083190ac20bac50484dc8477140c2b6863c800f001c11d452f8a0615b4297455f9226148448c4107898e071c027820f020d150626284e10d92185c10886868993157c264837b017a150433d8636829f053c7af47d58392131c18e8031094e40f4343851f1ec100ee01d8a548fa7013426381c903550226196841d01111f462bb8eae8f9f131c08347cd891e12e42d384690b411f1e01583551ec91f162ea85b30b5a090a116c1eb04591ea62718f2100d91e9e0ee85d68f132824272471d81020c2a20ecfb105fd100621b841c871b0e340ac435d8cda108a185c43b080109a6052852106b9088613483ea80b709e402d40cd82462efa02dc0cd14d205d402d87e30fc23ba445440cd8616016c088812302c602c406682210752298c51b871b8a7e0dfe8308a0e844303343e480cd0442016c3e58ee88443226c066c30b06fe1ea41cd83a7073e0ea411087c7084e116c06687c51f321c72066c5f9019a12340c0817f09261c6c3ec808304461e9c2ac87890a7e13cc5fa47c58f8e016c07f812302c602c475e82bb1dd2223c44f853f0f8a0b9c1f486a30d361e1c2ff8601070b110c1c247a986160dfc0918163016205d43e38a0f0d6a3cf429f888f0f4e1ea47df8a388f8f016c08887d70faa3ba430d430b819a0c2a3e2c10b021e10c482544018552054a1bfc0cd06fe0c2e02d87d30fa23ba418543b18b5e10021bfc05b0222044c7a786b50f0e3af415d847104f20dfc3f187df12d63e4c3e3437f8246058c75e82bb00b610b41d18111022602c47a786b50d360dfc22182790f0e18bc1d88a731e22296a1d8c62f00b63af415d83b11dd229f44b58f5714690ec63f0896b0f890ca62d5840484431f3c3e6839f075229ac83b889c8227116c538405b819a0ec4185812302c610ec0a68051019a0ec40ac846b088e282c15480d320a611dc02d8221022636fc21d812308e216bc2118329045618340ba88991106223c44f81a5073e370a1d8c1230876419c0a641138246282c154847702c6016c110843b029a03342388a6914a628dc4f681a50762048c0a681631dde2814077811314be29743768a63073e2a221d8c5af146e014405880d31136056482983a9088e11ac2118a5f14ce0ca41d88dc30c1a2992110c12314160aa41468477019a058c0588ebd057622844518a6714a628dc4f6896b0a7e0882451cebd0576033423b812314160a3415488a1114a3af423b812302c610ec0a6805114160a3415d84710d7e01ec15680fd183a228c2d485ab1f6a1f1401348a39ca6180429f8a3c9143298452b88af14dd0c2e530817511410336451830b0246058c0658ebd05760334505828d0552229677788a50b562a1452948a594da2294529889b146e27b45338a5f034a178c72983af0e12308c3398268914b05d44538c1d1ca503360918163019603347718a8b150e3b8c0918163019a032c54588a50d4d2a2e38e871b0d4d2a160ba889894e3117c53848a38246058c06588a31516228c09181630196033477184770d4e05d438e48a38246058c0668ee30f961f24353847686170c2c45184390246058c0658a85019a3b8c53487c90d4e053403f85af004e0f8476b430b91460c2c21c812302c6032c54280cd1dc611c46dd86a7029a01fc01383e1084616bc6dfc175115136ee091816301962a2e0ba871a9147048c0b180cb150a228c38d8a8782ea1f22542c71d114b05d43e548a38246058c06580cd1dc61a9c54282d70876) (ReplayFast.packedGroup 6 0xbfe26384c516a22dac0ea8571044d0a864648aee84c306f4113423996ce0824577423796da000411b8b5a80db2d7c01e8b6300022d6c03286cd1cca07a40ea864915aa2d44312831d009a05cc03642378b962dba11ac5030aa506fe20984070bb9068e2bf85dc831f111c0ac40058826101c2ed4001831e00145b3800116a20a3420984070bb2176c2ba819783b2089a053c17302de1e844b34005800a2bbc0538b15031e00045a8828d0826101c1f785da831f2bbc01a800500022d443d68b670952029c1048b15032e192434783ef20722d8c23e84bf0c722d7c0eb903315a90016129824516da2d641568b5d0f5a2d9c577820905b60192000c001000a091407bc2ad16b100160df83db031e19243128005095e12b42518b5f16da2d8c1998aef15aa00d402680e500d6019c18b81390bee2c62002caef037e00040c786410c2e199c0d186470cf20ab45ac825f01ee11e40d58005046903de12f83db07c208e407b8b19007e045c09982a08347063c0d18b5f007a192431281bf04c22b520d3c45307b6111c0d341a38c92189457782370c961acc00081bf07b6068c17f8ad506660cb43768b6306060d94263847d08fe2d9c26f8b6f0ab6157431d8b6a85ff00d40df8261809a350211bc043008e2b5458c804d01ca13220d1caef006a06fc5b081a30086011c56a8b19009a039c26441a396c22bbc32586b30c92189422983db088e068c5b184c709c60c5c0d3cef705fd068e1ed833320ae2b5418b804d0e75063e0d1818e800300040d1c4ad09462db45b185c716dd0006000864f0c86104c146841503460a240d3818fa09a00be01a8aee8003104c146841503460a240d38b5d04c206fc1ed818f0cce19040008c0b03562d8c23a904d007a00bc5af833315a900060df83db00020134826904f15aa12bc5b1833316bd069e1228fe916b1063e5ae818f16d60984209828d082a068c14481bf08aa114c2238237034e3dac10c8ad5162a03b423080d515de2d840748898846f11e4350823716b11a86209828d082a068c1448fe889930704017825102723dfc82643b985d61a841dc40e181c213223d9c5350bb51ec61ac8ba08f5b12e481c478f86ae2e9a3bfc3db1f8d1dee6e88e5b039230d23b2c46b1ded0e2e2368411071611620fdc501042207ea29ac5b30b5e0b620fdcf630a6a07ea39dc0e700d5132602784c889ef075c27b44c9843a025426447198e321ec4010817302de1cec50387648e331c640ba87b085db0c7417643898ae60e22053c035014d1dce0188f588ebb00ac4f84759894e41521a0c45d0681148e10385228ad7140c2b5474b80c6398a385cdc700410d3e229834e8d3b01045184513813e144a2d2c4670b491a4e7cb80208c2b18e424380ac8bf70f347a8452389fe148a2c9c4671ff113b623e84890b6213b444f85a68a9f17ac2c94539827201b227bc0551ed9124672c8d9d039e30ca1f6c0f907da011c08b448b8496093c6d042fb88ce0bea230c47108b2105475d44418a1203ea21fc48f08fe169a202c09b02cd100e6218c4b049231021ffcd9d1a6e092c71243fd887201fc0a64383858a21e21a1c53f058a1802184cc1708420c3a0aec4630fdd00865eb8a7300420574184834307062a243938827085a117417081730eb2351402d884520fa21421c1ca8b06861854248848b109a153c6c987c3091611c400d862f0ff606ec0b987590876048c4458fb50f1e0a540d28db70b8a373a1a1ca8b102d0c265eb8a730042057430a839f08ba0d0c1ff84030b563f342d583ff07060e7c22e8539080a10bc08e847318461ad422086ad06120ff2202c383080a10b41cf845d08e61ad434d8f9f01621b7439d44058e761eec7cd87b288070e0c31787ac87ff0aec1c1839f08ba059c75e873b016210bc23986b50d363cf47cf853907fb2b7c3d94383873e117429f85fb0bc60c847de840505760b2c0b380b11e7a1ad4411833f086e10bc5378ebd0e850c861cf845d07fe100c23988f71d15057630a83210c5e1fac54587b5106a14fc16585ab02ba1804385870d0d3a13bc23983fd085e0e0c3a580b10db90c8630a83a7103a1c9c417415d887e117c53e402197ae05741908cf1090612445eb815d08c20c8429586150042006c06c8f3109ee05bc40944f78a3605bc3d880b90a7a33aa230c32102de203a190c77b0c2a1dbc190853d0ec90c8679880250026006c01083211d8e18543b9839f0ef6124424584830a561dfc3b281bb1ca237241e78173034a1ccc27b875c86431244245877b0c2a1dcc3b784610a9e11bc19044618b763372190cf9302e61cca0aeca7317ae18545fa8cfd02ba339c45d878282bb18545eb8a730e4e20745fa8cfd05c205ac0b788030ffe10b40ae87471f263514292844510163e3403184610d260c820aec16f19ce205c393816f0ffe200c29f842d061220c435a869b1f3e05743d687870b561bdc22086ac99fb1c9c6bb816f0ffe33f44014831885a3ce47a688309aef1c9c6bb4bf58e4e185429b8bf51aef1dcc3b88cfd88ba361c50b4bf597ea33c60b7880297eb1c9c22e86150a6e20740b787ff085a285c34d86b508e529ce5fa8a7302da3392673c5af0c1a184a45dc53f0ec917ee22e83431e8e22ec2fd86b507fe11ca3bfc7730a361dfa672c1750edd33763c18cdd0efd29ce5fa80210036)) (q (ReplayFast.packedGroup 6 0x178c416882b08be05cc4a1812310523efc7dd85ff156a2b047fd870c8beb178c37b87070cae17d22a3c05d082211641c5906e8623151c1884647852a243a321c20718251906320829d051e23aa320c9ef052623b231dc0cb0c3e088c2b7857102c6103c210812f02461baa175c2eb1bc629541018d728c6305cc3ab461f819640d436343ef87de383c6b682531c510fbe1f78d79049a38e22f6ccbb049e322a2cbc04d098e3c8a297c2e50a5d155622480a0815f0c74057453985c60b941c8802087270e447c28513072514be1718021078a0e4a28cc5191a0a37941278dd28a33146468682471bb1146612a82491a050bfe82482ff19fd14561248b308a0734e4281825304aa33fa281cd2304ae35e2275c0411d210b3e4b089e9059e27fa264c5af0c1107964b181e513c9052e03d814a80d3112c1398068896b0c041fc44af88721992256ced9018d12a622f85ec894f17a415c4487992235b41018dda87df09141248da0838b214c0b881c4866f0cdc1f78d4f040e315a1f7c209040a31da19bcc9f1af6080c6f442eb94aa081c1048d4c858f10dc2d7860d1dc108de28d85f0838b214c0b9816b10e1069e253803705d5034e04d80d2833f067c16282c71301067e52582c3138901a613682b880ab108c02a8069034e067c023818e833f111c0cf8158834f03b4078814d02a6011c0d3833d03d6089a0cfc3db204d02be0e4821108f101a607680f10846067c56e8ba11f6a01542548453088e0db419b84ad046e0c745d680ed01e22b741f78b53174200dc229844706da0cdc06d84af1762121c5d78069038a06f40f080af1675071656e85d102a62e2c09d81c511dd121e1f78b531eba00042598b3b06ca121c3e844b3812e070410181fa895f036c2658365167607040578baf096214ba256c0f10846067c7da80550952114c223836d032a03c47fb8bb2833f3ed4211805501e2114c223836d01da0cdc0cf83ab01e2114c223836d07662a740b78ab301962722254c0f108a6111c1b680ed066e2bfc5658afd0636067e11b8ab3075a032c549816f13810156211844701e203b42298fb500aa0cdc1b6819f095a2bfc5658b0715fa0d4c25444ad8846015407680f1066e067c229844706da3ed40ca80db00d215f42568ba115ba2eb418e8236895b12b456d8ba3063e08da256c4a915c20c6411b44a9863608de546881902e605bc49c89bb1dd20532034c19517522b945d98bc1006e1d6418d8691151a18c4313817300d2000c054419f81e2111c111855b01da15e42b68f5d0aee00040cf84bd0ca201140ac419f961a2ea45a68ae517662f145db82030636073c79540558846111c07880ed08a60f6c7da8a5700aa0dc42bb84bb067a3b24181405584463a3c07680f100aa08dc0cf84ad000212a410382fd84062d0211bc45307be0f6c2b78577096a12b417e83050a2a0044275405584463a3c07880ed0d9a015419e83ef0afa08da256c3db01e2114c223837101da02b423f879305f912a65658b0715d608143668b0d039e15f458144a388de11b42aa447980563b7a23ad0390ba911860b988d286d710cc2114365896e078427c433382762422196c437066d07de6fa8caf04063622016c04d0d0e0c7c01681f6853324144f1829914690bfe6bc82471ad90bbe2078ebf09661772150ce93029908e68008530832b06543d88bae846f2d5c5a681c115c907964f582cd12ad06ae5918bbd07ca2e9a0cfc3db0822101c76e8fe100860cf20cac3550f1d05de1ac8772826b1054203815281ef07940cf408f82a6045a000c001165a03dc30c808f15aa000459680f71e322c6401681bd03a607740f08b5116b62d8c02684c7026a2d7c18e85390c3e185c0d5825d04be06845ac4135800239e459640f780022cb4209840716da03dc09a81dd03c2176a09ac001200a2cb207bc001165a03dc5ad813516c604e625b8276826b2c640008b2d01ee2d6c0ee8e8f16be0f940478415080e05342088407011e136419d8ad516be0c741ed8135127903de0478ad5163200b40008b2d07b61054203828d0272054407b81bd03a607845a88b63009a131c24f906316be042418b87a881ef023c56a813900022cb41ed8e8f16be0f9447881c503a22d4459f8b62811f00042c78b2c80db13042ed405587b61f640c7403d87b60f84017c1450fbd00065b7823700022d6c22983dd07c2111c2e88b6305fe00bc5b3803d00da2d842b180f700ca023c0e181cf16a22b540c080550086009c0ba8aef06e202841ab80ed111103de0178238811f12b40ca406d805e2d9c5b7858115de08240008b5b16de183c130823708aa0f7c1f080650d9a0a941218b59057205bc12682d512cd00f60178b6700022d6c5b785d116c60bfc11b84ad02ee2d7c01e80f70b020984036808f0a3e06565b482a081ef2d7c16f8b6716c6114c1ed8411088e101c5b0833506d60c641a98ab9144a0bac55a85190d1e165a017c00116b62dbc2e88b6305fe08dc256802f0af2183c298826106a203dc5af808f16c20c6450082ea811f00045ad8b6f05fe08dc25681950d1e1924367905109c62c6418b831d011e2b520cac2ef11420bac58c8ad5062e023e0f480f3028a023a07bcb6f0af20984298802f00022d6c17f8237095a115420984bb06ca14b45b0850316d6182c2b084df0d96190c0ca824d01ed) (q (ReplayFast.packedGroup 6 0x1d3c2db89730dba02c43cd87991f7e41dc0658a270bfe06d430f8a2e86630c9c198842294ab183c6ad44df838e137a38ac17502de1c523d4c2250f52089a0fdcce119b207ec674421d843a34ec10b8cc8843b08741088cca835303cc5fd41058352307c7518104949f2bc45974a4b9f062d3a32dcb4f0cb62c3a521cda11cbe08246614a41885e3d2a51ac021078614e2506c6f10e2127fe14484cd899a3dd22a0c5411e6d24061db89fe914b186c07f90208d1f1a3c2ee489d85c60b8419a407780ee22921e3c3b51e990bc61e382f08ce710dc48041cb9b2e38cc0e58c2c88eb079c206440b8816107c0a941b588ba116c2ff405f836a3e0402f847d0b6211d20d9c1b503661224506435f92d6167444e87068233047c3398e8680fb01f403a8119004e08f4145423f847e0d7a030c5b300c20a22518c0871471289626681b6942b3c7c35a49ff8a762202475c3b711d527c61d48aa493d739ac1d984db200524062d88ef88b4b169448045418d761b8c3dd40e78ac21502044c31b01cd010e02180888c930a9c32441fd8b5a07f20b4c12f02d11bb609186ec8fa3007c3e842f39a420bca2cbc1c90b2d1f363d687cc899b16c42664547882e151a23cc1c908f100b60e4802c877b11ac1de46e1819640d4370497d990608246ad471b87521c6a4abc95702e625f24abc957126927a60b888aa93cb10ec2a149e3884e3dba4e4c16d0e45271e0c281830e7501861ed843300c126265078f431f0d260621985d487fb11ac1418c24819f048c76083fd019d25f60b888be92c705cc471495782ea219a232c9b702da22fa214c3b5075e2a321f3c1e90bb90ba623282e90852167476983e691770b6415c438d8a3a14844e4401b9176006c1c648bb871a22ec005801900a221324a1c03f1e1d24f65338edb1269247e49b88ef94d20a4c54048ed91da23ba34bc30905aa1cec7c2816686b71a5c32b835a815704145f2824b01551b1e2c882c10d8d241621a81111df923de2088ed487d7118c1f54191832218e2321cbd30c862ff2478cbcd17b608145e748ed91da08141018cb891df37f463f82091aad23b66cc820718c123ae1d688b691b70eac1cf8a8e85db00c417648bb802a3c12020c0411175054620a815091a700440118116906b20d426b48c989724162269c4d319e6143a45dc08d1429014e0298056913f01047e540fd81fa3a4a421c04d108522660cd8e9108fe3c2232cc44b0cb122562258ea08d1b290c0d28a76861b10dc818868d061922262358fee91073e542d34789863a1e2243cc00b08fa06da429c43b0555168e0d981b5002a2e721b5c3db06d5037e04a80dd01bd137e26384de83fb168c0fe4851891241ea1aec47106b921363368162899f133c2ac462d812a18b2422c8830bed210e015806a906b102c2ea462d805603743164035806a3a347ad4541863e150201ac03515f518b67b3862d015103be02880ee9063051479f47898f122282073c0e706aa3a5a077c0ef011520b618c835509423a5a06fc49d06b2037a05bc9ad14822a5a05ac4a10a8102ce05b80b5016602e445c40b790e226c405b897e9057237446f82e911b51846240861090533de44d748278a7e2982411c5e320f1179e2f3896a903b0b2c4b5481998be093464547fb8ff6147428f8a9e8ff72abc2908a9c8ff3297c1748a5c8e1702e429e83808da30dc407a83491d25099e127825504cd19ce38486730da114be01080cb0a5e1c2a3f7c00d0fdd1fd648f82e912411fbe1a48ef6862714e418942ed89420bb21c4c0f107111f7e2b087de8fd7072481f473b8bd21cea0d3c359034d0bbe21082ee869f113c1a740d581e20352051c02b01451f863d68e94899b12242664541839215021d8c60d07611f5e04c87d68fbf085c73741a980c606a23ecce6906791f461a48c2685433b0415047c387963a7a30fcd871f3d0a8609186bf054112d617182e50c3d0bc6178836e87ef0fdc25a467f810a3062161c67f058626223e0c021078a14e2381c4f30f511696823870282d311c40b445498a923e2a0b4c5b302d1119e1ed85a508ce179673e85e48f6b0f1c3da43218a7e0c843fa47bb8a361b7a3c6c0270f1e1e343fc47b589e63f923c6c1a50f191ec62d0852c8f53020c1e69030850b0abc15982848f430184144467f858a19fa3c9c45306e51e3e3e08719004d01be2728f2100dd0dfe29f837e870b103c21085d486870b1429f8343070a3d5a0b4c1690a8e108a15fc2dd057e0d0a3acc2c51a321b1e1478c1c85870b0c15e89aa8cff0b0451f897c8c9316cc44a450b80c20a1a092c12500e6054a179c36f06e20bcc28540618846064403042218cfa19fc73d84e704410fae76983ea8ad31b1c2b443a5874a192239dc2d505711bb6079814c8c6f131431b45538912123c2a946e1819639b22b3c3ad0acd1b7e1d68564819f3c0406780268d9b0b540b343818aca1b7c370869b0cae3a241c044398872020c7d546c789b212ba186c30d0ab11a862d587e08d1f175c2d685a68cf33f0413e4665854e16cc62c46518896115c1b6464b908a210c013464981723b3a25bc5371f0d01b625b806c8c3f0e6401045ff95361d3c0b789c70c3e2b2452785ff158d187e30f89c702de2a6a30fc61f04f2250a30fc173153512be04184ae8bff17fc29b853b0a7e2b1430f8ac08bff) (ReplayFast.packedGroup 6 0x6147ed42bf82de0afc0b98259045e05fc0c0837f0e2a1e043988ef10c1a1bc43ad87690ec60b84032437f8306061439d82bf02ea05cc11b82590046004400f80190eae1cb47628a051dde192c412883306fb16741a042bf857e3b1412c82370bc605d40b9816f08be08bc196859d04fa1bd43788a0d0f0e1cc431d812f1d761d3439c82bb1ead0cb63788750857f08dc12c86c7057d0b8e16088ae857f05d40b9816f045e008c008801f00321c7c76387410c76281436e8ec50fda1eac3f480b106fe1fc211bc1730eaa0964117849709261234242816f02ea1df439482371d7a18bc31d82bb0fee1ef441c828f0b560afa170c1a503123522168c4350c35096612c82e2845f08bc1718259045f05bc1688183030a0cb43bc87b90e7608bc30782e1058a18bc45787f2865b0b440c180230022007c0c2801902e60cb439d84a70e620aec16980651d8e147414786ef0b2a167421a8776865b05d40b982d108be008c008801f0032183c19687810eae1cb43c786dd140e02c441e83a70a7a019428e8380865b05cc168845f05c20cb43b1862f0f560574314859506f90cb61628c1d07050b8624b817f090a0614146829d051e0fbc17f85a707e205bc6a2832d0e610b463ee82e1108e125c2498183091a12140c2873b046e183c3de8551058a14ec71e82d10eb21fda1bec739086a1eda196c181030a1d040978a5885cb05cc39842e382de1d9a170c16f0ef90b260b9874084ef07245f5425980b605cc39e42378306061439d884e845f060c0c2873b109506d614788ae818b122c7068cfe804b11f4797402194ca008402d899702de2992010c173122d004e012801300420314543822f0bfe210440f842d0591009601280c5150e0b846a28a5b05c235140128259046d0086062802105c20b9417183c3144603b4196401387c6004c0da8537018a2a1c117845b04ee206c4178e2b1cd61aec37187970ac909de21383e3002608bc164882106821f6c2ce884880270314543802100260b9413b42c9836a14dc79b83ad0d761b8c7d98064804b009440582c90f9506d6062853901e212d2012c22f101e03145438803004a1d1c2178f370d6e195c409851b03690b260128747018a2a1c401802100260b941f181030dce1ffc13bc437144603b47d54025892a120c0628a871006008423682e1002600947c98d45048610e440587cb0ffe3e34373834104ae093c12a8d6104ee381a12cc17308ba096473586c10d0a1cfc062802102de1ccc7dd80cb02ce04bc15d905f0e850966062802105ca0b2479b842f02de09643a442c98d761b8c16481730e910b260628021086e0f0c51a889d0a6e13642b3425997f21cca11bc22f0ea6203a117c237045e0314349852f1f1d08de11b822f0042031438c86930a5e0f1423682e1150e09647c98d4505b21f9c4018f8d075638ec164876e84b308bc3a34237845e031439387fe845f0314349852f0e4e08bc0b78770845f0314349852f045e05bc3c1422f818a08bc349852f150e20da117c1730042031438c82c5085a1f0429b86930a5e11b422e83ab02de220439985ab1f261daa066c42d1e69031606680c50e261d1a0dac45f004211b417082e50f3a16542f785e10efd0336062817114d9031606280cd19ca1c5a066cf91107603161708d45087600842368f9307ba0b8c09180cd1d76016c2118719057603142d481b502ea202c4098463084e187c48083b5075e203c3ff8bbf100506d60ba8816818b186c397872b0e42057439240a782be1f5a032c0a700ca05d406285f9111a09e43cd40c5814e16dc435817500c9029e0538ed10f22019405385f902e6240c39b873505aa12b2053c79f08be029c0da84270b3a01940b9816f0f32031446882d711ea08bc07f8eef11f60b5418481670a6e02c406588fd142a0cfa117c0a7051e05bc0b988d1084e09641178696818b0df40da879f014e1674032816f084e020c32687610ebe08dc777846b079203fc085810f01ea3c4c7fe80b1018a1a8c322844312ca25c434d86fb1a3a17c44ba85170f8639a43814237836a029c2ce864d02de109c4b7823701fe043c789843909ce2a144b8423782de117c053859d0c9a020c0b98799084e2fec0ac84490dc211cc35b8657046e1c0c4ba46e1875a0e7c4ba8f0312e119360b9816f04f21e621bec1b50f3e029c2ce806502e605bc3cc837d12da09e447c437d836a1e7c053859d00ca05cc0b7879906821e8c46888fb1dde03fc789864d06121b8435184430a6e23f434d837c8f471e7c05381b50b3a0d04032817302de1e6422f87a308d609e4777907101fe3bec789897109ce1adc7a747a384f225ba3ccc5f90f4a1e8c481897920ee3efc51683411451029e05380648b370f342cd45f980ca17e40da817302de218c3cc885490c7218c31788d090c717e476881b490ab3b4447a479985821e7c2c887070e1e195c342879920be23ca3ccc45f0bf206d421a859504f917e603285f910aa18bc0b988f50f3223ca42ac5f90f2316dc58480648bf31e7c2fc85b712ce17e42db85e300ca05748108a6b12d117e63cf85f90c5e019402d815d02ea22122fccebd057618bc032879f0bc617e40ae805a8bf317e429786dd01961e445018a1320ee218c508479b80ca05cc0ba88548f3305743cf461f88be3ee20dac065036a05cc47f41b580ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2662009c01309590a8600982a0891f004c799407d802601f2067c013019d0d76009835c891b004c426448b80261b42242c0130bc9119e00984668907004c6104473802619c2236c01320ed1176009866c8763004c1d84443802613521a5c013069510de009855685f3004c17c442d80263eda063c013018d0fe60098ee887ef004c2a543f380263a4a1eec0130d4d0f5600985b887a7004c74243c3802639f20e7c0130931073641f9015040a25f20e5c1cb078607340e78c1487873ad46bc40fd8026051407e438d8c160e1c1cb43838c820a4414d829f12390166009846b0fa1009e009841b082a01647408026870312e4816437f8c1e0fba1b5c35f166a2e541268b7286bf0d7c28a8b4886bf09141298b7e865b2e6c5a7824517090cae3078a551b4231946c28d8f17ee025c2558088864f10ec2ed43239e4a18bc121873a860b0c1464d824d19090c161228253191d0c066d0820319850bc665b8d97040637ea10dc21b1bca09146ec421b84a609346e9419f85e20abc62a82f10602333c1828d711ade088c59b8b350a26067c30a80ad1f0a35cc50e8d3f08fe123c2888d7506ae086c3bf82b30b3e169c3798a3a86030c146b88d6f04460c0417843058b0235e2180c301016201941cd8513060a35d41ca837b1af215e46b98a1d149a148452843058ae235e2180c2131a9a086410f8d3f09a635d2178c06505d6067e2bc8d78816f067c05b42e59e4a0ab47604181871a0602171c48f11050afe15f82e31c16093c71a42e3857e09541238e2285c31e7408b42c9848e322a15fcd351a2e092468f40a7898e029a132c4331f2a2f8c12cc32706d508de5c68251163d08be222815883f307e4677422b838235620fcccfb040e30ea0e0cd9b040e318a0d4c209160106064ee851f139504666b18d8d049235c2059c7cd01f5022e6f38e37040e3272011c03f1f9d007e764836e8033004c4f086bf1f6d004601187c900221d1400c876d011602cc3c3801f102102ce40886a308563b14404408b804600643b680110e8a10bc408845f11a605c439181190c76201405986b50dea3d3c19f87fd10020fcc17885951fb9007e31787e50116007a08cc81102e21c8c08c86b5016702cc31787e482332034217881108be29047358f37074e1ff44008805068a164a059c0b301171ebc165808a81671e1c00fc96b01150066011801102d61d12008c0230f92204408c8011003210ec7d6845f02fe061400f876d01660bfc3068679102902ce01187c9102204640088019092e05fc242818501fe044440485a7084e0fbc30683eb1029007e75e8543138e0aec07f8111102a0d7c40440118032008c21d88110f922034008801f0e461db41db80b30a8504662ca8236803f008c4e480118022124c242801f0a5a222200fc0230f92006424b817f090a06140fc888f0de5004601187c910220064402801f101a0e9c24b817f002212140c280b30de62af42d383d51f2a287c05cceef060102ce07f81a88117271c40a401f8032008c21d88110f92125c242801f0a8603fc08888090b4e167450486450df6404440a860d1d85007e0118805003210ec7d687c90926007c0c0848d030a1db4045878b1fae13d411188150d3e1ebc26180b30ab214fc403408b823e2044148808b1dea205408c87ae811705fc0c0818509b215fc27987fd085a0e8c6b88e09171236cc0e08265064500660118fad0f920aa43c5822b01720064115822f011502e6115808b00460aa43c5828d102208bc3b68fad0f5e046440a85e90a910066402876d02fe007c0c0818500321ebc06c81a50172332466b824b198d08ae07f802305521e2c14688110f920444404859d14121aac3378fc900c9022e01182a90f92022c0fc88110926121429680ff101a04444048427141208ac27388890d6e20141d38f4a83f303fc406881110020eb40d4c1111012283c3528a088117008c40682a9087620443e48493002212140458259035217442e682e10b3a20240fc83f9100214ac1958eea8353008c408843b0552022c12c880d0f16124c0bf80110302121415f84af100a0e9c08283c903522004295833b0a360c144828490857f0aa41154259901a1e2c22f817f0302123424287fd09f20ecc26d8fa3020a146c400822b0dda0efc3b687af0c3a2012045c023101a0aa43c5843b10221f24008848d090a006412c82bf0ffa13e404583f70766136c07988090b3a393215fc2a9010608aa12cc14300462034154843b1022125c24984850b9617042e685a704b2020c7e281f907a620042958eea84b31e2c00880190ffa022c1d984db01e6393a11bc59d086a2022117c0231f5a20443e48497090a3b1475e88090b4e0aec2ce82e10c1a20540c1c5e72021008e011822f05920afc07f823704b20cb4213859d07d6060a164c259051e08dc1718023030608be0b782e48307019415f8023046e0964117849702fe121408885a702de1e043bb843b0c1a16bc1638fd719ce167452186d30ba9008e11b82590306061439d82c9051e008c171863080470964164828f030a060c39d82bf01fe08dc22f8ebd02220aec0ba88af00260a3c12e80230022007c00c872d0c96222c2ce878d04420b72164c18503061cec15f80ff046e096400f801905920cb482e84270b3a0fac7c442c98c5e0b22196c13302220cb43f842e182fe) (ReplayFast.packedGroup 6 0xb1c5338a690bc63b44531842707b2117c0328a530dee1abc38383070cae401c28b85210a3a297c010846b07ea1c0c08942d388763b4415682d30b660a9c29281271e1a133414342d382b60b620d2c2c702b601c4032816b12220d6c16981a486b716bc7688a63134e288430685370042109c53389890a820e9c52f809114c1069603285e9058e299c21d8ed108be28dc0d280210a3a0f141ad8531012229841d3870a86b7019428e82c71da2298c213842d0a7a29844448a5f1e6e0eb435b86bb06b61b8c2b487f8885b147421389890a822eec1d38a5f19ee29821e2c02114ce14742d7846f14c6109c29b860510a228ac2a08bc107fa297a0d2c2c7146e0ab41578a5308760044673860d1fae0ec44f687e30c3206946a48dad0406081411d8cbc85f7186483285d6858f0bec163815b02690b1e1e2846d058d0d7608a83db085a123402e835c858f016c0ba82c688db004416a8012878b016c255805b08da117c03281730c5e12d217dc16f01dd08860b98220852b045417d422182e2226a09ac0ef0442019414a83c514ce124453482d50b5e288434a860d0a6e008406581351135032e16a80ca8923299c529805b08b6124444d8a37103a1c1c32b90070a4214742568a5e892305c448843c580b60f1424884ab08b605cc25ac05b121e16445aa87070cae401c28e855f095b028401043c580b60f14255c1731231124602d846d82e6246a1e2c05b05aa16bc51086950c1a14dc0108989076e032c163c17310b10a5602d8a6302e62452110c62f01dd04d61db898881df004409a8221024e16cc21d82a7050a0b1c2ca8435132a0a54436871d024a3a642928477131e01ec07f83dd0dce03ba163c1350442049c2d982a7050a01c4153843b024e0044768871d024a3a642928477132a263c03d83dd068203be4c883c501de406214ac175131904d609a822191aa05cc4c6413580e23b444c68065132a08840108295133604d44cc809113260e9c4c4853d12f50a5616389988443265422d898d131611b42ca8221133618a44cc422188da088c4ac898d13160a5409a8595132a116c2d7860d1dde1a544bd80ff05760694110877488db26340088999058e266c2d7843b0c1a1a5415683b0858f01944c585910bc61c1c32b8f1b132211ac22f85910c521c1c386859509ce195c2778435200e265428b8427141e0e6c1b7900b02b104d60328991026a12441634135931600841d6898d0bd211bc4cc817510da04d44bd82bd02e60b7446a86831da213bc5078994852f0af429e82dd1d623e1a09ac011051a0a5414b895911aa020421d8ed11dda04d409289950b3e26244bd834d0a7a264a163c98d0bd226444c5860d099215247c582bb132614dc4cc82c7052a0a5c4ac8fd711a90b1e37782dd0b2a19f4163869b142e263a210c49d098e072427043bfa00a05621cbce790cfe3a421a3cf3b06dd0ca62bb85790bad04be2508319098a403a063c4a1063a165a061cc91189a093c661401980223b4423481590032103c210812f01861604111857f0dd5030e008801308d2056400c8161025e108420f840f13c23b4405080f504463cfc15584f315a60592050c9e1002211c477780c7085a030c1a480a1056e1dfa14ccaa70b3a2a8a089c113146e29745348a5306522982063c01108da3bbc78a83510ab601941119005072e0a6475985770c5e0aac063803f008e072a063c01108da18bc1558eef200a3c541a88471018e045c24682b107c203b41b481cb85e2072c186878917c22fdc1018c08861b37c465582031b090a66777806504464014008846d1e2a11ac1e5863b06de287400f83470a26031c24680ed05aa0a64476856f0ab20c3423e8302872f3bbc0328223200a004423583cb0c7615e42b88a1d003e144c06388ed05333bbc802801108da0b5431782ab05d60e0c14c8397104e247a1cbc1730c8e23a21bcc39706f20f2c00883c508710de61cb83bf06f210e621c816b02de24d221cc8e302e626da1bcc46b1da2088c77f8379136e277c4d489d912c20b0478986ab086f1a143ba437982de2ac45538a7f155616ac166811f07b2109c78986a309ce1e1c35686b70c020de450743c59da211ac0938525054e11dc74c80730fde0f721dfc3710c760e5e4e5816f153d0dc61e28011068a11ac4448527064714a421b423992660dc44a883bf11c20b5411c83098612032e0b38f850196129c1cb8322877f05bc499437192660dc40b788e086e324cc31787f30582242c4a7881d0e1e1a1482f8020847305d4432409188d622241df83450122141411c409188d622241df8283145623da024ced1092a183c0b688bd155e16bc2378021002210ec55480491dde11ac2ce80ff0216282427386450d6e1bec507839b0be2145c772837109161b14229809d01220f72024c021155e2aa42ce8427092a05b445e8a9d06822a4c02480ff021e282421c84e7150a2a92024c021155e2aa42ce849502da22f454e83411526020c21d8ef1143e05344fc85cb0ba201942988f270ff606240248d9a892b125424bc2790c1d12564da860f04f216bc21d8495024e0a9c0ba887b05a616ec78681251eda0a2224ac60f04f227743f98497092a12667788226892f261c15e80ff022200844eb828f14123b2c355449582ea21ea10dc21b1a9635641248d4c8927080c18244918a42)) (q (ReplayFast.packedGroup 6 0xcec08483df07c2104c20a806505660ab412180010512081c0e98afd15d218641f28b0a825300141ed833b021204a451981aa82530f6c1f0808f808a045c1df8415080e163c0a94005877e00145c88b7b0026078c1248f191779001600281d3033200040098065200a18641038550800b00140948045077e0f6c1f08415080e023a002c129077e077c1ce81e7000904a62c78453088e0f6c19d810906e60efc0948413082a0a1c1ed833b0212004c8328557170e2bd456c8b1b171e0d6418e81031271155e2ab82930abe1564579455f848e097c58b455987b60cec0848b7715ae2de41ac831d1271155e1ed833b0212155c2ac8103048e1fd45bb455987b60cec0848b1d16422b341ac831d1505155e1ed833b02122bf457481030fe90efe0ee8447077d0cee73c833a8aa32ba4585824f15e50cee20884070b1e419419d454583c2177229dcb4d169e1162037cd5d166601ba278c5bd09e2135a251c3dd087601da236cf25091e059a202d05b07b90ff618f831b19490fe61ba86f887733aec202845c87473a440cd800f1d550d8e7728545053d04be2b0812e806b080c01a435f8b6220d200fc46b003d031e01880c6868f020c7fa427184e23c2a0c2c1850b1a073a193c3f902463aec15682a086470044372430589460ff2171ce8f068d0b2618d8354853f0d14191426193ce05cc47340998a0202647f942358fe60a4c11c41e396f6091c59141c1859231220bbc2e304010556540816f13550546149829d1db623bc4118a7a828f32441238c4c8253101c0a8411997862ee45878ae702ee2eaa04dc1e309d502562d9832680e70a0c0378249060a01ca01bc06f04920c141468037051a1bcc0ab835f119501ce1468037843600dc0e0406f851a1bcc037803f060a02540768073013604a408b801908da0dfa04dc30500ca01bc04a8073051a1bcc1af8157013610cc78a803702aa344204dc30500de025403980ed051a04647a0809b070607b43d9409b80de0254076830500e604647a0828d0de600fc1af80110b661be402985d903da026c1134119851a051c14e829b051e233c08c88d6828f0a3446c8293053e26744ae811983da1be2039c0ed051a1bcc0a3808120d201cc6af86491e82037416d895c81bb0a6c148899c80e70a3400886f3028e41a40398081007e089c04d853518b1026e1d8857d07720b6204ac28d0de6055c032835f04520ca404a406f860a0a34037811901362fb409d80eb01ba21740e2828f0c5e216a06ec305051a026c6b6840d064e15f4114409b80de026c07a406f851a1bcc0ab835f00ca026c1828bed00de15ec04ac8cb1a2101be14686f30276333411a80dd012a00ac01b8d6704c21d74310862b01520d441b1851f06b2359411c8d61021e107418b806e813701941d1809b051a1bcc1af851311ca167a1d1c28d006e34421b1c6f306a20d641ab8d6112260462182c065048a094c1468235041200dc71142838506094c1228b8085072d2c1248b32846b0c1429d403786d61bcc0ab8557074609245998c530aa2115c1948a3d0a623ffc1b18d6506a20a0c1b08d61023200dc31b82351ad10e8e2ab86f318c60dac0ab8b4b0aa2115c2ac82af0436025c1f78b4b0aa2115c3798c6302ae0dac7fb857906d20d8451e82291b0604641d18d948ab32d2c46582b88aaf1bcc032815706d6094c12284931702232c6ec455186d61bcc2cf85e906520dfa2a5cb97049a2cda291cbb516ca2e942918b048a9337d463c83591bd514fe15483268a7b175c42985d48a77314c1248c628773023437c435586aa0ee2295c3550c6d0f561ea861283b709345e8413f83b6064a02bcf3f027e015a1d1c0db10590e7e0b9839f12720e8c4a0439f87560e7c49d45298a5614a229ccd5b1a1e095c70241b384da06ca297c0130a5e40da259c5390a7609346ed8c91181e12cc6d8453b9c0a330c6e884b3186914e6713824d1cc114ce20387ad0ba914be5a6824d178d0d9e5c28b4f049a2f221b0c36706c108de11b8b3c84e709cc15544f982de2b8a062c0c51ada13e4714452b8a5635f41278d5e8a57095c1258e108a53344c67a824d1a49149e71f8d7f04ae349a27ac4f51b1a358c1278cf889eb13d470c824b1a5914566c78d2f0496386a288cd8f1caa095c69744f984ae346a27ac24d04ae3452279c3af075a22f226ac4d513e222f2270c4e1076e0ed44e044e190e60ecc43d44d989aa05bc1db83a710ed13561db83a71171134e2698955074e2a62269c95515391336362816f099a27041d189d0899b0ecc1d389bc89933e9430d816d1365130e0b782c2896b351c676824f1a7912b6009817302e2186c41188c0895705ac11c449182e6237a246c7fb02de0602216c3c51aa6082463d43c5840a081c62e435b9bc238c41038c968663376c1268e04860f15d4307425b9de6096a169d01d050d0b1e46583368443168425d8532834b37446a4824d1b6104d67eb822482273b447d240ef84460aaa038c5af1441016e25f902b20720cc2010c46304f9004e163807101de18bc5338a5300ca016c22f89110442004c15d82d514d2044c4b58a630e0e006432b900d0041004e03880ef058e016c48882210022004c09a4113858e01c407780650c5e12445344071858e056c0b5807112220694169843b1da2044c2d982a70a4a049c78689fe8227) (q (ReplayFast.packedGroup 6 0xd3c1c380f48473004c0ab846b05d6123406b822b046709540fc42318afa183a0b1c54702c507de1ab8548833b067420141f38506152c5ba40f7808a03dc4c085d50292045a0e4c68d13e501be129824900dd06760ce8c8f048e326a0cec255049e32120c5cc8718ce1f545e8417b8f9a18f2061c0c3033905ae30781cc814b07dc11882090149035e06b82031bfe095c6854129837a028c18e82df002605ec0f984e30b321b2436586cf08f61a2c31285010f8e2284820835103a6336c6e083891b91028e18e8128807737fc01d8d0b0cd212040228e79200a407c6fb81dd014609246eb8705012a1e74787403b9cf237b412a824f1bc6375c04d8c0503ba3a9c1d18df704ba09b401d8da90d12131c0e486171ed5035e03382571892081461f40679902081465d404d8026317c0c6818903d207540f588f118da32cc026806701b608e4114855b0f9d019e0f488f103aa31b402681eb1966131c0098c5f0316062406b816b046608e434386530c4a05cc0334239842208a42b98cb88467004c0ca80d105ae21c20b5c01302b605bc0e282a301a1035e02680f118721f5c06b86530c4a05ac033423198b632bc1028c7883eb08e42558173136907ce18e84a114020bb20f1c19502de060a0efc39f11b6075e49789ae837f0bac0098b9317220acc4bb8157119504d62e2840c822b0c0470240d181a207140ca82d501a21c8c5448115077211b42d2873a821313a40e740d180ca042445f8135117a3fb437f84ef0d52034407f81111412186a068c8bd032a09e4762861b084e3d2c7a9839b11d6404c26a82e71cce03447394135826a065208ac1c500da06540df88b708d6226c0ac81150c3622fc215859d0c8a2a2437d80651fda22f20dfc06d038a22fc0df80131d8a186c215859d0c8a1bec0e1cab700c906fe0ca842f022a226c30d842b09ce1adc5448f37117906d622b844b108a2252065c0cb045106860c481a0835732dc63281c318e1053621d900509d6053205ac31f0169018e0ba80628213042445f41a7856a1f820d1cd53078a36420d0cd971a9207245fb40c38186081c72f8e25049e34da0cecddb1a1e093c70241998bda31220cac0631181063e4dc80211365060e031887e82ff004424182a70a79037e08380df085a081c13b8d3a82f311a41fd4169943614f209ecd9f1c06080c66041079a8636440e48bf281bf317462781c911e102966a8820718b501ae2c782050062029462784f711da01ac112820501e603b462d8c370fbe1b5c0ce8098814b01ac102849d044e08942ad80ed020e30da035c06b040a075c62781bd09fe127426f81070d9230dc33a80ed014a1f3c00181fe814b081410888ed045215c4632406b840a156c2b18c5b01e608a2018c2eb06b600242c786428013028c09e82eb001200c41038da303a6066c23e863901be337a018cc6903a6066c43c8e908013028c09e803105be12740bc84c7009a1f5408087d300d631d427f820d03e6324c00982ad00123212035c0a3027a01340e4831d0062081c0d380a50d221fac3138ddf00d6022c06d906a827b0bac09e82071cf2377209ec2eb1cf23252080c6550d66193c345831d1142147c21040a385d6378c64c817b012e004c2c78e790c8638b418e802b05be128409e8e350c323c640de81d31a3e36d402681690c9e028c345810105d905a602684c702f61f4c343825d03ea06847058009846208cc004413d9cf238b425080130b2a04f4802819b1d22347c15f847d001600ec1d1868904ba185c3e981b71b6904f618e81bd03a636d4094c4c709c6029618e86cb0d9e1a2c31288a1014a210a08ec4a1093e127472340cf83ba1512047c1ed07cd00862ce802080db01b4031886880db071442b886710b22174544823900da186c2ce808f05ae216a047c2bd051e3f9c032406d90ce071422f85af182e14dc42e8a89047217a442c846f10ae1c441ed846908661dfc0b4885b057a417c34086830dc613bc3dd8e6b10c2217c14a830506921174339406380c618bc03681c480c701b403188ab02e6216a031c06d0026023c42e88bf1046186c762806d10ba004c45f88230c3601942f18293023a004407f8063103a224a031c45f085e1c1c384870d0cae18fc2779017095204f429088bd00c622dc17c87b511723d3c45a408f80da004c0b982c1036a219a036c0110026023c094806d10fa41740918ebd0dba22cc15d82ad056202c42d5828f112e0b743ac867d0d06233434d878709de0d0c30088c70a6e3b8c78083dd019e230c06683bd118901b600985e300da004c08490110e021a1437a87870d3604a422f8629011e0044437843b02463af436e82bb016222441a182dd115a0a347718f0107ba150a094c08f002621c445f905d1d7a042445582bb0305023e009816f117e042480886f5011e1e1c74388aa821316542ce82d0811f05bc45f85e3002601b615384771d522292002c3db067604241df8005011e054c229844706e617fc094844d0822104c20a840707ae0f3c02a839900da132c1b2406d882a101c2088413089a0cec1ed8109011e0014229844706e617fc09483bf02a60f5c02a83cf073205fc1ef81bf00da0fdc307415387b6114c22383730bfe04a420984070b02068a094c19515fa2c1c1a98afe811f03240c74005831e03241ed83e1011e04a400283bf07b6) (ReplayFast.packedGroup 6 0x54c08f418f80261b0435d86850dc6417c15d8065096e28820a9c16f00ca0a5c4c2414d87660e9c4df811f895e273a058c29b051e257c78689a480f305bc058405182de014403c80b19da2276203cc43b0022016e1938ed10e9d014621d8011019601e405884711d7a048c36e8ed105620cec4f2879502ae01441ee809d08b2104c1ef85db2036016c0a9410780ca05bc2bc82c305b22be416340b1822601e6306843b02de004406583271da2276c22f85e3020a269416087850c521c3c2ca868505aa1dd44af40499e263d4c07f82e71fa1010e00880431da210ec19380b10196019403c860f009211bc2f4811f13661264085810f020e0244551814d068e104473483490b3d05361d389e315223d2c35a869b074a291a083c0490a3a183c22f80cb002617fc298810713c62a4479b86b70cae3fb42ca82d51f4627da083c08302da1c740a689f70312041a0b6c1411e4e177c252411f8026167481186ff09de1aa45078f1301fe3bbc80484af09a501e6032801100863b4421d83270162032c009860d020a047c2ce80790be2404455b8517154211ac77783cb143a1f0c0858453089e0f741f9848b024a04d4817411f88be00441938013155a26cc53d85e31d0e17d4383870d0a2e148432b84ef0bfe17cc2358eef07ea042c14c82f51e9e2a42082ced10876049c15385b31e1a0b4c0928a2480f31bfc35486f50f0e16747898f5301fe11dc77786d9105201e47438a9706822a8203cca75068229da021c0b10196004c02180791d7a3b4415d81050c1a06540b6862f1d7a0aec768845f023e063c54b86d514e9063e1da8f4d06821adc27386571e26404407f8eef1541047e4f1845f023d05b64f1845f0b2a167404a811f955a29ec54885e30b5622c2082c49700f10346187860e80f302c400980790b2a167416e40798162117c02180790c1a012480980d1023e041435b411f9cd605b445a410580f218340588657032217c2068c45f135a0b3473589b30d6e10d432b859500ff3fb40324079808602c422f819500f210d42ca8105135a26e41da8c2b1e9901e60ca816d002626b40c783b50a1a3d32021c0b10876032c009811f01a209a4438899d024e025415385b30a4a01e403f80871f9609e43078343022211a46a28feb04ca010c4d783af046d09e603f80b108de183424a83b7059a26cc08884691fd60992134c2791da2034405880130c1e0654134905d14f62a04822802084d300441d783a920ba29dc13e8a7881a3047c058843b0196004c12e80d1060e183c1348123114e089213ec46b069509a622f801313720d0c21a8d451fd6165417389af04fa0ebc37f869904d201921a1c9b3031e167437f84ef0d52283c7a983a905ce0f044d8430780260974068811f0162183424a83b7059a3b4413c89b2859b004c50782678d6e195c0add02300c9047e009811f04ba0c1a08fc15b08760044065811f02da21d40ca88ab08d63fac237860d0b5e049c04a82a70a4a11dc21f805b080a18f408d41918162012428e8064823f004c183815b0162032c04a8595020a183402484f30a3617c437f84ef141e3b44264410582da0652058c0b108ca0644558860f020a02c44db80cb00261b647688477152a2aac53f82cd023e16ac7778a9f06821b9c0668eb904cd06460c881051de21834113419181621192082c0b1136e032c1a1860d009211940888aab084e03fc0828a9f1e6e1b9c35a8a950d3612bc55383a114910416237843b06b6020c2578347079228e4553841f08220ce407a82a9074e0644747810513f50d6e0888aab08b6043c54a8efb1cd62a9c35a869b074a29221a1c1111556116c21383d90216055c07f80b1136e10ec00880cb0c1e2ac4232834314fe047c2d5835b153e0f2c1b18aa705ea2a5473a902885eb0f2c00880cb01060bd42bc87c286b71b9c54a84af069f2a9c3508a48868704445558465024e025415385951d320de41a08a9481633b44555801108760c9c45f812304f22ac40588a0b06770aa411240b18dba02c4008810b021e123c524871b154d0c1e0b680d0812b0a9c04a43059912311c1278cb4833b067428c8207057d08c611880668603019c0a48d11049e07e217cc1dd20090bb6683820718890bae06c838b11450b7621a84c885af41ac052418b831632220a4c18702910746579824d16150526688824d00cd041e5f98d9116822d0c0de810703a235cc0a4819285ab020409a853e805b036c6a1820d1b22041c01680a701e23342168c2d105aa388c1258d3485ab095c1268d1685a3366c67d824f1acd0af67238d29049e3852016cbf31b12350c0168cfa854712444d9429598622f9c1278c0c850f0624141c4f91672257213bc2770ac615846cc42779b1215746c5423988b2027c0e642339ad6384a115c0f9055a16d4304414b821e052a065c06520ca032c008801304560c1c25885750c223ffc23785d10a62171c1b5846b090908ae2e382330456032c00985d10de508ce06580131a22171c03382490ba20baa115c1570196004c2be85d10b8e0dac0f9860f0bd23a0a033c22b00ce080c1048dfe8463094c11940cb819601920cbc06d02e60342065c231055a183403885d10b86065c0658238832f10547f4819705a508e62e385d10462183415982ad00e215ac8328239099617a423784590452089c1828c2503da)))) (q (q (ReplayFast.packedGroup 6 0x31c1aa8dc080930064021805100920712028c0070b1e0c9415782ad0032010c065860f0b76089c0fa81dd03a600c4025851d1c3a395c6fb8c291b8a084409d825f120d012e009893d1db605bc471404981b6001c2c780051cf20abc15680190086032c009855b0b02088c29183390c324014748819b033a002c014847d09360aac29a85d304ea108c18a837700920c141038dd51a12093c6fc4049857a32cc72582c91851001e15782ad0032010c065801300a2071400385cb0292068a003c051064a0abc47682ad0026001c2e5804905a1001e24e8325055e23b427e84c500a2012c2c0855b055a344452782b10032010c00982230556172c29a85d304ea019c180858702ae009c07a8007007a0c5c02b4051855e012c2c080a50ab60c9447682ad1a22293c00c80430196004c0188073048a091c0d181f9038a036c11183830a6a1724028849d00aa3144575806b0a1623c413f80e7189d015624e825d098a081c000850b04fe34ec0e380e109be332c36480ed0c2e3dac5f540519682317c6aa850b012e04c4095882d1b020fc425f832280970c9415788ed055a344400c80430196004c114822703ea036c0de8051006209140d182770aba03c40798c5f1aaa33445f9804b013204ec015862280a3010c00c82af03ea0c9447682ad0196004c2e58149060201242ae81a28093006402182af05f2174c2e28013055a019c40c81491aaa025c5a080cb0346127c6888587038a293c024831700a207d42c08223014a015c18f8bf280a3355428084c50a6e156c13b84db1d5a03c46a1821d19a219dc0ff4049855e355428084c50a6e006402181c501b6001c2ad82771d5a03c40798d43043a11e45f9400782fa006402181c503ea137411186c90556199c23d825d000d009e02a841100ba116404e82ea8033010c0098049003218bc15585cb00de036c0328027055a0abc2bc81e903ba018c16b402780de036c02480111d76059c792841f025a15e4835807900a211ac00f8659004d01e6289839301a5014675d841f01960064021862f055607a42e9806500de036c835833d03ba01242bc805105ad01be0218049003218bc0778197002501b67738f1514e1018e03c80e901d6076c5e6405182ea10a2010ccc5199a093c66940198c5e014402480430026008400c8063156201b4556842b0b3a12b4322806501421bec55b8aa080db01440108043009201fc00c4063808601240288021003201fc0318a7f12ae028431d834f153d018e009882314f605c40ca80a10c7617fc55186a1148d0066009891d126a24dc0668937126a247400c8195016225ac383870d0cae13bc1e3806508be404480385950a4224b2010c06f00a20124021802102e6254c031894d003205d403640638026109c2ce817500da028431d894712960cfc35b8657038500860b9802112ae028431d894512920c8448640218bc6008437a87870f0a0252010c5e30026008403189250f0a0b0460e406f80a2012402180cb002618bc037829d051e24a44958095812a2494031c01900c5025600984270042018c37f80a10c7613bc490833f124501be009893d123e025448e806f019b24c401086f50f0e2074484406f923e24f404a891d0b56178c0098433019a17f43838657202216542ed8f2d115216b43828e7900dd033648e80b18596242204ac01302a20a4c00c89e880ff00640b8819480f303a40758bde80b70da411040518c1a012630786cd01a2058430783090451010e021816f0196014402d80790c1e12542d7807f0092116c7d48ef108ee258404a8a0f1cd60e9c4e184af13a502560b789a90d821aec34286e30eea0aec0328a211dde14dc4e581810dbd012603f843b02de004c2ce8049012a033437f80b0819b13bc3548a0f1ea6136427082e7077502c60ad8012812b004c133842702ea3cdc43a40498026167421d8eef012a020c5fd80492062139c1cd86b7141d025621384630026099c7358f37137501fe07f807f0026282432286fb02b501fe0b7807f13860254153811f1f4d02560b7845b084e16bc4d4817510fa020c257811f13a60aa41d38961141e1adc36086bb09ce1a1437183e90eea0b9c15d8339144201941e485370302159203fc45b0b5e39ac35b86c109ce1a147898595012a14fc4d4896113d61dd429b82bb00e101e60b7805107c6016c21d80110c1a01e403f80ff02ae042c0878175030602c44e186e713960f2c3f78ef707e60f74229844f01ea04d481784728163004c2ce8463084e3c4c1f584e7138a041435b83711e9e275203fc16f00fe05bc0098ef108ee3bbc08280b1138625844d489cb0582033421b86c0820b277c4e2837d139902c6231801302de0574010899f0dfe0ba427789a11e9e0dc44d140798c1a05bc02d80cb00f205d436c818280ff05d40c14079819601e408781570c1a016c38183cd020a0e5c208810680f3160411282a91461016e24b80790af2016a03cc01108760c9c19d89e480b7055c008843b064e1b740918ebd08e2032c0098065055a0abc158822505520c2c25180310b1e02746888459048a00045a0820715d5014621d801100b605bc02884950c1e032c03c81131da2053405885950b96047c4df8f4d0d6e195c03f411f8106287c74c840b068e05b2058c0cb02de3b440a68013087602c422f85af012a26940c78e6b137e) (q (ReplayFast.packedGroup 6 0x18f42c5811b2076027c1a6809d0aa613341e7860701ea029460881e301c607ea012c0070d1d000e05f80030181008e3b9831d0a4224fa010c59511520076009801d02de0a8c2ce8962803b0114595401988d614c2005c013056607cc014400980a600b2003c0650086032c00380090af215c42c0801d044a008400580230062055c01d81570032010c0658013070618342e485bf047e00940528337149e0b6c024841f008e0ae422b81b50722177c19a81de80930a240308ee71449011e19b80a50022107c13d84f1008e0cd417985de808f17dc05b8ff10756075a018c0230196010c00380090af20074010800b0b0215c400c80130b9216fc7628159088a111c224846b00620e0c11f87a10b4e107c09884bf066a0e4451282810566077c0524031844a004c0cf81bf006208241598fd9188500ee0cf81bf04122bd401d4025804a0a1201dc225033e06fc018820915ee232a011c007001215e42c0801d0042032c021800b1efa008c014c013056e0acc28986f306d6167a011c0190086032c00980a50062019c19b8073070608c4129860d0b66059437c81a3016e10cc1f6831f0632250c5f7400b8026226430c8e91033600c4005847d070606dc1fc4021803a089406d80090b0215c42bc855b0086032c00985cb0c1a008473c88990b1e401417181791d22066c2cd800b005211f424d81b7004600ec0558049040e011c65140499be6369c6008596808f31ac0638cac807700ec023835300922f7431b8bd88093081c603852b1805011e5ff820717a900ee01d82ed008e01242ff83570a420ff455f4049820616747e18944808f37bc1038ca880770d4c18d85ff157224e44118aba804739e40098023007632e46538c7d18da32cc05a8bda807739e4009803b008e30bc614852b1835011e04b80891c8a36f40738e42804702ac6e08e4b018e3902010c0cb0086006400485790ae2160400e82ab0b9618342e985c5044a001c00980230566144c50e8049088a111c0ab819300a214a427a828b083e0e4c0ef903101da011c0c48021096a057c10c80628093144c159801302b20094145861501ea0e5401e88cb15f22df402481a916790126009804703122bb45a38b1306ae087c0af8982808f098416789f50a4205bc16289cc804b105420d88ca8047004400980a5149e009415c83010896115422b865903260a2c20f812b09ae0e441e181df00460bdc08b4025866e293c03380a5044a004c15a81b304de0094076802708d2015416780458b3a2b0c151402584de08f400880f5004a00b47778159089215541ca807d03bd00b60ab89431062096435e40258022002c029807506260f6c229876503bd00760048019008600da004c0090c1e001c03882291456089c2f4846f0032010c00982b30a1e144c006801d0efe045c777848d0092004c0ee8f17057d00263078007094e01c41148a2b044e14dc2d780190086032c00981f5001239e42c781d303ba00c4012848d005a3b1427d8a330bb609ac212837500960114415854102de24ba022cd2904aa391a016ce7901f23c6402282e0804b3bbc04880250cd1007e25080a28013010c00c81f50c1e001c2538071045228ac2f4846f0196004c00480a5008e03d40268057005a007c6aa8d0b01ae09442e58030809b158c21640478c1e001c0388229145600240528337008600640fa8227019607a40428031099a0b6c0489008805b183c0038071045228ac02b8009014a010c00c81f5094e17a423780cb01ea007c777802d02de0eb40eb401f8022055c07c859f1f420d1404e836f003e13341f687d8805b183c0038071045228ac19b82270032010c0658013005a080c06b8bdb0b960134018402d97e600b402681d500610026307800700e208a45158337094e089c2d7846f0032010c06580d501e6011c24680091aaa3344109815f00c711844bf400980ae0cdc30784a70b5e17a423780190086032c0098009180a338c0af804d0062172c15280d70e0a0e342cf404d85b604ec46c4009840632cc5ed8c39009a002410982db0665015e00082fd160d011e515846b1dde024480c85530e0a0a940d781ef07a606c40238793184901560c480de80a3004c024cfd30b960b4201bc2230389001e19282b1055e0ab400c80430022004c00385791ef618447fb8fff0c1e0d4423584670b76180c0ac8ee71e2a406c1148227012203240dd8037037a036402481e901ea0d84000805500a22ca202ac18d006a0742028caeb16222d143168ace8093004c135836b043613341b084931ae1001e19282af055a006402180cb0026001c73c858f0092014430785bb0452089c06d81dd03a600c411a804b0a3a0154263805700c6092472e8dff186232ec0578e4680c739e408e8dd71916303470a81291c45015e28e8e79030e004c2ca8f191fda3f540e086fd0cc6082c02b8e21181a02bc70a4057848e097c6998211120d01566d782470492340478c8dca80a30124003858f1cf20c9415782ad0032010c06580130ab616040e282230c324014748819d04e600a41b781c501b6004c07a87bf06ee014402a8057040e07dc02ec1d702de05cc46e405780ae01741278c73191a08440c5405d997e32a46588c81016a2f7a02bc2ed018e2f2a02ac055187a319c1278c6e80ab081c0fb8dab1b4e18dc6d24051823a066414a82bd063a) (ReplayFast.packedGroup 6 0x3cc06d84f71a92131c107804f005606f40e380271af235fc0af80bb0c6613440d6825d0077003c155402b800e036c053802b1afd00be032800d012e036c2c7800b000e080c0e682f101da03cc111856d19aa363c09e82170fbe0dec36d8635017a000c027816f1a9229141888f74801b00342c7800b000e004c7008b711ab601940c4803b005e02cc0bd82230142003c141402f8016001c6ad80130662381429c80f904a6379c0178271130100ee0058007001a380401ac57703da089a006c58f0016145c00380308017019401a8509056e002c25c80fb0f5a18f423585770af63a0c2898eb30812106420b836d001a001c00785dd008e0aac0f489270bee02e201ac00b006a39e478c8f17098200340bb40358a260adc15782b3000e004c007804b0efe10fc05682011e2a0bfc01d80471d060aac2358167006e00d2025c0070cb50086008800703fa10cc084400b800e002c2eb8021056e0acc0098513008e14bc06283670b3d011e1528014801700840058021008e07ac00a4021800e003c0258ea70042175a025c0070059012600881cf03aa0d7a023c2b70566001c009852f018a0d9c289859e8087001c0098c9118ca092c626403b800e004c5c18b4d04962c92016c1e10f4d00ae0138065000e0ab415782b100560a940ee81e903aa14bc0038013018a0d9c0ab81cd1456016c73f84b3065500ae00380130bae07841f74027804a001c17d800700260ab41f74025801e00861558015844e019400385b3001e156c00a82fb004215dc46483290a661774204840f086602cc16982850b4e0d4423584890b16016c7ba81ca804301943178013050e009200ac28d00ca089431785b3001e001c0098283031200845a780250aee15b42bd80151b2e367c6c780270166260400e8da0804f001c6ad8501169a2d3c06d806506a2319404b882d061a0da41588d7f042a07fc32e865f1d3619ec05487df005633540768bf6804b001c5a68b4f087201946ce852100ba11ac023401583e2019411280070026145c2bb857b1d663d741058015001a03d4330808d0cd617542ca825b08810086007862f0506001c802861920ca22642c78159004201a43bd400f804e001c0078ed120e9003e0168025004e019475b800f1f960acc2c68ed120360112013c025004e089201ac007002612341ff4027805a009430c80430876004401382a1005a00d42e682a7004a001c0328eef1da23ca402f80b31f5e00ec4d382af039900ee79480b3087e2fec16c82b9040200343d48a190075010e008803500f603f40138025054e3dcc0a18083005a227c21d82a10b82001c0328eef1da2107421f822f02b203ec22384230076269c30982af071e155201dc00700260b6401d818903ca3f7a01dc2d9000e004c7ef8d8518ca36746a484c306b20722013c02d006a044421f801108760c9c0a28025073a036c2e682a70266001c01382d9044e00ec20b84510e060ae42fb80ad0b4603d4568857b023100ee01a82a7005a0b64032811102ae00941ce85cd0876001c02f803b11960ae42c5901b039900ee0a2839d000e004c0d082d9000e07945cf402782ae004421d83270282051401680250b82001c23785e90c26089c2b98026806b00d400385af1ebe00440128443044d00d601d80250876001c09280350b662fc40938f7105a500d60168011007610ec0928025064e010c1ee82d90069010e0a58fcb000e0bfc0094035809200b4008803b1da210fc032843b024a00940a58fcb064e001c0098157065a00d402184e90372012c16d89fd0522037451f81548097001c0098db91c1e35e4131818913de05bc4ad4049805a009401d814b1f96001c11980128087001c31e81cd056e08e201dc025044900d60038013169a2e0c1228b98805b001c3328025006a4014016809b027205a201ac065000e1994012843b0076055c0858035056a1c1415982ad0f8a08ac2d68ebd0bb205040a280430aee1842021c16b149e08942bf8026806b00ec0ab8065000e199400980350a5e0d9c0234027804e03d201ac03b0026001c1f7814502ae00d4332852f00862fdc1b385a100ca009421d85770ada15ec02f88cb02fe365c09e8f1d034a356c24d80e68087001c009836700ca048410188cb066100d6021803b02ae01940038665004a04cc009837f028a14bc1b380490a6228f43d88351093612ec0258189024200d419882b71eba08941b080f480972fdc6c28c651b2e1d2c072831d114241b474b4049800e004c1b386650a5e00ec0ab8065008f232c0e64043804a10ec00883b1044d00ee021803b0025010e0128225000e019415689a71d7a010c15986651dde3af421a80070026149c02282410486003c76e85fb000e004c2bb857b016e0bc428883190619011600381cc8087001c0098eef0a6212346ce8e5f04ae34da01dc007018900b60038c5908ea175a014c00700263cec80280c2804b001c01282a920e6053a012c2a90222055c003843b0052163c0f6808f0826106401288c9005a116415b8031839a0192016c111021e00a40438007055207b42eb8a1902ae0044251843b011e0094464811b08fe16bc2c7808100ee027c1a683d1099e160c0b580648053004415484a3000e10ec185840d05de3afc443854d1ebe033c0ec810f02220c0c3ca840d012601dc0ab81bd0022001c009843f0b4e))) (q (ReplayFast.packedGroup 5 0x74c00b801d00120394006401d8006001c0098be1196e32ac6618c71049204043e98c9104ba1c1200bcc331c92396465e801f1b990056013801701fe019400580070026005411281bd003a39e4519902520ca077401180290452156c0158789063a0d4427282410d96022c3458247028e40cc712402b8006001c0098c15048e303a014c007002638bc1238e168047001c0098e33048e387a00ec065002a08940de8027002e10fc07f800b000e004c00e838120361eb407d863d047610f42c5835106c20da42bb8515061a00cc178812f02790076032800b00890056013801701fe003c032800b000e004c00e8619002a00ec1c182ff1af2379c1c08205037d007606d8027002e10fc032800b000e088c31e81cd037a009c00b800f00ca000c0058007002639e4519906503ba10040458247026e38946078e1f0046385a00bc0ff00ca002c0038013002e007401682e500563bbc0628029044614c2016c007044a00b400e801701fe001c00980c50a060ab4116802e80570564317846b1d49007600b802701fe003c032815908d614c4015801d003500ae01b8f3a802f009c07f800f00ca001c00b8eef08720074015401780ca001c00581cd20ca03fc00b82ad000e00be1c28eba8057397c290805c804f11a477f40178016001c0618012801b39e4005800700ca081c6f890651bf640cc3488627063a06f40e988431b590026001800b000e30241038c328007163c0018009000e3274587800b0026319412982451986324401887cd097200340bd40098136000c0048007189a2c3c005801318ca010c12b8cc30b1a005c0d381cc802f000c0048043000e31340098c6504ae330c01c81e9001e001c1568ca118ca002c64182ab0b9a09741368cb718e206ac26386b9041a3da2004c003004e00ac0a28007002607a415585b30012048463281e70082005c07b40098b66051401e803f04de3c3c2198008805707a401e85cf0006009c09f81450556173434e8007035618bc1414027800e2c3a001c00300c9006e005800702290036010902c8007001c2c7800b039a292c0018013044a07a401387cd097213b40c282ff000e163c0058003044a009c0f481cd09da004425c83c314961f34059805908d61eb4006857b007e003c14f8485038a11742c4801b00da058c3744027800e163c0058003044a07a40e68329001b001c2c7800b039a292c0068003044a07a40bd85d6801b000c0f6822480070194001858f0016001c01a81cc8007003404b80db0b1e002c003802f00ca292c10181cd05e203b40798cd51b1e05ec013813d0ac2085c3ef837b0db618d4001800f0955009e00380ed19aa) (q (ReplayFast.packedGroup 4 0x2c004800500ca073400084bb061a12c417884b90036120423e80030026003c023879d1dce1c1401d86c3090e06f40d2824d18ca007c5fb400d80ca0014003800b039a2324000c00100ca001c0058005039a00342968329002200060028007001601940048a4b039a055c28285070b4214ec0008203161900460128065000a00340058007039a14b42bb856d009201940048005001a001c0058a4b039a055c00183df0b0a17ac2a786110482016c2ad85770ada0d4418682f1027a0b7c25084c5002a00ec0de81d5065e004200ac065000e00140058009039a09041a886110aee156c1ef8a4b02ae17ac02d8003039500360328009000e002c0028a4b039a055c00187cd016605ec3d683510ab615dc006858b00b6072c00580070012019400281cd149605ec2bb82f10f5a055c2c5805b061a128416f858d090e05f42c2823b027a13142ad80b306a2003c0018047055606f4008c7890d621404604400d8022001c11d83d50af6002c80d8433090604341f8802108621944023835d1d6e22ea004c005002a019400580071a1e33fc1018c4c800b005403280030016001c73c90650012343c5f48d2b1a6212846268b27000a081c04b8d37011212f4697857b00321ec2004c06520ca39e4001800b000e19a478c80c9200a0be4240808b037a) (ReplayFast.packedGroup 0 0xd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21455 : (runProg 6 (evenMask 217) (s21455,get4 s21455 0) p21455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h48 h64 h70 h78 h87 h88 h90 h93 h94 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u93 (R u78 Z1548 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1553 78) 93) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s21455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4558 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5418 u86 86) u87 87) u90 90),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u43 Z2214 43),Z6812,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3236 u47 47) u64 64),(R Z7629 u64 64),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨Z184,(R Z4784 u86 86),Z184,Z184⟩,⟨Z1407,(R Z5671 u96 96),Z1407,Z1407⟩,⟨(R u113 Z2508 113),(R Z6969 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩,⟨⟨Z469,(R (R Z4964 u86 86) u126 126),Z469,Z469⟩,⟨Z1780,(R Z6080 u70 70),Z1780,Z1780⟩,⟨(R u49 Z2694 49),Z7211,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5226 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z2020 u47 47),Z6528,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u88 Z2886 88),Z7470,(R u88 Z2886 88),(R u88 Z2886 88)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4608,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z5471 u86 86) u96 96) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u107 Z2240 107),Z6870,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3352,Z7727,Z3352,Z3352⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R Z4831 u90 90),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R Z1437 u60 60),(R Z5767 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2525 49),(R (R Z7015 u64 64) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3690⟩,⟨⟨(R u107 Z542 107),Z4994,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1859,Z6214,Z1859,Z1859⟩,⟨Z2754,Z7255,Z2754,Z2754⟩,Z4004⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5250,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2052,Z6630,Z2052,Z2052⟩,⟨(R Z2972 u60 60),(R Z7488 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩,(R (R Z4364 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1299 93),(R (R Z5542 u87 87) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2307 45),(R Z6906 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3488,Z7819,Z3488,Z3488⟩⟩,⟨⟨Z325,(R Z4867 u96 96),Z325,Z325⟩,⟨Z1579,Z5817,Z1579,Z1579⟩,⟨(R u113 Z2557 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩,⟨⟨Z594,Z5029,Z594,Z594⟩,⟨Z1890,Z6334,Z1890,Z1890⟩,⟨Z2810,Z7405,Z2810,Z2810⟩,Z4074⟩,⟨⟨Z992,Z5281,Z992,Z992⟩,⟨Z2081,(R Z6698 u64 64),Z2081,Z2081⟩,⟨(R u124 Z3082 124),Z7553,(R u124 Z3082 124),(R u124 Z3082 124)⟩,(R Z4418 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4743,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1365,(R (R Z5610 u90 90) u96 96),Z1365,Z1365⟩,⟨(R u45 Z2334 45),(R Z6943 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3530,(R Z7852 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z357,Z4933,Z357,Z357⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6010,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2651,Z7101,Z2651,Z2651⟩,Z3827⟩,⟨⟨Z767,(R Z5206 u126 126),Z767,Z767⟩,⟨Z1972,Z6426,Z1972,Z1972⟩,⟨Z2846,Z7437,Z2846,Z2846⟩,(R Z4196 u86 86)⟩,⟨⟨(R u88 Z1028 88),(R (R Z5317 u86 86) u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6730 u64 64) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3105,Z7592,Z3105,Z3105⟩,(R Z4466 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4566 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R (R Z5433 u86 86) u90 90) u96 96),Z1114,Z1114⟩,⟨(R u107 Z2227 107),(R Z6817 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3260,Z7691,Z3260,Z3260⟩⟩,⟨⟨Z189,(R Z4805 u86 86),Z189,Z189⟩,⟨Z1411,Z5694,Z1411,Z1411⟩,⟨(R u113 Z2512 113),(R Z6987 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3632⟩,⟨⟨(R Z484 u14 14),(R (R Z4969 u87 87) u96 96),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u43 Z1789 43),(R Z6088 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2714 113),Z7222,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3883⟩,⟨⟨Z894,(R Z5234 u87 87),Z894,Z894⟩,⟨Z2032,Z6545,Z2032,Z2032⟩,⟨(R u113 Z2921 113),Z7475,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨Z35,Z4624,Z35,Z35⟩,⟨(R (R u88 (R (R Z1251 u86 86) u87 87) 88) u96 96),(R Z5480 u86 86),(R (R u88 (R (R Z1251 u86 86) u87 87) 88) u96 96),(R (R u88 (R (R Z1251 u86 86) u87 87) 88) u96 96)⟩,⟨(R u43 Z2244 43),Z6874,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3372,(R Z7732 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z269 u14 14),(R Z4837 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u124 Z1459 124),(R Z5775 u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2529 49),(R Z7020 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3713⟩,⟨⟨(R u107 Z551 107),(R Z5000 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1870,Z6294,Z1870,Z1870⟩,⟨Z2772,Z7274,Z2772,Z2772⟩,(R Z4042 u126 126)⟩,⟨⟨Z959,(R Z5256 u126 126),Z959,Z959⟩,⟨(R u48 Z2058 48),(R Z6650 u64 64),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z2999,Z7497,Z2999,Z2999⟩,(R (R Z4372 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4716 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1311,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1311,Z1311⟩,⟨(R u109 Z2315 109),(R Z6913 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3495,(R Z7829 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z333,(R Z4892 u126 126),Z333,Z333⟩,⟨Z1589,Z5827,Z1589,Z1589⟩,⟨(R u49 Z2588 49),Z7068,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩,⟨⟨Z607,(R Z5040 u126 126),Z607,Z607⟩,⟨(R u109 Z1925 109),Z6342,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2821,(R Z7410 u64 64),Z2821,Z2821⟩,Z4088⟩,⟨⟨Z999,Z5288,Z999,Z999⟩,⟨Z2088,(R Z6712 u64 64),Z2088,Z2088⟩,⟨(R u124 Z3090 124),Z7561,(R u124 Z3090 124),(R u124 Z3090 124)⟩,(R (R Z4430 u90 90) u96 96)⟩⟩,⟨⟨⟨Z163,Z4750,Z163,Z163⟩,⟨Z1385,(R (R Z5616 u90 90) u96 96),Z1385,Z1385⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6949 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3555⟩,⟨⟨(R u16 Z368 16),(R Z4939 u90 90),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1742,(R Z6034 u70 70),Z1742,Z1742⟩,⟨(R u124 Z2659 124),Z7160,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3842⟩,⟨⟨(R Z776 u77 77),(R Z5210 u86 86),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1986,Z6436,Z1986,Z1986⟩,⟨(R (R Z2866 u24 24) u64 64),Z7441,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4206⟩,⟨⟨(R u88 Z1032 88),(R (R Z5338 u87 87) u126 126),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2177,(R Z6763 u64 64),Z2177,Z2177⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7608,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4582 u96 96) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,(R Z5446 u86 86),Z1161,Z1161⟩,⟨(R u107 Z2232 107),Z6842,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3318,Z7710,Z3318,Z3318⟩⟩,⟨⟨Z193,(R Z4814 u87 87),Z193,Z193⟩,⟨Z1415,(R Z5755 u96 96),Z1415,Z1415⟩,⟨(R u113 Z2516 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3641⟩,⟨⟨(R u78 Z498 78),(R (R Z4981 u90 90) u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u107 Z1827 107),Z6110,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2725 113),Z7238,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3974⟩,⟨⟨Z905,(R Z5239 u90 90),Z905,Z905⟩,⟨Z2043,Z6554,Z2043,Z2043⟩,⟨(R u113 Z2937 113),Z7479,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4322 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4644 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1257,(R (R Z5492 u86 86) u126 126),Z1257,Z1257⟩,⟨(R u107 Z2270 107),Z6879,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3380,Z7759,Z3380,Z3380⟩⟩,⟨⟨Z300,Z4845,Z300,Z300⟩,⟨(R u94 (R u93 Z1496 93) 94),(R (R Z5788 u96 96) u126 126),(R u94 (R u93 Z1496 93) 94),(R u94 (R u93 Z1496 93) 94)⟩,⟨(R u113 Z2549 113),(R Z7025 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3721⟩,⟨⟨(R u107 Z558 107),(R Z5015 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1878,Z6306,Z1878,Z1878⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7286 u64 64),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,Z4054⟩,⟨⟨Z971,(R Z5270 u96 96),Z971,Z971⟩,⟨Z2065,Z6662,Z2065,Z2065⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7521 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩,(R (R Z4384 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4732 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,(R (R Z5570 u87 87) u126 126),Z1321,Z1321⟩,⟨(R u109 Z2320 109),(R Z6933 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3501,Z7837,Z3501,Z3501⟩⟩,⟨⟨(R Z347 u87 87),(R Z4922 u86 86),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1610 93),Z5972,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2613 113),Z7078,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3800⟩,⟨⟨Z615,Z5053,Z615,Z615⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R Z2835 u87 87),Z7417,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z4098⟩,⟨⟨Z1009,Z5294,Z1009,Z1009⟩,⟨(R Z2097 u112 112),(R Z6720 u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 Z3096 124),(R Z7566 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩,(R Z4442 u90 90)⟩⟩,⟨⟨⟨Z167,(R Z4774 u96 96),Z167,Z167⟩,⟨Z1390,(R (R Z5641 u90 90) u126 126),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6958 u64 64) u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3572⟩,⟨⟨(R u88 Z389 88),Z4946,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1768,(R Z6052 u70 70),Z1768,Z1768⟩,⟨Z2666,Z7191,Z2666,Z2666⟩,Z3866⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R Z5215 u86 86),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R Z1993 u70 70),(R Z6448 u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u88 Z2875 88),Z7447,(R u88 Z2875 88),(R u88 Z2875 88)⟩,Z4220⟩,⟨⟨Z1042,Z5362,Z1042,Z1042⟩,⟨Z2201,Z6787,Z2201,Z2201⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7617 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4590,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1165,(R (R Z5465 u86 86) u96 96),Z1165,Z1165⟩,⟨(R u107 Z2236 107),Z6863,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3324,Z7721,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z206 1),(R Z4826 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1421,(R Z5761 u96 96),Z1421,Z1421⟩,⟨(R u113 Z2521 113),(R Z6997 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3677⟩,⟨⟨Z512,(R (R Z4989 u90 90) u126 126),Z512,Z512⟩,⟨Z1849,Z6182,Z1849,Z1849⟩,⟨Z2743,Z7246,Z2743,Z2743⟩,(R Z3996 u87 87)⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z5245 u90 90) u126 126),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z2048,(R Z6566 u64 64),Z2048,Z2048⟩,⟨Z2956,Z7483,Z2956,Z2956⟩,(R Z4346 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4666 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1278,(R (R Z5512 u87 87) u90 90),Z1278,Z1278⟩,⟨(R u107 Z2277 107),(R Z6897 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3412,(R Z7768 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z320,(R Z4861 u96 96),Z320,Z320⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z5794 u126 126),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u113 Z2553 113),(R Z7031 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩,⟨⟨Z579,Z5021,Z579,Z579⟩,⟨Z1886,Z6320,Z1886,Z1886⟩,⟨Z2795,(R Z7292 u64 64),Z2795,Z2795⟩,(R Z4066 u87 87)⟩,⟨⟨Z986,(R Z5276 u96 96),Z986,Z986⟩,⟨Z2072,(R Z6688 u64 64),Z2072,Z2072⟩,⟨(R u107 Z3042 107),(R Z7530 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4406 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4738 u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1330 u30 30),(R Z5594 u90 90),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6939 u70 70),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3519,(R Z7845 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R Z352 u87 87),(R Z4927 u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1623 u87 87) u96 96),Z5990,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨Z2628,Z7089,Z2628,Z2628⟩,Z3823⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R Z5195 u90 90),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1962,Z6406,Z1962,Z1962⟩,⟨(R Z2839 u87 87),Z7421,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z4120⟩,⟨⟨(R u88 Z1022 88),(R Z5301 u126 126),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6726 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3101 124),Z7586,(R u124 Z3101 124),(R u124 Z3101 124)⟩,(R Z4454 u90 90)⟩⟩,⟨⟨⟨Z176,Z4778,Z176,Z176⟩,⟨Z1395,(R Z5665 u96 96),Z1395,Z1395⟩,⟨(R u49 Z2496 49),(R Z6965 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3585⟩,⟨⟨(R u65 Z440 65),(R Z4957 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1774,(R Z6070 u70 70),Z1774,Z1774⟩,⟨Z2677,Z7196,Z2677,Z2677⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5221 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2002,Z6514,Z2002,Z2002⟩,⟨(R u88 Z2881 88),(R Z7452 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z4238⟩,⟨⟨(R Z1064 u29 29),(R Z5378 u96 96),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2205,Z6800,Z2205,Z2205⟩,⟨Z3211,Z7625,Z3211,Z3211⟩,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4560 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1101,(R (R Z5419 u86 86) u87 87),Z1101,Z1101⟩,⟨(R u43 Z2222 43),Z6813,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3244,(R Z7631 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z185,(R Z4786 u90 90),Z185,Z185⟩,⟨Z1408,Z5672,Z1408,Z1408⟩,⟨(R u113 Z2509 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3618⟩,⟨⟨Z475,(R Z4965 u86 86),Z475,Z475⟩,⟨Z1781,(R Z6082 u70 70),Z1781,Z1781⟩,⟨(R u113 Z2708 113),Z7216,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5227 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z2021 u47 47),(R Z6530 u64 64),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2887,Z7472,Z2887,Z2887⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4616 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1246 88),(R (R Z5472 u86 86) u96 96),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u107 Z2241 107),Z6871,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,Z7728,Z3353,Z3353⟩⟩,⟨⟨Z251,(R Z4832 u90 90),Z251,Z251⟩,⟨Z1447,(R Z5768 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2526 49),(R Z7016 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3707⟩,⟨⟨(R u107 Z545 107),Z4995,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1862,Z6218,Z1862,Z1862⟩,⟨Z2757,(R Z7256 u64 64),Z2757,Z2757⟩,(R Z4010 u96 96)⟩,⟨⟨Z936,Z5251,Z936,Z936⟩,⟨(R u48 Z2054 48),Z6634,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R u124 Z2975 124),Z7491,(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1304 u90 90),(R (R Z5543 u87 87) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2309 45),(R Z6907 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3489,Z7823,Z3489,Z3489⟩⟩,⟨⟨Z328,(R Z4874 u126 126),Z328,Z328⟩,⟨Z1580,Z5819,Z1580,Z1580⟩,⟨(R u113 Z2558 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨(R u45 Z1892 45),Z6336,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2815,Z7407,Z2815,Z2815⟩,Z4076⟩,⟨⟨Z993,(R Z5283 u126 126),Z993,Z993⟩,⟨Z2082,(R Z6700 u64 64),Z2082,Z2082⟩,⟨(R u124 Z3083 124),(R Z7556 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R Z4420 u87 87)⟩⟩,⟨⟨⟨Z141,Z4745,Z141,Z141⟩,⟨Z1371,(R (R Z5611 u90 90) u96 96),Z1371,Z1371⟩,⟨(R u45 Z2335 45),(R Z6944 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3531⟩,⟨⟨(R u16 Z358 16),(R Z4935 u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6012,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2652 u60 60),Z7103,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3829⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5207,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1975,Z6430,Z1975,Z1975⟩,⟨Z2852,Z7438,Z2852,Z2852⟩,(R Z4198 u87 87)⟩,⟨⟨Z1029,(R (R Z5327 u87 87) u90 90),Z1029,Z1029⟩,⟨Z2155,Z6742,Z2155,Z2155⟩,⟨(R u45 Z3108 45),Z7593,(R u45 Z3108 45),(R u45 Z3108 45)⟩,(R Z4468 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4568 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z5435 u86 86) u90 90),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u107 Z2228 107),Z6833,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3263,Z7693,Z3263,Z3263⟩⟩,⟨⟨Z190,(R (R Z4811 u86 86) u126 126),Z190,Z190⟩,⟨Z1412,(R Z5703 u126 126),Z1412,Z1412⟩,⟨(R u113 Z2513 113),(R Z6988 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3633⟩,⟨⟨(R u78 Z486 78),(R Z4975 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u107 Z1815 107),(R Z6094 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),Z7223,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3884⟩,⟨⟨Z900,(R Z5235 u90 90),Z900,Z900⟩,⟨Z2035,Z6546,Z2035,Z2035⟩,⟨(R u113 Z2924 113),Z7476,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4274 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4626,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u88 (R Z1252 u87 87) 88) u96 96),(R (R Z5486 u86 86) u126 126),(R (R u88 (R Z1252 u87 87) 88) u96 96),(R (R u88 (R Z1252 u87 87) 88) u96 96)⟩,⟨(R u43 Z2246 43),Z6875,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3373,(R Z7747 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z270,(R Z4839 u96 96),Z270,Z270⟩,⟨(R (R Z1460 u90 90) u96 96),(R (R Z5777 u96 96) u126 126),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u49 Z2530 49),(R (R Z7021 u64 64) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3715⟩,⟨⟨(R u107 Z554 107),Z5001,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1875,Z6296,Z1875,Z1875⟩,⟨(R Z2781 u126 126),(R Z7277 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R Z4044 u126 126)⟩,⟨⟨Z960,Z5257,Z960,Z960⟩,⟨(R u48 Z2060 48),(R Z6652 u64 64),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u43 Z3018 43),Z7498,(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4374 u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1315,(R Z5558 u87 87),Z1315,Z1315⟩,⟨(R u109 Z2316 109),(R Z6915 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3496,Z7833,Z3496,Z3496⟩⟩,⟨⟨Z335,Z4893,Z335,Z335⟩,⟨Z1590,(R Z5954 u70 70),Z1590,Z1590⟩,⟨(R u113 Z2602 113),Z7069,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩,⟨⟨(R Z612 u80 80),Z5041,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u109 Z1930 109),Z6344,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2827,Z7412,Z2827,Z2827⟩,Z4092⟩,⟨⟨Z1003,(R Z5290 u126 126),Z1003,Z1003⟩,⟨Z2091,(R Z6714 u70 70),Z2091,Z2091⟩,⟨(R u124 Z3091 124),Z7562,(R u124 Z3091 124),(R u124 Z3091 124)⟩,(R (R Z4432 u90 90) u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4769 u86 86),Z164,Z164⟩,⟨Z1387,(R Z5617 u90 90),Z1387,Z1387⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6953 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3566⟩,⟨⟨(R u16 Z371 16),Z4940,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1754,(R Z6042 u70 70),Z1754,Z1754⟩,⟨Z2660,Z7167,Z2660,Z2660⟩,Z3843⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R (R Z5212 u86 86) u96 96),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1990,Z6438,Z1990,Z1990⟩,⟨Z2867,Z7442,Z2867,Z2867⟩,Z4208⟩,⟨⟨(R u88 Z1033 88),(R Z5339 u87 87),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2178,Z6780,Z2178,Z2178⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7612,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4584 u96 96) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1162,(R Z5447 u86 86),Z1162,Z1162⟩,⟨(R u107 Z2233 107),Z6844,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3319,(R Z7711 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z194,(R (R Z4816 u87 87) u96 96),Z194,Z194⟩,⟨Z1416,(R Z5757 u96 96),Z1416,Z1416⟩,⟨(R u113 Z2517 113),(R Z6993 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3653⟩,⟨⟨Z500,(R Z4983 u90 90),Z500,Z500⟩,⟨(R u107 Z1828 107),Z6112,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2726 113),Z7240,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3976⟩,⟨⟨Z906,(R Z5240 u90 90),Z906,Z906⟩,⟨Z2044,Z6556,Z2044,Z2044⟩,⟨Z2942,Z7480,Z2942,Z2942⟩,(R (R Z4330 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4646,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1258,(R (R Z5508 u86 86) u126 126),Z1258,Z1258⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6880 u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3385,(R Z7762 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z308,(R Z4847 u126 126),Z308,Z308⟩,⟨(R u94 (R u93 Z1497 93) 94),Z5789,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨(R u113 Z2550 113),(R Z7027 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩,⟨⟨Z565,(R Z5017 u96 96),Z565,Z565⟩,⟨Z1879,Z6308,Z1879,Z1879⟩,⟨(R (R Z2785 u86 86) u126 126),Z7287,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z4056⟩,⟨⟨(R Z983 u87 87),(R Z5271 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u48 Z2066 48),(R Z6670 u64 64),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7525,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩,(R Z4388 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4734,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1322,(R (R Z5588 u90 90) u96 96),Z1322,Z1322⟩,⟨(R u109 Z2322 109),(R Z6935 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3505,(R Z7839 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z349 u87 87),(R Z4923 u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1611 93),Z5976,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2614 113),Z7080,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3810⟩,⟨⟨(R Z616 u80 80),(R Z5056 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1955,Z6378,Z1955,Z1955⟩,⟨(R Z2836 u87 87),Z7418,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z4108⟩,⟨⟨(R u88 Z1016 88),(R Z5296 u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z2099 u112 112),(R Z6721 u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 Z3097 124),Z7578,(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4444 u90 90)⟩⟩,⟨⟨⟨Z172,Z4775,Z172,Z172⟩,⟨Z1391,(R (R Z5652 u90 90) u126 126),Z1391,Z1391⟩,⟨(R (R u48 (R Z2456 u47 47) 48) u64 64),(R Z6960 u70 70),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R u48 (R Z2456 u47 47) 48) u64 64)⟩,Z3575⟩,⟨⟨(R u88 Z398 88),(R (R Z4953 u86 86) u90 90),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1769,(R Z6058 u70 70),Z1769,Z1769⟩,⟨(R u124 Z2671 124),Z7192,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3868⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z5216 u86 86),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R Z1994 u70 70),Z6494,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u88 Z2876 88),Z7449,(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z4224⟩,⟨⟨Z1045,(R Z5374 u96 96),Z1045,Z1045⟩,⟨Z2202,Z6789,Z2202,Z2202⟩,⟨(R (R Z3181 u30 30) u64 64),Z7618,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4592,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1166,(R (R Z5466 u86 86) u96 96),Z1166,Z1166⟩,⟨(R u107 Z2237 107),Z6865,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3325,(R Z7722 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4828 u90 90) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1424,(R Z5762 u96 96),Z1424,Z1424⟩,⟨Z2522,(R Z6999 u70 70),Z2522,Z2522⟩,Z3680⟩,⟨⟨(R u43 Z519 43),(R Z4990 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1850,Z6194,Z1850,Z1850⟩,⟨Z2748,(R Z7247 u64 64),Z2748,Z2748⟩,(R Z3998 u90 90)⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5246 u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2049,(R Z6568 u64 64),Z2049,Z2049⟩,⟨Z2963,Z7484,Z2963,Z2963⟩,(R Z4348 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4668 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1280 u29 29),(R (R Z5513 u87 87) u90 90),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6902 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3413,Z7797,Z3413,Z3413⟩⟩,⟨⟨Z321,(R Z4862 u96 96),Z321,Z321⟩,⟨Z1572,Z5795,Z1572,Z1572⟩,⟨(R u113 Z2554 113),(R Z7032 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3761⟩,⟨⟨(R u16 Z582 16),Z5022,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1887,Z6326,Z1887,Z1887⟩,⟨Z2796,Z7398,Z2796,Z2796⟩,(R Z4068 u87 87)⟩,⟨⟨(R Z988 u87 87),Z5277,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2076,Z6690,Z2076,Z2076⟩,⟨(R u107 Z3044 107),Z7546,(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4408 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1333 u30 30),(R (R Z5596 u90 90) u126 126),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u48 (R u45 Z2330 45) 48),(R Z6940 u70 70),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3521,(R Z7848 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z353,Z4928,Z353,Z353⟩,⟨(R u16 Z1631 16),Z6002,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2647,Z7091,Z2647,Z2647⟩,Z3824⟩,⟨⟨Z724,Z5196,Z724,Z724⟩,⟨Z1964,Z6410,Z1964,Z1964⟩,⟨Z2840,(R Z7422 u64 64),Z2840,Z2840⟩,Z4190⟩,⟨⟨Z1023,Z5302,Z1023,Z1023⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6727 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3102 124),(R Z7587 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩,(R Z4456 u90 90)⟩⟩,⟨⟨⟨Z178,Z4780,Z178,Z178⟩,⟨Z1400,(R Z5666 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2505 49),(R Z6966 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩,⟨⟨(R u65 Z446 65),(R Z4958 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1775,(R Z6072 u70 70),Z1775,Z1775⟩,⟨Z2681,Z7198,Z2681,Z2681⟩,Z3876⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5222 u87 87) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2006,Z6518,Z2006,Z2006⟩,⟨(R u88 Z2882 88),Z7464,(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z4240⟩,⟨⟨Z1065,(R (R Z5380 u96 96) u126 126),Z1065,Z1065⟩,⟨Z2206,Z6803,Z2206,Z2206⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7626 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4562 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1102,(R (R (R Z5421 u86 86) u87 87) u96 96),Z1102,Z1102⟩,⟨(R (R u43 Z2225 43) u47 47),Z6814,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3246,(R Z7632 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z186,(R Z4801 u86 86),Z186,Z186⟩,⟨Z1409,Z5676,Z1409,Z1409⟩,⟨(R u113 Z2510 113),(R Z6982 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3619⟩,⟨⟨(R Z480 u14 14),(R (R Z4966 u87 87) u90 90),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1782,(R Z6084 u70 70),Z1782,Z1782⟩,⟨(R u113 Z2712 113),Z7217,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5229 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z2022 u47 47),(R Z6532 u64 64),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2893,(R Z7473 u64 64),Z2893,Z2893⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u88 (R (R Z1248 u86 86) u87 87) 88) u96 96),(R Z5473 u86 86),(R (R u88 (R (R Z1248 u86 86) u87 87) 88) u96 96),(R (R u88 (R (R Z1248 u86 86) u87 87) 88) u96 96)⟩,⟨Z2242,Z6872,Z2242,Z2242⟩,⟨Z3357,(R Z7729 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z263,(R Z4834 u90 90),Z263,Z263⟩,⟨(R u124 Z1448 124),(R Z5770 u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2527 49),(R Z7017 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3708⟩,⟨⟨(R u107 Z547 107),Z4996,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1866,(R Z6230 u64 64),Z1866,Z1866⟩,⟨Z2759,Z7270,Z2759,Z2759⟩,(R Z4012 u96 96)⟩,⟨⟨Z941,Z5252,Z941,Z941⟩,⟨Z2055,Z6636,Z2055,Z2055⟩,⟨(R u124 Z2986 124),Z7494,(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4368 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4692,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1309,(R (R Z5544 u87 87) u96 96),Z1309,Z1309⟩,⟨(R u109 Z2313 109),(R Z6910 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3491,Z7827,Z3491,Z3491⟩⟩,⟨⟨Z330,(R Z4881 u126 126),Z330,Z330⟩,⟨Z1581,Z5824,Z1581,Z1581⟩,⟨(R u49 Z2576 49),Z7038,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3767⟩,⟨⟨Z605,(R Z5034 u126 126),Z605,Z605⟩,⟨(R u109 Z1918 109),Z6338,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2816,Z7408,Z2816,Z2816⟩,(R Z4082 u96 96)⟩,⟨⟨Z997,Z5284,Z997,Z997⟩,⟨Z2085,(R Z6706 u64 64),Z2085,Z2085⟩,⟨(R u124 Z3085 124),Z7557,(R u124 Z3085 124),(R u124 Z3085 124)⟩,(R Z4422 u90 90)⟩⟩,⟨⟨⟨Z161,Z4747,Z161,Z161⟩,⟨Z1375,(R (R Z5613 u90 90) u96 96),Z1375,Z1375⟩,⟨(R u45 Z2337 45),(R (R Z6945 u64 64) u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3540⟩,⟨⟨(R u16 Z364 16),(R Z4937 u86 86),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2653 u60 60),Z7125,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3830⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5208 u86 86) u87 87),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1981,Z6432,Z1981,Z1981⟩,⟨(R (R Z2864 u24 24) u64 64),Z7439,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R Z4200 u87 87)⟩,⟨⟨Z1030,(R Z5328 u87 87),Z1030,Z1030⟩,⟨Z2175,Z6758,Z2175,Z2175⟩,⟨(R u109 Z3143 109),Z7595,(R u109 Z3143 109),(R u109 Z3143 109)⟩,(R Z4474 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4574 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1159,(R (R Z5437 u86 86) u90 90),Z1159,Z1159⟩,⟨(R u107 Z2229 107),Z6835,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3295 124),Z7695,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z191,(R Z4812 u86 86),Z191,Z191⟩,⟨Z1413,(R Z5753 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2514 113),(R Z6989 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3635⟩,⟨⟨(R u78 Z492 78),(R (R Z4977 u87 87) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u107 Z1818 107),(R (R Z6098 u64 64) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),Z7225,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3885⟩,⟨⟨Z901,(R (R Z5237 u90 90) u96 96),Z901,Z901⟩,⟨Z2038,Z6548,Z2038,Z2038⟩,⟨(R u113 Z2928 113),Z7477,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4628,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u88 (R Z1253 u86 86) 88) u96 96),(R Z5487 u86 86),(R (R u88 (R Z1253 u86 86) 88) u96 96),(R (R u88 (R Z1253 u86 86) 88) u96 96)⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z6877 u64 64),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3375,Z7750,Z3375,Z3375⟩⟩,⟨⟨(R Z272 u14 14),Z4842,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u94 (R u93 Z1493 93) 94),(R Z5778 u96 96),(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,⟨(R u49 Z2531 49),(R Z7022 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3716⟩,⟨⟨(R u107 Z556 107),(R Z5012 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1876,Z6298,Z1876,Z1876⟩,⟨(R (R Z2782 u86 86) u126 126),Z7281,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z4046⟩,⟨⟨Z962,(R Z5268 u96 96),Z962,Z962⟩,⟨(R u48 Z2063 48),Z6654,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7500 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩,(R Z4376 u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4720,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,(R Z5559 u87 87),Z1316,Z1316⟩,⟨(R u109 Z2318 109),(R (R Z6916 u64 64) u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3498,Z7835,Z3498,Z3498⟩⟩,⟨⟨Z341,(R Z4899 u126 126),Z341,Z341⟩,⟨Z1591,Z5962,Z1591,Z1591⟩,⟨(R u113 Z2605 113),Z7071,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3797⟩,⟨⟨(R Z613 u80 80),Z5046,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u109 Z1931 109),(R Z6346 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2830,Z7413,Z2830,Z2830⟩,Z4094⟩,⟨⟨Z1004,Z5291,Z1004,Z1004⟩,⟨Z2094,(R Z6716 u70 70),Z2094,Z2094⟩,⟨(R u124 Z3093 124),(R Z7563 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩,(R Z4434 u90 90)⟩⟩,⟨⟨⟨Z165,(R Z4771 u90 90),Z165,Z165⟩,⟨Z1388,(R (R Z5630 u90 90) u126 126),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6955 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3569⟩,⟨⟨(R u88 Z385 88),(R Z4942 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1755,(R Z6044 u70 70),Z1755,Z1755⟩,⟨(R u124 Z2663 124),Z7188,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3854⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z5213 u86 86),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R Z1991 u70 70),Z6442,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u88 Z2870 88),(R Z7443 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩,(R Z4214 u96 96)⟩,⟨⟨(R u88 Z1034 88),(R (R Z5342 u90 90) u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2196,Z6782,Z2196,Z2196⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7614,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4586 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,(R (R Z5452 u86 86) u126 126),Z1163,Z1163⟩,⟨(R u107 Z2234 107),(R Z6847 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3320,Z7714,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z195 1),(R Z4820 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1418,(R (R Z5759 u96 96) u126 126),Z1418,Z1418⟩,⟨(R u113 Z2518 113),(R Z6994 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3656⟩,⟨⟨(R u78 Z503 78),(R Z4985 u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,⟨Z2731,Z7242,Z2731,Z2731⟩,Z3982⟩,⟨⟨Z907,(R Z5241 u90 90),Z907,Z907⟩,⟨Z2046,Z6562,Z2046,Z2046⟩,⟨Z2946,Z7481,Z2946,Z2946⟩,(R (R Z4332 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4648,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1275 u29 29),(R (R Z5509 u87 87) u90 90),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2272 107),(R Z6883 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3388,Z7764,Z3388,Z3388⟩⟩,⟨⟨Z309,(R Z4859 u96 96),Z309,Z309⟩,⟨(R u94 (R u93 Z1499 93) 94),Z5790,(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,⟨(R u113 Z2551 113),(R Z7029 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩,⟨⟨(R u16 Z576 16),(R (R Z5019 u96 96) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1884,Z6310,Z1884,Z1884⟩,⟨(R (R Z2786 u86 86) u126 126),Z7288,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,(R Z4062 u86 86)⟩,⟨⟨(R Z984 u87 87),(R Z5273 u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u48 Z2067 48),Z6676,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R u107 Z3037 107),Z7527,(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4392 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4736 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1323,(R Z5590 u90 90),Z1323,Z1323⟩,⟨(R u109 Z2323 109),(R Z6936 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3506,(R Z7842 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R Z350 u87 87),(R Z4924 u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1614 93),Z5978,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2617 113),(R Z7081 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3817⟩,⟨⟨(R Z617 u80 80),(R Z5193 u86 86),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1956,Z6384,Z1956,Z1956⟩,⟨(R Z2837 u87 87),Z7419,(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4114 u126 126)⟩,⟨⟨(R u88 Z1020 88),Z5297,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z2100 u112 112),(R Z6724 u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 Z3099 124),Z7583,(R u124 Z3099 124),(R u124 Z3099 124)⟩,(R Z4446 u90 90)⟩⟩,⟨⟨⟨Z174,Z4776,Z174,Z174⟩,⟨Z1392,(R Z5663 u96 96),Z1392,Z1392⟩,⟨(R u49 Z2490 49),(R Z6961 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3581⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4954 u86 86),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1770,(R Z6062 u70 70),Z1770,Z1770⟩,⟨(R u124 Z2672 124),Z7194,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3873⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R Z5218 u86 86),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R Z1995 u70 70),Z6496,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2877,Z7450,Z2877,Z2877⟩,Z4228⟩,⟨⟨Z1046,(R Z5375 u96 96),Z1046,Z1046⟩,⟨Z2203,Z6790,Z2203,Z2203⟩,⟨(R (R Z3182 u30 30) u64 64),Z7619,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R (R Z5467 u86 86) u96 96),Z1167,Z1167⟩,⟨(R u107 Z2238 107),Z6866,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3337,Z7723,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z233 65),(R Z4829 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1425,(R Z5764 u96 96),Z1425,Z1425⟩,⟨(R u49 Z2523 49),(R (R Z7000 u64 64) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩,⟨⟨(R u43 Z522 43),(R Z4992 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1853,Z6206,Z1853,Z1853⟩,⟨Z2749,Z7251,Z2749,Z2749⟩,(R Z4000 u90 90)⟩,⟨⟨(R Z932 u86 86),(R Z5248 u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2050,Z6616,Z2050,Z2050⟩,⟨Z2965,(R Z7485 u64 64),Z2965,Z2965⟩,(R Z4356 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5519 u87 87) u90 90) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2299 45),(R Z6903 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,(R Z7816 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z323,(R Z4864 u96 96),Z323,Z323⟩,⟨Z1577,Z5798,Z1577,Z1577⟩,⟨(R u113 Z2555 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩,⟨⟨Z589,Z5023,Z589,Z589⟩,⟨Z1888,Z6328,Z1888,Z1888⟩,⟨Z2797,Z7400,Z2797,Z2797⟩,(R Z4070 u90 90)⟩,⟨⟨Z989,Z5278,Z989,Z989⟩,⟨Z2078,Z6694,Z2078,Z2078⟩,⟨(R u107 Z3045 107),Z7548,(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R (R Z4414 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4741 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,(R (R Z5608 u90 90) u96 96),Z1360,Z1360⟩,⟨(R u48 (R u45 Z2331 45) 48),(R Z6941 u70 70),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3524,Z7849,Z3524,Z3524⟩⟩,⟨⟨Z354,Z4929,Z354,Z354⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z6006,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R Z2649 u60 60),Z7092,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3825⟩,⟨⟨(R u16 Z729 16),(R Z5198 u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1966,Z6418,Z1966,Z1966⟩,⟨Z2841,Z7434,Z2841,Z2841⟩,Z4192⟩,⟨⟨(R u88 Z1026 88),(R Z5308 u126 126),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6728 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3103 124),Z7590,(R u124 Z3103 124),(R u124 Z3103 124)⟩,(R (R Z4462 u90 90) u126 126)⟩⟩,⟨⟨⟨Z180,(R Z4782 u126 126),Z180,Z180⟩,⟨Z1401,(R Z5668 u96 96),Z1401,Z1401⟩,⟨(R u113 Z2506 113),(R Z6967 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩,⟨⟨(R Z455 u77 77),(R Z4959 u86 86),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1778,(R Z6074 u70 70),Z1778,Z1778⟩,⟨(R u49 Z2682 49),Z7200,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3877⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5223 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z2017 u47 47),Z6520,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u88 Z2884 88),Z7466,(R u88 Z2884 88),(R u88 Z2884 88)⟩,(R Z4246 u126 126)⟩,⟨⟨(R Z1067 u29 29),(R Z5381 u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u43 Z2212 43),Z6808,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7627,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,(R Z4554 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4564 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R (R (R Z5429 u86 86) u87 87) u126 126),Z1105,Z1105⟩,⟨(R u107 Z2226 107),Z6815,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3258,Z7690,Z3258,Z3258⟩⟩,⟨⟨Z187,(R (R Z4803 u86 86) u96 96),Z187,Z187⟩,⟨Z1410,Z5683,Z1410,Z1410⟩,⟨(R u113 Z2511 113),(R Z6985 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩,⟨⟨Z483,(R Z4967 u87 87),Z483,Z483⟩,⟨Z1784,(R Z6086 u70 70),Z1784,Z1784⟩,⟨(R u113 Z2713 113),Z7220,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3882⟩,⟨⟨Z883,(R Z5231 u87 87),Z883,Z883⟩,⟨Z2025,Z6542,Z2025,Z2025⟩,⟨(R u49 Z2902 49),Z7474,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4256 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u96 96),(R Z5475 u86 86),(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u96 96),(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u96 96)⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6873 u64 64),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3359,(R Z7731 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4836 u90 90) u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u124 Z1449 124),(R (R Z5772 u96 96) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2528 49),(R Z7018 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3710⟩,⟨⟨(R u107 Z548 107),Z4998,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1867,(R Z6232 u64 64),Z1867,Z1867⟩,⟨Z2763,(R Z7271 u64 64),Z2763,Z2763⟩,Z4024⟩,⟨⟨Z958,Z5254,Z958,Z958⟩,⟨(R u48 Z2057 48),Z6638,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7495,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R (R Z4370 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4714 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1310,(R (R Z5545 u87 87) u96 96),Z1310,Z1310⟩,⟨(R u109 Z2314 109),(R Z6912 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3493,Z7828,Z3493,Z3493⟩⟩,⟨⟨Z331,(R Z4887 u126 126),Z331,Z331⟩,⟨Z1582,(R Z5826 u126 126),Z1582,Z1582⟩,⟨(R u49 Z2579 49),Z7039,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3773⟩,⟨⟨Z606,Z5035,Z606,Z606⟩,⟨(R u109 Z1924 109),Z6340,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2819,Z7409,Z2819,Z2819⟩,(R Z4084 u96 96)⟩,⟨⟨Z998,Z5286,Z998,Z998⟩,⟨Z2087,(R Z6710 u64 64),Z2087,Z2087⟩,⟨(R u124 Z3089 124),Z7558,(R u124 Z3089 124),(R u124 Z3089 124)⟩,(R Z4424 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4749 u126 126),Z162,Z162⟩,⟨Z1383,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1383,Z1383⟩,⟨(R u109 Z2360 109),(R Z6948 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3553⟩,⟨⟨Z366,(R Z4938 u87 87),Z366,Z366⟩,⟨Z1731,(R Z6028 u64 64),Z1731,Z1731⟩,⟨(R Z2654 u60 60),Z7134,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3831⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5209 u86 86) u90 90),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1983,Z6434,Z1983,Z1983⟩,⟨(R (R Z2865 u24 24) u64 64),Z7440,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R Z4202 u90 90)⟩,⟨⟨Z1031,(R (R Z5330 u87 87) u96 96),Z1031,Z1031⟩,⟨Z2176,Z6760,Z2176,Z2176⟩,⟨(R u109 Z3145 109),(R Z7596 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R Z4476 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4576 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R (R Z5444 u86 86) u96 96),Z1160,Z1160⟩,⟨(R u107 Z2230 107),(R Z6838 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z7696 u64 64),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z192,(R (R Z4813 u87 87) u90 90),Z192,Z192⟩,⟨Z1414,(R Z5754 u96 96),Z1414,Z1414⟩,⟨(R u113 Z2515 113),(R Z6990 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3639⟩,⟨⟨(R u78 Z496 78),(R Z4979 u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u107 Z1819 107),(R (R Z6100 u64 64) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2720 113),(R Z7226 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3886⟩,⟨⟨Z904,(R Z5238 u90 90),Z904,Z904⟩,⟨Z2041,Z6550,Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R Z7478 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4312⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4636,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,(R Z5488 u86 86),Z1254,Z1254⟩,⟨(R u48 (R u43 Z2249 43) 48),Z6878,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z3378,(R Z7753 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R Z273 u14 14),Z4843,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u94 (R u93 Z1494 93) 94),(R (R Z5784 u96 96) u126 126),(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,⟨(R u49 Z2532 49),(R Z7023 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3719⟩,⟨⟨(R u107 Z557 107),(R Z5013 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1877,Z6300,Z1877,Z1877⟩,⟨(R Z2783 u86 86),(R Z7282 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z4048⟩,⟨⟨Z970,(R Z5269 u96 96),Z970,Z970⟩,⟨(R u48 Z2064 48),Z6658,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7518,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩,(R (R Z4382 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4730 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1317,(R Z5560 u87 87),Z1317,Z1317⟩,⟨(R u109 Z2319 109),(R Z6932 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3500,(R Z7836 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z344,Z4921,Z344,Z344⟩,⟨Z1592,Z5970,Z1592,Z1592⟩,⟨(R u113 Z2612 113),Z7072,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3799⟩,⟨⟨(R Z614 u80 80),(R Z5052 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1939,(R Z6348 u64 64),Z1939,Z1939⟩,⟨Z2834,Z7415,Z2834,Z2834⟩,Z4096⟩,⟨⟨Z1005,Z5292,Z1005,Z1005⟩,⟨(R Z2096 u112 112),(R Z6718 u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u124 Z3094 124),(R Z7565 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩,(R Z4436 u90 90)⟩⟩,⟨⟨⟨Z166,Z4772,Z166,Z166⟩,⟨Z1389,(R (R Z5636 u90 90) u126 126),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6957 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3570⟩,⟨⟨Z386,Z4944,Z386,Z386⟩,⟨Z1756,(R Z6050 u70 70),Z1756,Z1756⟩,⟨(R u124 Z2665 124),Z7189,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3861⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z5214 u86 86),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R Z1992 u70 70),(R Z6446 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u88 Z2873 88),Z7445,(R u88 Z2873 88),(R u88 Z2873 88)⟩,(R Z4216 u96 96)⟩,⟨⟨Z1039,(R Z5353 u96 96),Z1039,Z1039⟩,⟨Z2199,Z6786,Z2199,Z2199⟩,⟨(R Z3179 u64 64),Z7616,(R Z3179 u64 64),(R Z3179 u64 64)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4588 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,(R (R Z5464 u86 86) u96 96),Z1164,Z1164⟩,⟨(R u107 Z2235 107),Z6857,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3322,(R Z7717 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4824 u87 87) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1419,(R Z5760 u96 96),Z1419,Z1419⟩,⟨(R u113 Z2519 113),(R Z6996 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩,⟨⟨(R Z509 u90 90),(R Z4987 u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1837,Z6178,Z1837,Z1837⟩,⟨Z2734,Z7244,Z2734,Z2734⟩,Z3984⟩,⟨⟨Z908,(R Z5243 u90 90),Z908,Z908⟩,⟨Z2047,Z6564,Z2047,Z2047⟩,⟨Z2952,(R Z7482 u64 64),Z2952,Z2952⟩,(R Z4340 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4652,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1276 u29 29),(R (R (R Z5511 u87 87) u90 90) u96 96),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6886 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3390,(R Z7765 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z310,(R Z4860 u96 96),Z310,Z310⟩,⟨(R u94 (R u93 Z1501 93) 94),Z5792,(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,⟨(R u113 Z2552 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩,⟨⟨(R u16 Z577 16),(R Z5020 u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1885,Z6312,Z1885,Z1885⟩,⟨Z2787,(R Z7289 u64 64),Z2787,Z2787⟩,(R Z4064 u86 86)⟩,⟨⟨(R Z985 u87 87),(R (R Z5275 u96 96) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u48 Z2069 48),(R Z6686 u64 64),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨(R u107 Z3041 107),Z7528,(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R Z4398 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4737 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,(R Z5591 u90 90),Z1327,Z1327⟩,⟨(R u109 Z2325 109),(R Z6938 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3517,Z7843,Z3517,Z3517⟩⟩,⟨⟨(R Z351 u87 87),Z4925,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1617,Z5986,Z1617,Z1617⟩,⟨Z2626,Z7084,Z2626,Z2626⟩,Z3820⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z5194 u87 87),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z1959,(R Z6398 u64 64),Z1959,Z1959⟩,⟨(R Z2838 u87 87),Z7420,(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z4118⟩,⟨⟨(R u88 Z1021 88),Z5299,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z2101 u112 112),(R Z6725 u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u124 Z3100 124),Z7584,(R u124 Z3100 124),(R u124 Z3100 124)⟩,(R Z4448 u90 90)⟩⟩,⟨⟨⟨Z175,Z4777,Z175,Z175⟩,⟨Z1394,(R Z5664 u96 96),Z1394,Z1394⟩,⟨(R u49 Z2495 49),(R Z6963 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3582⟩,⟨⟨(R u1 Z414 1),(R (R Z4956 u86 86) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1771,(R Z6064 u70 70),Z1771,Z1771⟩,⟨(R u124 Z2674 124),Z7195,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5220 u86 86) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1996,Z6506,Z1996,Z1996⟩,⟨(R u88 Z2879 88),Z7451,(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4230⟩,⟨⟨(R Z1063 u29 29),(R Z5376 u96 96),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z2204,(R Z6792 u64 64),Z2204,Z2204⟩,⟨(R (R Z3184 u30 30) u64 64),Z7623,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩,(R Z4506 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4600,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,(R (R Z5469 u86 86) u96 96),Z1168,Z1168⟩,⟨(R u107 Z2239 107),Z6869,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3351,(R Z7726 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z239 65),(R Z4830 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1427,(R (R Z5766 u96 96) u126 126),Z1427,Z1427⟩,⟨(R u49 Z2524 49),(R Z7012 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3686⟩,⟨⟨(R u43 Z531 43),Z4993,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1856,Z6212,Z1856,Z1856⟩,⟨Z2750,Z7253,Z2750,Z2750⟩,Z4002⟩,⟨⟨(R Z933 u90 90),Z5249,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u48 Z2051 48),(R Z6626 u64 64),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R Z2970 u60 60),(R Z7487 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4362 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R (R Z5522 u87 87) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2300 45),(R Z6904 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3434,(R Z7817 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z324,(R (R Z4866 u96 96) u126 126),Z324,Z324⟩,⟨Z1578,(R Z5805 u126 126),Z1578,Z1578⟩,⟨(R u113 Z2556 113),(R Z7034 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩,⟨⟨Z593,(R Z5027 u126 126),Z593,Z593⟩,⟨Z1889,Z6332,Z1889,Z1889⟩,⟨Z2807,Z7401,Z2807,Z2807⟩,(R Z4072 u90 90)⟩,⟨⟨Z991,Z5279,Z991,Z991⟩,⟨Z2079,Z6696,Z2079,Z2079⟩,⟨(R u124 Z3079 124),Z7552,(R u124 Z3079 124),(R u124 Z3079 124)⟩,(R (R Z4416 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4742,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1362,(R (R Z5609 u90 90) u96 96),Z1362,Z1362⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z6942 u70 70),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z3525,(R Z7851 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R u16 Z355 16),Z4931,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6008,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2650 u60 60),Z7097,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3826⟩,⟨⟨(R u16 Z732 16),Z5202,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1969,Z6422,Z1969,Z1969⟩,⟨Z2843,Z7436,Z2843,Z2843⟩,(R Z4194 u86 86)⟩,⟨⟨(R u88 Z1027 88),(R Z5312 u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6729 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3104 124),Z7591,(R u124 Z3104 124),(R u124 Z3104 124)⟩,(R (R Z4464 u90 90) u126 126)⟩⟩,⟨⟨⟨Z182,Z4783,Z182,Z182⟩,⟨Z1403,(R (R Z5670 u96 96) u126 126),Z1403,Z1403⟩,⟨(R u113 Z2507 113),(R Z6968 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩,⟨⟨Z459,(R Z4960 u86 86),Z459,Z459⟩,⟨Z1779,(R Z6078 u70 70),Z1779,Z1779⟩,⟨(R u49 Z2688 49),(R Z7201 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5225 u87 87) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z2018 u47 47),Z6526,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u88 Z2885 88),(R Z7467 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩,(R Z4248 u126 126)⟩,⟨⟨(R Z1068 u29 29),(R Z5417 u126 126),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u43 Z2213 43),Z6811,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7628,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩,(R Z4556 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21455 ok21455)
