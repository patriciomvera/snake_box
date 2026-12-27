import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s38137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 130857453863016) (lf 57349)) (node (lf 26940786663461) (lf 116561319755860) (lf 9003056057440805912656) (lf 26940786663461)) (node (lf 44535120437257) (lf 7600923341861002149928) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642343) (lf 116011227922492) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92918464454791) (lf 734170311808974864) (lf 8707745998485074772004) (lf 92918464454791)) (node (lf 16040468647) (lf 1080943082922786832) (lf 16040468647) (lf 16040468647)) (node (lf 1712209) (lf 1080958476622889004) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 8707628889501600137224) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1225023080250851336) (lf 819741998096760862) (lf 8560226092389193351210) (lf 1225023080250851336)) (node (lf 7852236851) (lf 7379517368183718068248) (lf 7852236851) (lf 7852236851)) (node (lf 581655) (lf 8855337980866691924032) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 97866467393556) (lf 16577880247) (lf 16577880247))) (node (node (lf 972861642219094152) (lf 100066497495094) (lf 1153029268692303922) (lf 972861642219094152)) (node (lf 34638576148511) (lf 7379517371482252951582) (lf 34638576148511) (lf 34638576148511)) (node (lf 193520556802136) (lf 14161412144) (lf 193520556802136) (lf 193520556802136)) (node (lf 3473695) (lf 127554489745446) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3440993) (lf 6494019616045590200356) (lf 1335443)) (node (lf 101716168335497) (lf 8855121781696298680336) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 8265069178910537269288) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 1062977069569114216) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793297612932) (lf 864770297789153296) (lf 792724797909237798) (lf 7379454317793297612932)) (node (lf 1071953479747289230) (lf 954842291477512208) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843418129) (lf 7822320307239519846454) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 1044909887320457224) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 1080953531370700830) (lf 936849889374634032) (lf 10403094675)) (node (lf 101717107957927) (lf 7600923333064909127704) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023575) (lf 1080969471739166784) (lf 2023575) (lf 2023575)) (node (lf 17249034477) (lf 1153011674492731412) (lf 17249034477) (lf 17249034477))) (node (node (lf 1261716) (lf 113262784528442) (lf 1044942878038360132) (lf 1261716)) (node (lf 106115691389105) (lf 864777994974527518) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 2097375) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 104465416306736) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1613957) (lf 3195245) (lf 7674638258362913259556) (lf 1613957)) (node (lf 8560118009301034107016) (lf 7084306408210998558736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7181295691) (lf 864785690750566444) (lf 7181295691) (lf 7181295691)) (node (lf 16846282987) (lf 9127297032) (lf 16846282987) (lf 16846282987))) (node (node (lf 11611021445) (lf 734173610880778264) (lf 8781695105466144456742) (lf 11611021445)) (node (lf 11216124835161333661736) (lf 6715326495137909162008) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080987069898670280) (lf 900825483422728250) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419314385) (lf 1153051256106614792) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408773) (lf 927848736896958504) (lf 9002866888664269963312) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 7822347312344609701912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 1008919572671742028) (lf 15101272265) (lf 15101272265)) (node (lf 141303419248833) (lf 1062950677062189076) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 417827) (lf 927848738507571264) (lf 936856480001851452) (lf 417827)) (node (lf 1613893) (lf 927828392710619166) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1099000915631702052) (lf 7315693637) (lf 7315693637)) (node (lf 3375425) (lf 17181327410) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 1062950678135930916) (lf 13355835527)) (node (lf 59927477755949) (lf 774698308798349328) (lf 59927477755949) (lf 59927477755949)) (node (lf 12322920481182758551622) (lf 7600959372857044434988) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906676909) (lf 8707601867903835865096) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671497359) (lf 107212584878104) (lf 101166478753834) (lf 10671497359)) (node (lf 106114751766673) (lf 7822176175558769311768) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632852) (lf 131948912148538) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 738668408241160206) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 94568939356204) (lf 101167015624754) (lf 12282159239)) (node (lf 34638576115755) (lf 7822176178857304195102) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 1080987063925211232) (lf 1728715) (lf 1728715)) (node (lf 3375377) (lf 12349374500) (lf 3375377) (lf 3375377))) (node (node (lf 10846928731713944436742) (lf 109964249989192) (lf 8707800055974254477374) (lf 10846928731713944436742)) (node (lf 6912860231) (lf 774711502937882664) (lf 6912860231) (lf 6912860231)) (node (lf 7449944167) (lf 950363986791481392) (lf 7449944167) (lf 7449944167)) (node (lf 3457353) (lf 2097212) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 134156257230956) (lf 1106053)) (node (lf 57727649128487) (lf 123158389522528) (lf 9003083079038570184784) (lf 57727649128487)) (node (lf 99135164195684672269221896) (lf 864783495485456424) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500738601) (lf 129757338239036) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 110512261111943) (lf 878288798419763216) (lf 1153035864822644772) (lf 110512261111943)) (node (lf 12819194023) (lf 7600923328666862616592) (lf 12819194023) (lf 12819194023)) (node (lf 44535523155985) (lf 927841584031416374) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946225) (lf 7231916385199915925512) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1225023082331250696) (lf 864777994168983582) (lf 8707908131370195288106) (lf 1225023082331250696)) (node (lf 4093943829) (lf 8855256894083166552088) (lf 4093943829) (lf 4093943829)) (node (lf 1827033) (lf 1008911876090331200) (lf 1827033) (lf 1827033)) (node (lf 1693419988264583272) (lf 114359142055956) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 1008913531129298998) (lf 1153055656971763762) (lf 1269787)) (node (lf 12953575607) (lf 8264961087021922041886) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564909264) (lf 1728696) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195173) (lf 97867943788586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 7010528450110397169700) (lf 1409359877)) (node (lf 97318121808009) (lf 6715326490739862650896) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 954855488033030184) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 1071986467847127148) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2885804043) (lf 79169938022416) (lf 9002812839971183280166) (lf 2885804043)) (node (lf 1450033) (lf 7822347307946563190800) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 1008906378532192310) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363561) (lf 140746615652360) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 774711505823563816) (lf 140749837828144) (lf 1220629)) (node (lf 105015777091735) (lf 864774699392434200) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 1080973869248512072) (lf 5973385289) (lf 5973385289)) (node (lf 17181917428) (lf 792714902304587796) (lf 17181917428) (lf 17181917428))) (node (node (lf 1288063580369010702) (lf 123158389325882) (lf 1098992670636671056) (lf 1288063580369010702)) (node (lf 106115624272048) (lf 8855301933377975222302) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990891) (lf 950356289404665892) (lf 1990891) (lf 1990891)) (node (lf 3326257) (lf 129754184122416) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1105927) (lf 3162479) (lf 1153018272636338212) (lf 1105927)) (node (lf 11611234443) (lf 7822176171160722800656) (lf 11611234443) (lf 11611234443)) (node (lf 1053955576127045770) (lf 954857684640153644) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 127552476479496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 774702703288090648) (lf 792726996932493354) (lf 1171471)) (node (lf 11879686313) (lf 711652309108768792) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609906933904) (lf 1008911876090232890) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464107210014928) (lf 93468018163726) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2080579607) (lf 1080971124227833896) (lf 8560226095687728234544) (lf 2080579607)) (node (lf 106115288719513) (lf 8855392002071987912728) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 116556286296140) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 882786895388966932) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 1008913531800387648) (lf 1044949469739221052) (lf 1466531)) (node (lf 46734412128261) (lf 8855446048566051340318) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 122607895887910) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 15570763880) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3187075) (lf 882795691481989156) (lf 1122313)) (node (lf 11611234469) (lf 819734302119346192) (lf 11611234469) (lf 11611234469)) (node (lf 12322920480632667160590) (lf 900814491527741484) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856929871) (lf 6494001586253917896712) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113810124955787) (lf 1080953530968047640) (lf 855777391849996330) (lf 113810124955787)) (node (lf 132503030800529) (lf 6715389545532692463640) (lf 132503030800529) (lf 132503030800529)) (node (lf 134704470204565) (lf 1080977167783411770) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306159701) (lf 8707628892800135020558) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1261021641035644936) (lf 954870334929666092) (lf 1071957878330212402) (lf 1261021641035644936)) (node (lf 4362575931) (lf 6715389548831227346974) (lf 4362575931) (lf 4362575931)) (node (lf 1663131) (lf 1004399483054063624) (lf 1663131) (lf 1663131)) (node (lf 3490065) (lf 114360215797796) (lf 3490065) (lf 3490065))) (node (node (lf 12282306727) (lf 123158389325900) (lf 8781695118660283990078) (lf 12282306727)) (node (lf 15503794375) (lf 7822239234749645635624) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 1044951123838697520) (lf 6912794663) (lf 6912794663)) (node (lf 3440973) (lf 129755123646526) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 6272640672762163413028) (lf 1597573)) (node (lf 57727112224777) (lf 6198790635077291409424) (lf 1153051262549065832) (lf 57727112224777)) (node (lf 114912455614661) (lf 8265042157312772997160) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 1044951124778221630) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110512261111941) (lf 819744752043212816) (lf 9003074047650059616292) (lf 110512261111941)) (node (lf 16040583339) (lf 864770301345923088) (lf 16040583339) (lf 16040583339)) (node (lf 62128917192783) (lf 100063611666486) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 801715504489578504) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059465) (lf 900809546275553310) (lf 828760199782613040) (lf 114908697059465)) (node (lf 1499191) (lf 83567984459800) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 8265069192104676802624) (lf 1728711) (lf 1728711)) (node (lf 1693419988130267224) (lf 6493992585651732906004) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3959644179) (lf 107214598504502) (lf 127555697705020) (lf 3959644179)) (node (lf 105565935550622) (lf 900806791725006878) (lf 105565935550622) (lf 105565935550622)) (node (lf 1153045214564909264) (lf 13154017348) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211559) (lf 114360618450986) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 8707628904894762926116) (lf 4630683653)) (node (lf 128104447385737) (lf 711647911062257680) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 819749694074175532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1152999579059339272) (lf 7449976939) (lf 7449976939))) (node (node (lf 1663115) (lf 1008885487811190800) (lf 882796790993616934) (lf 1663115)) (node (lf 35737416605713) (lf 8265096187314162008080) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858284177) (lf 8265069186607118663734) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363505) (lf 8560172030501967134728) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5704458261) (lf 92369915953192) (lf 1044931877553012784) (lf 5704458261)) (node (lf 105015642841239) (lf 8265042148516679974936) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 927851482454802504) (lf 8120967257) (lf 8120967257)) (node (lf 210014909153390) (lf 801722101559345172) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 999886538786652302) (lf 131954482479162) (lf 1099008063799459948) (lf 999886538786652302)) (node (lf 140750441873584) (lf 8855337962174994251806) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990819) (lf 116009483075620) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 12349489202) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764852231) (lf 3441009) (lf 7674647265562168016932) (lf 4764852231)) (node (lf 26941055131685) (lf 6715389541134645952528) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052440094493458500) (lf 7379562415175108132908) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129722466349) (lf 6125057697579801018376) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43432789794827) (lf 89620398686232) (lf 8560081977201117233194) (lf 43432789794827)) (node (lf 12953460905) (lf 8855148807692109463576) (lf 12953460905) (lf 12953460905)) (node (lf 1745107) (lf 927851479636181050) (lf 1745107) (lf 1745107)) (node (lf 9445818464106941382832) (lf 9529950222) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10268893331) (lf 94568939208748) (lf 1153035865627951152) (lf 10268893331)) (node (lf 105565532897448) (lf 1080947481506611224) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007699) (lf 8265096221399022469198) (lf 1007699) (lf 1007699)) (node (lf 3326211) (lf 140747420958740) (lf 3326211) (lf 3326211))) (node (node (lf 125905692598437) (lf 107215269593152) (lf 1062977062656868412) (lf 125905692598437)) (node (lf 117111478853765) (lf 774711498777133096) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 122606955495466) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 2097336) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 1098968476816998436) (lf 40133852274697)) (node (lf 15906218149) (lf 8855256889685120040976) (lf 15906218149) (lf 15906218149)) (node (lf 114912858267791) (lf 94566053675052) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503521126143666995278) (lf 8707610875103090622472) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892706439) (lf 756691601501478942) (lf 1062942977796046890) (lf 13892706439)) (node (lf 7718002739) (lf 774702703892070424) (lf 7718002739) (lf 7718002739)) (node (lf 9002984002601856041108) (lf 116556286296122) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131093) (lf 936826793187835918) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261056275853262856) (lf 1080971124496269356) (lf 936846584397135922) (lf 1261056275853262856)) (node (lf 1423172670715281452) (lf 774706002426953758) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510321741) (lf 140752454746120) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 134151425392676) (lf 3408153) (lf 3408153))) (node (node (lf 127005875314855) (lf 1008919579315667022) (lf 1153051259730493502) (lf 127005875314855)) (node (lf 15503777927) (lf 900812289283145768) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 1071972721602969648) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 130855037943876) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 7010510435711887654948) (lf 1597575)) (node (lf 101716168335525) (lf 7379382255796850196496) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 954855485617045544) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 1044951125180874820) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261243017) (lf 89619861815312) (lf 765703200144965670) (lf 110512261243017)) (node (lf 16040386703) (lf 8265042144118633463824) (lf 16040386703) (lf 16040386703)) (node (lf 62127843418185) (lf 8265006136212335362102) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 140749837500424) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202705) (lf 954852741804097566) (lf 9002812845468741419056) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 1080947480969297944) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023647) (lf 8855392024062220468288) (lf 2023647) (lf 2023647)) (node (lf 1007675) (lf 7010501419716539875348) (lf 1007675) (lf 1007675))) (node (node (lf 1269899) (lf 109964249595962) (lf 936853188446388286) (lf 1269899)) (node (lf 175926223028284) (lf 1008893184392511518) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 15570985064) (lf 1925349) (lf 1925349)) (node (lf 3457321) (lf 17181261866) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 828759099465662500) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 8855148803294062952464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663051) (lf 7600878308063751618604) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 93467615510536) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187979) (lf 79172890550288) (lf 8560145025396877279270) (lf 1187979)) (node (lf 62126769446953) (lf 1008885489422041104) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 954863184614424630) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 8707800026287440527368) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408787) (lf 864783498371137576) (lf 7674701315354766327856) (lf 14295408787)) (node (lf 135802505322663) (lf 954846689524023320) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 8855446071655795523656) (lf 8120901657) (lf 8120901657)) (node (lf 1720442135784570942) (lf 9002812830075578630164) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 8191210140077751713934) (lf 900827140743299136) (lf 1044939574134423612) (lf 8191210140077751713934)) (node (lf 614467) (lf 1008893184392658974) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1004417077119418404) (lf 7315726437) (lf 7315726437)) (node (lf 3195197) (lf 127555295051826) (lf 3195197) (lf 3195197)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 101166076100644) (lf 11208302727)) (node (lf 59926403964965) (lf 774698305845559312) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 8265006130714777223212) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 738665109706276872) (lf 15906726061) (lf 15906726061))) (node (node (lf 113809185431691) (lf 878307490654584856) (lf 828760199379959850) (lf 113809185431691)) (node (lf 16174817457) (lf 7084306412609045069848) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 109959216431162) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 134149948997646) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546515) (lf 864785690951942188) (lf 8781713125362212110384) (lf 10671546515)) (node (lf 34638710399027) (lf 7084306415907579953182) (lf 34638710399027) (lf 34638710399027)) (node (lf 12765696388744587329562) (lf 1080977168320561230) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567))) (node (node (lf 8412490009117514285188) (lf 1080973874818842696) (lf 140753326932028) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 7600833269868454576168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 116010826203184) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 15570108476) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 9002866882067200196644) (lf 79791760605869319544422404)) (node (lf 11879669903) (lf 79169937948688) (lf 11879669903) (lf 11879669903)) (node (lf 8191291231262545068174) (lf 8265096202707324796972) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 765686707470549000) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175854089) (lf 774708756708950046) (lf 1153025969620500522) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 8855211858086892765208) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 900825483691229248) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 1153025967741452302) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 864791194952532022) (lf 140749434224690) (lf 101715094446217)) (node (lf 4362592315) (lf 8855211861385427648542) (lf 4362592315) (lf 4362592315)) (node (lf 1826975) (lf 14161313828) (lf 1826975) (lf 1826975)) (node (lf 3522841) (lf 12349390886) (lf 3522841) (lf 3522841))) (node (node (lf 15503515783) (lf 1008922875703066708) (lf 1153049061109858372) (lf 15503515783)) (node (lf 40136939708425) (lf 1080956277062320168) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1099000916571226162) (lf 16577781927) (lf 16577781927)) (node (lf 3490127) (lf 130855843250256) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 134155988795496) (lf 90117)) (node (lf 22542605918217) (lf 1080987066810892384) (lf 1153049061915164752) (lf 22542605918217)) (node (lf 57729259970569) (lf 7822284270745919422504) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 122608297689148) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 110510650499207) (lf 684626312694005776) (lf 1153029267752779812) (lf 110510650499207)) (node (lf 12819243151) (lf 79172890738704) (lf 12819243151) (lf 12819243151)) (node (lf 44535523156041) (lf 864791188308705334) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 1153014972222357512) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605750792) (lf 878301993499017246) (lf 8707800044979138199594) (lf 10035389090457605750792)) (node (lf 3422855189) (lf 819738700165857304) (lf 3422855189) (lf 3422855189)) (node (lf 974871) (lf 900825486644019264) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 12349243412) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878684850667668) (lf 107214598144054) (lf 1153035865762168882) (lf 972878684850667668)) (node (lf 4228341815) (lf 819741998700740638) (lf 4228341815) (lf 4228341815)) (node (lf 193520556802128) (lf 14966718512) (lf 193520556802128) (lf 193520556802128)) (node (lf 3490079) (lf 134151559610406) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3473761) (lf 6567806592340562624548) (lf 1597587)) (node (lf 128105521160359) (lf 684626316250775568) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 927833890268758056) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 1071984268823871592) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7379454317793767399558) (lf 878307490117713936) (lf 8560081975002093977638) (lf 7379454317793767399558)) (node (lf 1071961176731369614) (lf 1008885487811264528) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192777) (lf 8855337975369133785142) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 1062924286098374664) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013707411) (lf 1080971123556745246) (lf 1044936280431722544) (lf 12013707411)) (node (lf 101717107957911) (lf 7822284261949826400280) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002143725928598) (lf 927851479636213832) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846332141) (lf 7231889370199221420052) (lf 16846332141) (lf 16846332141))) (node (node (lf 1302559) (lf 116559171977274) (lf 140750643200068) (lf 1302559)) (node (lf 141300197744825) (lf 7600923336363444011038) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 1004393987374891044) (lf 1990887) (lf 1990887)) (node (lf 3522861) (lf 107763951239216) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3244397) (lf 8560081973902582349860) (lf 11074183301)) (node (lf 10994520700901422022666) (lf 7379454313390888255504) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15772278987) (lf 900814488306401324) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 104462731952136) (lf 16040943819) (lf 16040943819))) (node (node (lf 1417361) (lf 878288798956634136) (lf 1153049059096592422) (lf 1417361)) (node (lf 11216124835161333661712) (lf 711652307900809240) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1008921229322158224) (lf 105558217064506) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419314353) (lf 1153052355618258952) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 954846693886673028) (lf 1008898686447255592) (lf 1153025970023153712) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 8855364980474223640600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 1080977167783411788) (lf 15101272217) (lf 15101272217)) (node (lf 141303352131776) (lf 1098979474081218580) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1351843) (lf 954868685058244672) (lf 1044942872669356092) (lf 1351843)) (node (lf 46734412161093) (lf 8265096195010743402526) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 140752454975524) (lf 7315693605) (lf 7315693605)) (node (lf 3408193) (lf 1507388) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3473785) (lf 1098979475154960420) (lf 11208417415)) (node (lf 59927477723173) (lf 819734300911386640) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322785372643846045710) (lf 7822320301741961707564) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1080994218402152620) (lf 8781388844198808289288) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113810124972175) (lf 927848735823216664) (lf 855785095679164458) (lf 113810124972175)) (node (lf 132504104607917) (lf 8264898033328603856920) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974708232082422267924) (lf 8053686330) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846315699) (lf 8560027918612425900046) (lf 16846315699) (lf 16846315699))) (node (node (lf 6715326495144419672198) (lf 107213927055404) (lf 855785096216035378) (lf 6715326495144419672198)) (node (lf 34638576115739) (lf 8264898036627138740254) (lf 34638576115739) (lf 34638576115739)) (node (lf 2056403) (lf 1004392885984198664) (lf 2056403) (lf 2056403)) (node (lf 3408145) (lf 11006345252) (lf 3408145) (lf 3408145))) (node (node (lf 10847144912192706764834) (lf 116559171977292) (lf 8781587032269226901566) (lf 10847144912192706764834)) (node (lf 5302181895) (lf 819747495050919976) (lf 5302181895) (lf 5302181895)) (node (lf 7047274567) (lf 950367285326413872) (lf 7047274567) (lf 7047274567)) (node (lf 3539273) (lf 107764890763326) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 17181802604) (lf 1138821)) (node (lf 57727112241161) (lf 131952335061104) (lf 1153052360450097232) (lf 57727112241161)) (node (lf 99135754527523827993837576) (lf 900812289551695912) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642313) (lf 134155384815676) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 84122371432581) (lf 774698303698001936) (lf 8707908128071660404772) (lf 84122371432581)) (node (lf 11476983951) (lf 7822284257551779889168) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412361) (lf 954863182198292534) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 8560081958509419560968) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956873) (lf 864780749256523806) (lf 1153049059365027882) (lf 9731956873)) (node (lf 7852236837) (lf 819738703118647320) (lf 7852236837) (lf 7852236837)) (node (lf 1777863) (lf 1080969471202000960) (lf 1777863) (lf 1777863)) (node (lf 1693419988264583256) (lf 127553281785876) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2080595987) (lf 1080963977066709046) (lf 104465953177660) (lf 2080595987)) (node (lf 106115691372703) (lf 8855256897381701435422) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958062288) (lf 1827000) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227941) (lf 12349423658) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 7231889378995314442276) (lf 2483101701)) (node (lf 128104984289445) (lf 711647909854298128) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906121) (lf 8855446054063609479208) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110232232) (lf 140753462091886) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1171595) (lf 107212048007184) (lf 101166210318374) (lf 1171595)) (node (lf 35737416605737) (lf 8265069165716397735952) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553901283135817486237712) (lf 1080963973643862070) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074449) (lf 8560145008904202862600) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677893651) (lf 878296496611885096) (lf 855780690384879664) (lf 1677893651)) (node (lf 135802505339063) (lf 900803493458673688) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 109959216463944) (lf 8120901717) (lf 8120901717)) (node (lf 17181917420) (lf 7010555462912068419604) (lf 17181917420) (lf 17181917420))) (node (node (lf 1288063580368977934) (lf 131948912001059) (lf 140751448506448) (lf 1288063580368977934)) (node (lf 1153027620231119024) (lf 864777997927317534) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925315) (lf 1004399484933111844) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 130853695766576) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3211631) (lf 828760198977306660) (lf 1006706695)) (node (lf 15772000427) (lf 8264898028930557345808) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 1008900880973905964) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204103) (lf 878296495538143256) (lf 7010555475006696325162) (lf 17043571204103)) (node (lf 12953460909) (lf 7600770210677578252312) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898621072) (lf 1080969471201902650) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014896) (lf 96766553096206) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1677910023) (lf 107213658980392) (lf 8707800048277673082928) (lf 1677910023)) (node (lf 101717107875993) (lf 954846691940007960) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007709) (lf 1080987063388209228) (lf 1007709) (lf 1007709)) (node (lf 3227907) (lf 936830091722719252) (lf 3227907) (lf 3227907))) (node (node (lf 3020234789) (lf 1080969474624847936) (lf 1062963868517138492) (lf 3020234789)) (node (lf 97926681079912863791333380) (lf 1008893186003435550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1044957720237375526) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 15839199340) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852209159) (lf 3219847) (lf 936838887815741476) (lf 40133852209159)) (node (lf 15906218155) (lf 7600878292670588829712) (lf 15906218155) (lf 15906218155)) (node (lf 114912858300615) (lf 927836086473424940) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 747672308961034248) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 1080971123154092056) (lf 882798990016872490) (lf 13892706443)) (node (lf 132504104607889) (lf 774702702684110872) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098997070630109380) (lf 113257751363642) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131123) (lf 1153014972625010702) (lf 8121131123) (lf 8121131123))) (node (node (lf 10330573011789929414664) (lf 1008900885470511148) (lf 1098979476094484530) (lf 10330573011789929414664)) (node (lf 35738222026797) (lf 774706001218994206) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056347) (lf 116007604027400) (lf 2056347) (lf 2056347)) (node (lf 3522833) (lf 127554355527716) (lf 3522833) (lf 3522833))) (node (node (lf 11342766215) (lf 131954482479180) (lf 9003056047545201262654) (lf 11342766215)) (node (lf 13490512007) (lf 8264961092519480180776) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 1044957720908464176) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 134153170223166) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 6494001601647080685604) (lf 1138823)) (node (lf 57727649128457) (lf 6346364587667236257808) (lf 1153052362060709992) (lf 57727649128457)) (node (lf 128106595147973) (lf 8855337967672552390696) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1062965523287736382) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92919001391241) (lf 819734301515366416) (lf 1153051257985663012) (lf 92919001391241)) (node (lf 16040419471) (lf 900799095412162576) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412305) (lf 7379562420672666271798) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 101164197052424) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114910844559503) (lf 900827138461597726) (lf 801737494722134064) (lf 114910844559503)) (node (lf 34638307680295) (lf 927825091356999704) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 8855365002464456196160) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 6567779561946705330196) (lf 2056315) (lf 2056315))) (node (node (lf 3959644171) (lf 105564055535674) (lf 129754720993340) (lf 3959644171)) (node (lf 1581121) (lf 86866519343134) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 14161576004) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 127554758180906) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 9002776810074652622884) (lf 4630814725)) (node (lf 101716705222793) (lf 7600770206279531741200) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262138234951729288) (lf 7084369473998944649260) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 666607515668217864) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403045515) (lf 1008913528579162128) (lf 1044926379994873894) (lf 10403045515)) (node (lf 62126769446957) (lf 8855391997673941401616) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 8855364996966898057270) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 8707745983091911983112) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981044251920580612) (lf 92363473502248) (lf 1062946276330930224) (lf 10182981044251920580612)) (node (lf 135802505322675) (lf 8855337958876459368472) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288921) (lf 8265096218100487585864) (lf 6510288921) (lf 6510288921)) (node (lf 210014909153342) (lf 7010564470111323176980) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 999903581552459926) (lf 10939727930) (lf 140753327554668) (lf 999903581552459926)) (node (lf 1597507) (lf 900806794946347038) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 122606552842276) (lf 1597603) (lf 1597603)) (node (lf 3522871) (lf 11945869362) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 8707664933691781955620) (lf 4765048839)) (node (lf 33538393350187) (lf 774698304637599760) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124497688531386436) (lf 864785691555921964) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13429734148749317144620) (lf 6272631650169745866760) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961376916589078724614) (lf 83567380480024) (lf 8707655929791062081578) (lf 9961376916589078724614)) (node (lf 11879653521) (lf 711652312061558808) (lf 11879653521) (lf 11879653521)) (node (lf 1728707) (lf 954873077803057210) (lf 1728707) (lf 1728707)) (node (lf 9445818463007429755056) (lf 104463134605326) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671562903) (lf 107213926907948) (lf 8707908134668730171440) (lf 10671562903)) (node (lf 105565532897432) (lf 6346436652957855711262) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007691) (lf 8855392031758801862734) (lf 1007691) (lf 1007691)) (node (lf 3350935) (lf 9002866873271107174420) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 109964249628744) (lf 1071984262045827132) (lf 125905692565637)) (node (lf 1026937276696404162) (lf 7084324435803647606824) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 1004417077522071594) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 12751192124) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 140748494700580) (lf 40134926016521)) (node (lf 1062946280693907620) (lf 819734305072136208) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405666967695) (lf 7822347323339725979692) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 8781397851398063046664) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13892837519) (lf 756694358199435294) (lf 1098971775351881770) (lf 13892837519)) (node (lf 133602945163411) (lf 7600833261072361553944) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098995421161226388) (lf 1080987063388209210) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662549) (lf 1062927584633257998) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261056275853246472) (lf 94568939716652) (lf 1044932977064640562) (lf 1261056275853246472)) (node (lf 1564735) (lf 7600833264370896437278) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 14966439950) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 17181212708) (lf 3424537) (lf 3424537))) (node (node (lf 127004935774343) (lf 1080977171206242382) (lf 8707800059272789360708) (lf 127004935774343)) (node (lf 8486430125394151096454) (lf 92364077482024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 1098994319367241776) (lf 16577847527) (lf 16577847527)) (node (lf 3408207) (lf 17181474884) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 8560036937906308562980) (lf 1204363)) (node (lf 92919941079177) (lf 684626313297985552) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013061) (lf 1008898681950797864) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388489) (lf 140752455237700) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 6198790635083801870468) (lf 79169333968912) (lf 8560054953404329705510) (lf 6198790635083801870468)) (node (lf 16040583311) (lf 8855337954478412857360) (lf 16040583311) (lf 16040583311)) (node (lf 44535388905489) (lf 8855301946572114755638) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510795824) (lf 855758700152324104) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 936845489248256136) (lf 954870333990141982) (lf 1153019372953288752) (lf 936845489248256136)) (node (lf 11437512780695877238806) (lf 83570937249816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826967) (lf 954868682172563520) (lf 1826967) (lf 1826967)) (node (lf 2056435) (lf 7674584206371291693076) (lf 2056435) (lf 2056435))) (node (node (lf 10671579283) (lf 10939367482) (lf 1044939579503476798) (lf 10671579283)) (node (lf 1441187619047702576) (lf 1080950779504181278) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 15571083368) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 97868346441776) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 792723698397610020) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 711647914015047696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 7822239236948668891180) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 96766150443016) (lf 16846266603) (lf 16846266603))) (node (node (lf 11611021451) (lf 89619862323216) (lf 8707718977986822127654) (lf 11611021451)) (node (lf 62125695639569) (lf 1080943083460100112) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085524113) (lf 8855446061760190873654) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347153) (lf 8707908112678497615880) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268876933) (lf 864783491928686632) (lf 8560145030894435418160) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 1008889885857775640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 1008916275747618888) (lf 15101272277) (lf 15101272277)) (node (lf 17248952545) (lf 1153019371074240532) (lf 17248952545) (lf 17248952545))) (node (node (lf 303139) (lf 105564055633984) (lf 1062953972912341052) (lf 303139)) (node (lf 1614019) (lf 1080950779504328734) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1044957720103157796) (lf 7852597349) (lf 7852597349)) (node (lf 3244349) (lf 129754318340146) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 855785095276511268) (lf 13355786375)) (node (lf 59927477723179) (lf 7600833256674315042832) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523106831) (lf 8855301941074556616748) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 7010501413119470108680) (lf 16175177957) (lf 16175177957))) (node (node (lf 87420906365063) (lf 900803493189935128) (lf 801734196187250730) (lf 87420906365063)) (node (lf 16174686353) (lf 7379454317788934766616) (lf 16174686353) (lf 16174686353)) (node (lf 64327135043605) (lf 113254932774970) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 17181032462) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 878307491996762156) (lf 9003074054247129382960) (lf 12282159251)) (node (lf 34638710399019) (lf 7379454321087469649950) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827019) (lf 8855446078252865290324) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 93469494558756) (lf 3178761) (lf 3178761))) (node (node (lf 1026913085091496068) (lf 109959216431139) (lf 140753863868476) (lf 1026913085091496068)) (node (lf 1026937276495052932) (lf 7822194198753371848744) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 122607895969840) (lf 15369543845) (lf 15369543845)) (node (lf 3375433) (lf 15838576700) (lf 3375433) (lf 3375433)))) (node (node (node (lf 79791760605869320014209030) (lf 3539327) (lf 1153025969217847332) (lf 79791760605869320014209030)) (node (lf 16040468651) (lf 927820693310488592) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092566125297806) (lf 8855392013067104190508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 7231889363602151653384) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361898505) (lf 878296495940796446) (lf 7674728333653995716650) (lf 44531361898505)) (node (lf 133052920774802) (lf 774702706844860440) (lf 133052920774802) (lf 133052920774802)) (node (lf 680007) (lf 7600959383852160712768) (lf 680007) (lf 680007)) (node (lf 991351) (lf 90169885884436) (lf 991351) (lf 991351))) (node (node (lf 119309428007061) (lf 878307492667850806) (lf 8707718984583891894322) (lf 119309428007061)) (node (lf 35738356211743) (lf 774706005379743774) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 14966620196) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 11140562982) (lf 3359007) (lf 3359007))) (node (node (lf 127005875298439) (lf 1008922877850550356) (lf 1153052359644790852) (lf 127005875298439)) (node (lf 57729796874311) (lf 92367030272040) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 140752455090226) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 134154378182736) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90119) (lf 3473749) (lf 17181769832) (lf 90119)) (node (lf 57727112241189) (lf 1080987068958376032) (lf 8781713142954398154832) (lf 57727112241189)) (node (lf 57729796874249) (lf 8265006128515753967656) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 122609505796156) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92919001325703) (lf 878285499884830736) (lf 8560226089090658467876) (lf 92919001325703)) (node (lf 16040583345) (lf 7379562399781945344016) (lf 16040583345) (lf 16040583345)) (node (lf 53331750412365) (lf 900819985864540214) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 828759097586614280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023082331250702) (lf 89620801339422) (lf 8781587021274110623786) (lf 1225023082331250702)) (node (lf 7852154917) (lf 7822239225953552613400) (lf 7852154917) (lf 7852154917)) (node (lf 12618104419557378146326) (lf 927847081589702720) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 135805928259766) (lf 9932603412) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 972878684850667656) (lf 927848737836482614) (lf 1153049059901898802) (lf 972878684850667656)) (node (lf 4228341791) (lf 7600878300367170224158) (lf 4228341791) (lf 4228341791)) (node (lf 193520556769360) (lf 14161428530) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522847) (lf 17181229094) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 828755800930730020) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 6198817656675055681552) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668971721) (lf 8265096200508301541416) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110461608) (lf 140753058463827) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7379454317793767399556) (lf 900799095143686160) (lf 8707655927592038826022) (lf 7379454317793767399556)) (node (lf 1071961176731336846) (lf 1080943082922934288) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750363153) (lf 900819989085880374) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107217) (lf 1071931485487333384) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 89620801847326) (lf 1062950678941237296) (lf 12013723795)) (node (lf 135802102669491) (lf 8265006119719660945432) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 954873077803089992) (lf 1777753) (lf 1777753)) (node (lf 17248985325) (lf 1153014973027663892) (lf 17248985325) (lf 17248985325))) (node (node (lf 1288046537603203086) (lf 116561319460922) (lf 1044949475108126800) (lf 1288046537603203086)) (node (lf 141300197744817) (lf 7822284265248361283614) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892547) (lf 950352990869733412) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 114361021104176) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 8707655926492527198244) (lf 13221666949)) (node (lf 10994736881380184383522) (lf 756683907336044560) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13893197963) (lf 94563100737580) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787))) (node (node (lf 1417349) (lf 774702701744513048) (lf 6567833617236861780010) (lf 1417349)) (node (lf 11216124835161333628944) (lf 7084261376612771282968) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1080978823360086160) (lf 927847081589604410) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132506789224625) (lf 90169483231246) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 1008913530189774888) (lf 7674728336952530599984) (lf 1237015)) (node (lf 9076653868811560468630) (lf 927825094175735832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 1008922871206674508) (lf 14564270233) (lf 14564270233)) (node (lf 3162371) (lf 140749837598740) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 954870336271843392) (lf 1071964470836232252) (lf 1368227)) (node (lf 55530505183301) (lf 8855392005370522796062) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564549) (lf 950356289538883622) (lf 7852564549) (lf 7852564549)) (node (lf 3440961) (lf 12752191550) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 140749837729828) (lf 13356032135)) (node (lf 11068532865974057410596) (lf 7084369458605781860368) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12322920481182758551566) (lf 8265042159511796252716) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 1153011673687425032) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 1008895936929988632) (lf 1062950678538584106) (lf 13892722831)) (node (lf 106114751733905) (lf 8855193843688383250456) (lf 106114751733905) (lf 106114751733905)) (node (lf 134704738771141) (lf 954876376337989690) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 8707601871202370748430) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 927848737165393964) (lf 936849889508851762) (lf 1253401)) (node (lf 32439015923739) (lf 8855193846986918133790) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728667) (lf 1004393985495842824) (lf 1728667) (lf 1728667)) (node (lf 3440913) (lf 104464611000356) (lf 3440913) (lf 3440913))) (node (node (lf 10847144904496058220550) (lf 116561319460940) (lf 1153035866567475262) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 7084369471799921393704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 1004410480854859824) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 114361960628286) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 17181818990) (lf 1204357)) (node (lf 26940786647049) (lf 131954482544752) (lf 1153055658985029712) (lf 26940786647049)) (node (lf 99135754527527676485877768) (lf 7600959370658021179432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 17181696060) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 92918464454789) (lf 774708755769425936) (lf 8781695104366632828964) (lf 92918464454789)) (node (lf 16040419495) (lf 8265006115321614434320) (lf 16040419495) (lf 16040419495)) (node (lf 62127843434569) (lf 1008906378532044854) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 8707655911099364409352) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456911) (lf 864777994370547742) (lf 9003074050948594499626) (lf 11879456911)) (node (lf 7852236821) (lf 864774695634288664) (lf 7852236821) (lf 7852236821)) (node (lf 2023641) (lf 105561169952832) (lf 2023641) (lf 2023641)) (node (lf 13872496543863466164312) (lf 134150351650836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080595979) (lf 1080971125167358006) (lf 107764488110140) (lf 2080595979)) (node (lf 12953575583) (lf 819742001653530654) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668568) (lf 1728572) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326245) (lf 11408998442) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 7674611236765148987428) (lf 4630585349)) (node (lf 101716168319113) (lf 7084261372214724771856) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769540) (lf 1008898683561574440) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992018976014504) (lf 78074452492296) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1269899) (lf 927820693310562320) (lf 1044936279760633894) (lf 1269899)) (node (lf 26941055115281) (lf 8855364976076177129488) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573321) (lf 100063611813942) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 8707718961494147710984) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5704425491) (lf 878301994170105896) (lf 882802288551755824) (lf 5704425491)) (node (lf 101717107859607) (lf 7600959361861928157208) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 8265069196502723313736) (lf 5973385241) (lf 5973385241)) (node (lf 16779215084) (lf 8707655917696434176020) (lf 16779215084) (lf 16779215084))) (node (node (lf 10551816850382935736334) (lf 131952334995514) (lf 1062977067757174888) (lf 10551816850382935736334)) (node (lf 140750441922744) (lf 7822320294045380313118) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 1004400584444756004) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 134152230699056) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 3342703) (lf 801730897652367396) (lf 2617319431)) (node (lf 1053936882281627786) (lf 8855193839290336739344) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162629) (lf 1080958476085575724) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712141) (lf 134149546344456) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 43431850270727) (lf 819744752580083736) (lf 7231916403891613597738) (lf 43431850270727)) (node (lf 11879686289) (lf 7822131139562495524888) (lf 11879686289) (lf 11879686289)) (node (lf 696403) (lf 105561169854522) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 97866064740366) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3691192343) (lf 819749701120606252) (lf 8781587024572645507120) (lf 3691192343)) (node (lf 106115288604825) (lf 8855446045267516456984) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 123153356161100) (lf 761883) (lf 761883)) (node (lf 3252619) (lf 1044916484390223892) (lf 3252619) (lf 3252619))) (node (node (lf 88255274378863047984037892) (lf 1080971125838446656) (lf 1071971067906097212) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1080950780041494558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 140752454991910) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 15973417070) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 1044925280483246116) (lf 13745036271621)) (node (lf 11879686309) (lf 7822239221555506102288) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967755) (lf 1008900880974053420) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960527) (lf 7010510420318724866056) (lf 7449960527) (lf 7449960527))) (node (node (lf 10671480967) (lf 89620399194136) (lf 936842186350624810) (lf 10671480967)) (node (lf 8855301943827363070096) (lf 7084324427007554584600) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 972894631594852500) (lf 1008922871206674490) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66528306045013) (lf 792711603769704462) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1261056275853262868) (lf 1008913530458210348) (lf 140749837844530) (lf 1261056275853262868)) (node (lf 4094124077) (lf 7084324430306089467934) (lf 4094124077) (lf 4094124077)) (node (lf 1126021966727823514) (lf 122604673794056) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3178773) (lf 129753378816036) (lf 3178773) (lf 3178773))) (node (node (lf 15503532199) (lf 13087211596) (lf 8781713133058793504830) (lf 15503532199)) (node (lf 15503843527) (lf 819747499211669544) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 1062965522348212272) (lf 16577798375) (lf 16577798375)) (node (lf 3490125) (lf 17181425726) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 828753601907441700) (lf 1204359)) (node (lf 10920940892388331929608) (lf 684626312090026000) (lf 1153052362329145452) (lf 10920940892388331929608)) (node (lf 110514274869385) (lf 900812292504485928) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 1071972722542493758) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110511187435657) (lf 878301992559493136) (lf 1153055656032239652) (lf 110511187435657)) (node (lf 12819161231) (lf 7600959357463881646096) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434513) (lf 864791189114060854) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 1044936277747367944) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879456905) (lf 107212987531294) (lf 7010564485504485965872) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 954846689523875864) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728663) (lf 927847084408291392) (lf 1728663) (lf 1728663)) (node (lf 1007731) (lf 828752501322055700) (lf 1007731) (lf 1007731))) (node (node (lf 1302683) (lf 107215269134394) (lf 134152767569980) (lf 1302683)) (node (lf 35738356260913) (lf 927828389891883038) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 14161674320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 129753781469226) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122437) (lf 3211625) (lf 1153014974101405732) (lf 1122437)) (node (lf 128105521225897) (lf 7822131135164449013776) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443769480) (lf 7379517379178834346028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 90169080578056) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 1080953530431176720) (lf 1062940778772791334) (lf 13624270987)) (node (lf 62125695672337) (lf 954842293893496848) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573265) (lf 8265096208204882935862) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419347177) (lf 1153029265873731592) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268876947) (lf 107213658472488) (lf 1098975073886765104) (lf 10268876947)) (node (lf 135801968418983) (lf 900803496411463704) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901705) (lf 8855392028460266979400) (lf 8120901705) (lf 8120901705)) (node (lf 210014909087806) (lf 7231925398996240449556) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 999903581552459918) (lf 13087211578) (lf 140753461772398) (lf 999903581552459918)) (node (lf 565315) (lf 927828389892030494) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 950363985986175012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 104465550524466) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9002812838871671652388) (lf 9597689991)) (node (lf 59926672416811) (lf 7084324422609508073488) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285802504266) (lf 7600923344060025405484) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110016382146554406048989228) (lf 6493992579054663139336) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87420906365067) (lf 107212584730648) (lf 9002803834970951778346) (lf 87420906365067)) (node (lf 16174686377) (lf 6346436649659320827928) (lf 16174686377) (lf 16174686377)) (node (lf 1990867) (lf 1008916274136809530) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 114358739402766) (lf 1990771) (lf 1990771))) (node (node (lf 10268893319) (lf 864785690750451747) (lf 8781695110963702595632) (lf 10268893319)) (node (lf 101717040758936) (lf 6715371534432717832222) (lf 101717040758936) (lf 101717040758936)) (node (lf 614427) (lf 954876378753957966) (lf 614427) (lf 614427)) (node (lf 3482023) (lf 1153025968144105492) (lf 3482023) (lf 3482023))) (node (node (lf 774711505958748292) (lf 954873085252239432) (lf 140753058463804) (lf 774711505958748292)) (node (lf 954873085387358340) (lf 7379472340983537303592) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676901) (lf 1062965521945559082) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 13153894460) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 8560145024297365651492) (lf 40134926082057)) (node (lf 11879669927) (lf 864770297587777552) (lf 11879669927) (lf 11879669927)) (node (lf 131405532717199) (lf 8265069181109560524844) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 6494019600652427411464) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600770206283894702214) (lf 756691603313459230) (lf 140748897353770) (lf 7600770206283894702214)) (node (lf 100067571941522) (lf 7822194189957278826520) (lf 100067571941522) (lf 100067571941522)) (node (lf 729159) (lf 123153356161082) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 140747018305550) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094462613) (lf 100066497347638) (lf 1062947375842558002) (lf 101715094462613)) (node (lf 35738356244535) (lf 7822194193255813709854) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843423) (lf 140752454795278) (lf 1843423) (lf 1843423)) (node (lf 3473689) (lf 96768163708966) (lf 3473689) (lf 3473689))) (node (node (lf 12282290311) (lf 113260637388878) (lf 1153035866970128452) (lf 12282290311)) (node (lf 1646665) (lf 954855485616898088) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 140752455073840) (lf 16040911047) (lf 16040911047)) (node (lf 3440975) (lf 127557308317776) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 8781397866791225835556) (lf 1335435)) (node (lf 101716705222823) (lf 7822104113566684741648) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035269) (lf 1080956277062467624) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 140751650029648) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379382255801213173892) (lf 107212047859728) (lf 1153014974235623462) (lf 7379382255801213173892)) (node (lf 855780697633505422) (lf 900799098364952592) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192781) (lf 864791192066850870) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 882780298319200264) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1204243) (lf 1008895937332641822) (lf 101166881407024) (lf 1204243)) (node (lf 11437512784544503480342) (lf 7379562404179991855128) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023623) (lf 8855446067257749012544) (lf 2023623) (lf 2023623)) (node (lf 2056427) (lf 8560027921910960783380) (lf 2056427) (lf 2056427))) (node (node (lf 10671579275) (lf 13086851130) (lf 1062953978012991550) (lf 10671579275)) (node (lf 175926223028272) (lf 86869472133150) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876163) (lf 15973736558) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 12349472816) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1220741) (lf 3457387) (lf 7010555471708161441828) (lf 1220741)) (node (lf 8560081976655523119240) (lf 6715371526736136437776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7181279307) (lf 8264961094718503436332) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 97865662087176) (lf 15906726091) (lf 15906726091))) (node (node (lf 1417355) (lf 79172890812432) (lf 1153025969352065062) (lf 1417355)) (node (lf 62126769446929) (lf 6198817661073102192664) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178546321) (lf 1008906380142968886) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347121) (lf 8781695088973470040072) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295441557) (lf 878307491728326696) (lf 8707718983484380266544) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 1080947480969445400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 1080973869785677896) (lf 14564368585) (lf 14564368585)) (node (lf 17248952513) (lf 101165002358804) (lf 17248952513) (lf 17248952513))) (node (node (lf 319523) (lf 107215269232704) (lf 1098982770468175932) (lf 319523)) (node (lf 1630403) (lf 86869472280606) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1062965521542905892) (lf 7047258181) (lf 7047258181)) (node (lf 3326269) (lf 130853829984306) (lf 3326269) (lf 3326269)))) (node (node (node (lf 10134610055) (lf 3408249) (lf 936849888569327652) (lf 10134610055)) (node (lf 33538393350181) (lf 8264916043329066860560) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028331806735) (lf 864785694508711980) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 7231862342004387381256) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956871) (lf 900803493190197272) (lf 8707664936990316838954) (lf 9731956871)) (node (lf 106114751766697) (lf 756688305382555672) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632900) (lf 116553870311482) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 6272631653468280750094) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546503) (lf 900814494413422636) (lf 1153051258790969392) (lf 10671546503)) (node (lf 34638710399003) (lf 756691603917439006) (lf 34638710399003) (lf 34638710399003)) (node (lf 2056415) (lf 1008922872817385556) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 96768029491236) (lf 3293449) (lf 3293449))) (node (node (lf 1026915284114751620) (lf 109962102505544) (lf 8560172060188781084734) (lf 1026915284114751620)) (node (lf 1630279) (lf 8264916056523206393896) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 116010288382000) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408201) (lf 15972810812) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760605869320014209028) (lf 89619861889040) (lf 7674728330355460833316) (lf 79791760605869320014209028)) (node (lf 12819243175) (lf 954842291477364752) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125265038) (lf 954857687056285740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 7674611221371986198536) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398543) (lf 819741997224189982) (lf 8560172049193664806954) (lf 44533509398543)) (node (lf 4094058533) (lf 819738698957897752) (lf 4094058533) (lf 4094058533)) (node (lf 679959) (lf 7822320312737077985344) (lf 679959) (lf 679959)) (node (lf 8121147447) (lf 91269397528596) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428007049) (lf 900819991971561526) (lf 9002866889763781591090) (lf 119309428007049)) (node (lf 4362592311) (lf 819741997492781086) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 14161362986) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408159) (lf 104464745218086) (lf 3408159) (lf 3408159))) (node (node (lf 8486322021408760414342) (lf 1080980469741125716) (lf 8707908152260916215888) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 7379562412976084877352) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 127555697705043) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244369) (lf 17181573200) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 130857722298476) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 123156242038880) (lf 9003074071839315427408) (lf 26940786663433)) (node (lf 99135754527527676485877828) (lf 8855301938875533361192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 129756532932668) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 110511187370119) (lf 711647910458277904) (lf 8707800041680603316260) (lf 110511187370119)) (node (lf 16040468623) (lf 864770298393133072) (lf 16040468623) (lf 16040468623)) (node (lf 62127843434573) (lf 100060658876470) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 792708305234821128) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10035389090457605750792) (lf 107212987383838) (lf 1153035865225297962) (lf 10035389090457605750792)) (node (lf 7852154901) (lf 8264961083723387158552) (lf 7852154901) (lf 7852154901)) (node (lf 1777875) (lf 954868679756578880) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164312) (lf 104463537258516) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 972878684850651272) (lf 1008906383028650038) (lf 1153051258925187122) (lf 972878684850651272)) (node (lf 4228309023) (lf 7822239229252087496734) (lf 4228309023) (lf 4228309023)) (node (lf 141302345441489) (lf 14966734898) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178789) (lf 96768432144426) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3514795) (lf 765702100633337892) (lf 1089541)) (node (lf 101716705222821) (lf 6346391609265000529936) (lf 101716705222821) (lf 101716705222821)) (node (lf 119311039013001) (lf 8855392010868080934952) (lf 119311039013001) (lf 119311039013001)) (node (lf 8855486620552901755048) (lf 140753059438696) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 900827137522073616) (lf 1153018272770555942) (lf 1138699)) (node (lf 1071961176328683662) (lf 79172890886160) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843385361) (lf 954863182198439990) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107185) (lf 1098953083654209544) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 107212987891742) (lf 1098979475960266800) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 8855301930079440338968) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1008916274136842312) (lf 6510288981) (lf 6510288981)) (node (lf 140754267570412) (lf 828759098391920660) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1288063580369010710) (lf 123156241842234) (lf 1062963873617641552) (lf 1288063580369010710)) (node (lf 141300197695665) (lf 8265006123018195828766) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 1004396186398179364) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 127555160834096) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 9002803831672416895012) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 7600815242275805528080) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772246155) (lf 927836086473277484) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 114358336749576) (lf 15772246187) (lf 15772246187))) (node (node (lf 94567664795780) (lf 774708756306296856) (lf 828759099868315690) (lf 94567664795780)) (node (lf 91882494649641645356941328) (lf 7379409281792660979736) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1080987069898670224) (lf 954868679756480570) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419117745) (lf 91268994875406) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1677910035) (lf 1080956280485314600) (lf 8560172052492199690288) (lf 1677910035)) (node (lf 106115288719529) (lf 8265096191712208519192) (lf 106115288719529) (lf 106115288719529)) (node (lf 761939) (lf 1080980466318344268) (lf 761939) (lf 761939)) (node (lf 3187075) (lf 855765297222090772) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 1008911880586788928) (lf 140750642249788) (lf 1400995)) (node (lf 55531042086981) (lf 954849990474891294) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 1004399485067329574) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 13960151120) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 855774093315112996) (lf 7305658333200028598407)) (node (lf 11879686315) (lf 7379517363785671557136) (lf 11879686315) (lf 11879686315)) (node (lf 12322920481182758518798) (lf 8855337969871575646252) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211051) (lf 6272640657369000624136) (lf 7584211051) (lf 7584211051))) (node (node (lf 10671480971) (lf 1008913529116033048) (lf 140749837778986) (lf 10671480971)) (node (lf 132504104607913) (lf 756688308335345688) (lf 132504104607913) (lf 132504104607913)) (node (lf 134704738771093) (lf 1008919572671742010) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 765690006005432334) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 954857689941966892) (lf 1062950679075455026) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 756691606870229022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056395) (lf 950356287525617672) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 107763145932836) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120682653817520134) (lf 123156241842252) (lf 8707908142365311565886) (lf 88859811120682653817520134)) (node (lf 13893181639) (lf 7379517376979811090472) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 950373882396278832) (lf 7449927719) (lf 7449927719)) (node (lf 3391821) (lf 127556100358206) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 17181868148) (lf 1335429)) (node (lf 57727649128485) (lf 5829855753602429288464) (lf 8781713156148537688168) (lf 57727649128485)) (node (lf 99135754527527676485861384) (lf 7822320299542938452008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 950373883335802942) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001325701) (lf 774698305241579536) (lf 1153049058962374692) (lf 92919001325701)) (node (lf 12819193999) (lf 8855301925681393827856) (lf 12819193999) (lf 12819193999)) (node (lf 44535523123217) (lf 1080963973643714614) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856716849) (lf 1153018270757289992) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940559) (lf 878307491057238046) (lf 1153051258388316202) (lf 14026940559)) (node (lf 7852040213) (lf 900803493190123544) (lf 7852040213) (lf 7852040213)) (node (lf 1777815) (lf 7822347334334842257472) (lf 1777815) (lf 1777815)) (node (lf 1693419988264484952) (lf 17181081620) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3959676955) (lf 100066497855542) (lf 114361557975100) (lf 3959676955)) (node (lf 12819292319) (lf 864777994169171998) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668560) (lf 1826876) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162407) (lf 104465013653546) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 8560054952304818077732) (lf 2483200005)) (node (lf 128105521160357) (lf 7379409277394614468624) (lf 128105521160357) (lf 128105521160357)) (node (lf 7969930299079227113608) (lf 1080956277599633448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 639585917903945736) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 1008895936393117712) (lf 855775192826740774) (lf 1400971)) (node (lf 62125695672361) (lf 927820696129224720) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595529) (lf 7822347328837284118582) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 1153025967338799112) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 46730922074117) (lf 92362869375011) (lf 936845484885508144) (lf 46730922074117)) (node (lf 135802102669479) (lf 7822320290746845429784) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 8855365006862502707272) (lf 6510288969) (lf 6510288969)) (node (lf 17181868268) (lf 828760197903564820) (lf 17181868268) (lf 17181868268))) (node (node (lf 105014031999119) (lf 131948912074810) (lf 140753059119208) (lf 105014031999119)) (node (lf 140750441922736) (lf 8265042151815214858270) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990851) (lf 122607895871524) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 17181311024) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 7010564478907416199204) (lf 2617368583)) (node (lf 1417261) (lf 756683910288834576) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 94566053527596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662989) (lf 17180983304) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 43432789811215) (lf 83566776311832) (lf 7674638261661448142890) (lf 43432789811215)) (node (lf 16174686381) (lf 8264852997332330070040) (lf 16174686381) (lf 16174686381)) (node (lf 680003) (lf 109956263641146) (lf 680003) (lf 680003)) (node (lf 9445818464107209818288) (lf 12349194254) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3691241495) (lf 878301994438541356) (lf 9002947953457562779696) (lf 3691241495)) (node (lf 864792845495894168) (lf 1008889887468552216) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 680011) (lf 131949449314380) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 1098959680723976212) (lf 3293443) (lf 3293443))) (node (node (lf 95119098552453) (lf 105564055994432) (lf 140751447654460) (lf 95119098552453)) (node (lf 125908377215173) (lf 6715389554328785485864) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 1004399485335765034) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 16376070260) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 1062939679261163556) (lf 22541666230281)) (node (lf 15906250925) (lf 8264961079325340647440) (lf 15906250925) (lf 15906250925)) (node (lf 114912858300559) (lf 1080958476085723180) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 8560036922513145774088) (lf 7449927759) (lf 7449927759))) (node (node (lf 113810124955783) (lf 107212585238552) (lf 1044928579018129450) (lf 113810124955783)) (node (lf 3959873587) (lf 7379472332187444281368) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109332) (lf 1080980466318344250) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121131109) (lf 101164599705614) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330573011789929414664) (lf 1080958479508570156) (lf 855781789896507442) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 7379472335485979164702) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 1044957718224109576) (lf 6510321749) (lf 6510321749)) (node (lf 3375385) (lf 130852890460196) (lf 3375385) (lf 3375385))) (node (node (lf 100616656707719) (lf 954876383787122766) (lf 9003074061943710777406) (lf 100616656707719)) (node (lf 13893165191) (lf 864783491727310888) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 1062972119417978928) (lf 15638257863) (lf 15638257863)) (node (lf 3539277) (lf 114362363281476) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 747687702123823140) (lf 1335431)) (node (lf 97318121824421) (lf 7084234350616960499728) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614601) (lf 927833887450169384) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404841) (lf 1099000917376532542) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110512261177481) (lf 79168729800720) (lf 6494019617145101828134) (lf 110512261177481)) (node (lf 16040583335) (lf 7822320286348798918672) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395977) (lf 7600923349557583544374) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 1062950676256882696) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940553) (lf 927848736225869854) (lf 8707664940288851722288) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 1008889885857628184) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827015) (lf 8265096213702441074752) (lf 1827015) (lf 1827015)) (node (lf 1007723) (lf 738671706776043540) (lf 1007723) (lf 1007723))) (node (node (lf 1269907) (lf 109962102112314) (lf 17181376572) (lf 1269907)) (node (lf 1441187619047702576) (lf 954849988058759198) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 14966980688) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 130853293113386) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 6567833613938326896676) (lf 10000343173)) (node (lf 128105521160329) (lf 8264852992934283558928) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443753096) (lf 819749695282135084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 109412288176133265261412394) (lf 91268592222216) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624500363) (lf 1080943082922860560) (lf 140748628918310) (lf 13624500363)) (node (lf 35737416572945) (lf 8855446040869469945872) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595473) (lf 8855392018564662329398) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 8560226073697495678984) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108257235091) (lf 864783491727163427) (lf 140749300006960) (lf 117108257235091)) (node (lf 105015642742935) (lf 927825091357147160) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 954873080219074632) (lf 5973286937) (lf 5973286937)) (node (lf 210014640652350) (lf 7674647256766074994708) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 999903581552427150) (lf 900825489529700416) (lf 882809985133166652) (lf 999903581552427150)) (node (lf 581699) (lf 954849988058906654) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1004407181514620964) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 114361155321906) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 1153019372147982372) (lf 10134560903)) (node (lf 33538124898341) (lf 7379472327789397770256) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124504285802504260) (lf 7822284272944942678060) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16175177963) (lf 828752500516749320) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956875) (lf 864780748853870616) (lf 1153018273038991402) (lf 9731956875)) (node (lf 12953460881) (lf 756688304174596120) (lf 12953460881) (lf 12953460881)) (node (lf 1728659) (lf 1080973869248479290) (lf 1728659) (lf 1728659)) (node (lf 7986913395) (lf 127552879132686) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282175639) (lf 864785697394393132) (lf 1153049059767681072) (lf 12282175639)) (node (lf 105565532782744) (lf 756691602709479454) (lf 105565532782744) (lf 105565532782744)) (node (lf 1007643) (lf 8855446074954330406990) (lf 1007643) (lf 1007643)) (node (lf 3514795) (lf 1153049057888632852) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284316102818) (lf 1008916280780783688) (lf 1071986461069115452) (lf 1026915284316102818)) (node (lf 1026930679425286276) (lf 774711499985092648) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 140752455024682) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 13959299132) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 8707718976887310499876) (lf 79791760605864921497911300)) (node (lf 12819243179) (lf 900799095143612432) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125297862) (lf 927836089292013612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 828755799051681800) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 878294296917508126) (lf 8707718980185845383210) (lf 1187857)) (node (lf 133053122240674) (lf 8264916047727113371672) (lf 133053122240674) (lf 133053122240674)) (node (lf 974937) (lf 131949449314362) (lf 974937) (lf 974937)) (node (lf 134706416615636) (lf 8707718964792682594318) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101715094462601) (lf 107214597996598) (lf 1098976173398392882) (lf 101715094462601)) (node (lf 35738356244511) (lf 8264916051025648255006) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827023) (lf 9932791828) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 97867675353126) (lf 3490073) (lf 3490073))) (node (node (lf 15503646887) (lf 113262784872526) (lf 8707908145663846449220) (lf 15503646887)) (node (lf 57729259987013) (lf 1008898681950650408) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 122607492366386) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 129756331606096) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 1153012775078117412) (lf 1597579)) (node (lf 97318121824393) (lf 8264825971336519286800) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455598217) (lf 92367030419496) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 140752455336016) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454313395251101828) (lf 864780748316999696) (lf 828759099599880230) (lf 7379454313395251101828)) (node (lf 1071961176731369638) (lf 927820693310636048) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395921) (lf 900819986133090358) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312604388730732592) (lf 936823494652952584) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 882806693846089776) (lf 10134659219)) (node (lf 105015777091763) (lf 864774696439644184) (lf 105015777091763) (lf 105015777091763)) (node (lf 1630359) (lf 1008911877701107776) (lf 1630359) (lf 1630359)) (node (lf 17249034485) (lf 9002749779680795328532) (lf 17249034485) (lf 17249034485))) (node (node (lf 1269909) (lf 113260637044794) (lf 140750240546878) (lf 1269909)) (node (lf 175926223011888) (lf 7379562407478526738462) (lf 175926223011888) (lf 175926223011888)) (node (lf 1876131) (lf 2097235) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 11811651632) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1351813) (lf 3178861) (lf 7231916400593078714404) (lf 1351813)) (node (lf 8560118009301034123400) (lf 756683906128085008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5167996939) (lf 819749698234925100) (lf 5167996939) (lf 5167996939)) (node (lf 15906726059) (lf 12349145096) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187973) (lf 107212048367632) (lf 1153035864956862502) (lf 1187973)) (node (lf 11215908654132547092496) (lf 6346391613663047041048) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132506252353681) (lf 1080963974181027894) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 1153049057083326472) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108257235077) (lf 92369916100648) (lf 8781505959779352690736) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 83570937397272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 954876376337989708) (lf 14564368537) (lf 14564368537)) (node (lf 17248821441) (lf 936849887495585812) (lf 17248821441) (lf 17248821441))) (node (node (lf 352291) (lf 927847087293972544) (lf 140750239547452) (lf 352291)) (node (lf 1663171) (lf 8265069173412979130398) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1062972118612672548) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 134152364916786) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 1044936279626416164) (lf 11208351879)) (node (lf 59926672416805) (lf 8855211853688846254096) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197556295) (lf 900814488574951468) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177901) (lf 8560027915313891016712) (lf 16175177901) (lf 16175177901))) (node (node (lf 113809185431687) (lf 89620398833688) (lf 1153019372550635562) (lf 113809185431687)) (node (lf 132503030833321) (lf 7600815246673852039192) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762089264516544363790356) (lf 123151745384506) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 6493992582353198022670) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 900827139401121836) (lf 1153052358302613552) (lf 12282224791)) (node (lf 33539064487979) (lf 7600815249972386922526) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 1080980466855444564) (lf 1826971) (lf 1826971)) (node (lf 3293455) (lf 97867541135396) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 109959216431171) (lf 8560226103384309628990) (lf 1368103)) (node (lf 5302198343) (lf 8855211866882985787432) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 122607358148656) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 16375513148) (lf 3424585) (lf 3424585)))) (node (node (node (lf 84122371432583) (lf 107215269134371) (lf 8560172045895129923620) (lf 84122371432583)) (node (lf 11879637135) (lf 1008885487811117072) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092016033906830) (lf 1008900882584829996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 8560054936911655288840) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398537) (lf 819744752982736926) (lf 8707746001783609655338) (lf 44533509398537)) (node (lf 4094058517) (lf 7084369463003828371480) (lf 4094058517) (lf 4094058517)) (node (lf 974919) (lf 8265042170506912530496) (lf 974919) (lf 974919)) (node (lf 974903) (lf 96766955749396) (lf 974903) (lf 974903))) (node (node (lf 828746454143238280) (lf 900827140072210486) (lf 1153025970157371442) (lf 828746454143238280)) (node (lf 4362592287) (lf 7084369466302363254814) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401323098192) (lf 14966669354) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440927) (lf 114360350015526) (lf 3440927) (lf 3440927))) (node (node (lf 1384489) (lf 1080980471888609364) (lf 8781695128555888640080) (lf 1384489)) (node (lf 57729796874309) (lf 864783492532666408) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 17181696184) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 129757942218856) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p38137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f641ef8505101221c442d870f0c164e425efcbe10a6a120425f84b517be2f645eb860b27470f7c21d870f10b64e8643887f1273f19ac230539d80e205c29cdc6fd24754e6637e871907061ccc9cbd3330b014e5625f858ea7272f8437e937ba6f61cca9c8c73b17bd4e3e39f858ca71b14d49c5c60b0e1d4e262ba937ca67f065499f457d8a5e128c2be538797b64d262689348a70b12940388e46a7074884012538180fe4dfe05c931ea6fb057c1c7922ea6f71c645e8537987120eb29bbc71b0e514dd61e18feea6e7195c38e8726a5f715e41c592fb00aa06da97dc57907164cfc97d819b00494dc64138879264d4d0e3e087c910e2209c3bd88252686069a9b7d32502924db641481a70f0b1f343c2536b8616415a9b4c77f26cf0c643d7c8610f5d4d960b6936390424d464308772830f1c649a88187264d4c0698081a6a6c31f043e48871104e1dec41281a726bf15342c0535d860221c43d58318a6430df4990932ea5fb4bf4437535b8ede4cb40b653598a664d5e0c79355a68a069a986c783261a0e6a9a9c4d109dd4d460a79316a69f01a40b8534d89a213aa9a5c82710494d2609e84eea68f048c17a5345a49a05b2052c149262d028e051800901494d0e27c8580a68306140558055263d4cfe2bc838b02be06ca99ec581103a21c43bd886f2611036e0ae80daa677067406a81b0a61714b4266930a8f671f343d95339a4624cde1cc9335904a4c3641387c890034c344005333903a4cc6438886ea65f1bfc1be8732a65b04a40d0532b903a48c2994c13d03414c9e37f83870e654c962998580a6471ccc990c86f10e21f041cc531f827604d4012531d8aea163298dc3e708694c3e29684cd0ade4c3a98cd26309c14c5e1bb818f034d4c3e098930ea62b103c989c8010fbb21b43ee480390c2200a988c4cd0a4e4c3e270926324614c364368872a61713840b68771900221b43b85309a4ae069a983c8270f054c163859303904a209c432530187324bfe3bd92fd90e21f0294ac57525294bee0ce81b2839b00cc0e652f98a7a13b297bc53902e117ee2fd85f90a454b2e0e285fb25953d362d485ad1e994bd643292f3904e1dda069c0a901a54bc62e58624a5df172433152ed8c7e02bc135824ca57b4af43c448478392211a975c63525cd4ba602e8522a5cf02a412352e58f361e1a971c1c90dbe0be2970c78f0f0d4b7e1f48434a5bb17b42da52db84ce093296cc68525a120ae342882aa5af0fac01252d5876a136c1e652d38392005417c521b8c6a486a968c6310ca54b3e29e8522a59b172431252cb80ca07f2274c04509d107760e1823f0b9e0772964c87110b54b1e3cf874d25251d163a28006858b1e94162521d83864872962c1710eb31d643bc482b8c62178441541db8386076a415c6530b2a20fc434882a83b7173c0ed52c38baa4b060e181daa57f018429143db87760f6a95ec86b0f4d4aee0e181d6a57316543c8886b10594a5e0e19296908f048c94f47538ea6211a3c7c8690f1d07560e1824f03a94ade0e180470bb6076a95ac1c303ab00fc0ea47938386176401f81da8e8f1e3c3a3883f0ca51d363a68792906316543a98830a56718ec31e856ca5631b8c39652af85821e963c788690f491ee62da802503f616d4012870302c20d0a3a4c7a70e921ee41b852ad8f221e76435879ca5571764953c1c3254d4aa60e181dca54f00fc0ee52a58776011c2ed83d683c706f40f152a38386173c0eb479b90d21e6a950c53d09dd1f4e42c87d2a53f1b7c17d529d844e4a6e0e181d483b3070c02385db03b11e2e42c878aa533191c05b824ca52f0bd417b800d0b36077294ac53b0b154a4e0df804f03c94a463b0928f90e21dea946c5eb24814a2e2e68622a5131b7c37b528783923d360cb82fa9e3b3d3478e830d20d938ce185830f1c653d36185830f1e994a1602685e503c94a0e5f0860f18d14a0611f82390b9e188a93fc6fb0e1e49f61ce927790be21843e24757a4ee2d6c5d9860d17611d5643188650eaa1d5c3f08777081a14040b7527b90aa1f8293cc5750a8212ec2c540db81b649c293bd27716ce182c5b252778c1e18445e6462d8d8218ae31685970c5549d62ba84d10a76148a939c2090402397a938c1950361494e2bb92529bcb06f40dd81bf2021378e6f28de30a4546b693886970d2a46b2938d1230d224492937c6410d0149b692281b9086f06740124431886e142c21844e9877613a42eb83daa4d7070c2ed81dc8c83190c320856ca4d3110c2b6864108fd499e0cb8199004949962a28184a4c7207c930c86d1001497e21d8450a4bb111423f525b8aae155428185010e6619ac92cc87908c21fe63ab87f8a4af140c39952558aea12b4929c3e708f949461f38575095a11e2927c539029206ac0b8924d8ef621c43b7524b831e1c640d492498e66061e3c1882710f105fe0c3850f02fd491e2f086350ce149160ac819b0371490e0e8861f047549062e58622a47f0da41cc523d8186198a330c6590cc216d291dc2ef063148e604c8432a46f14e4385523586f648aa919c68b0d0e4742918c5270ade1602917c195036548b62b88583093a127c55d522b829e069a914c4a9244f14cc2c252258ae2127c911c5330af9488605680b10ad9487e2d68599243b010c0ee521b837e0d6c122521982460be290bc1bb0399) (ReplayFast.packedGroup 6 0x13ac2058c56a8ef0684a3ac141027251c2a39c611081513ae6288c5d15da1e0c2759230a8e302e4012546f8aee0f9c291546d861e4162a35c3df087619ac206943308c14cee2bc933aa8d30f0421754658aea19ac62a84ad0b15509e15d869c8fdb209c3f647dd87be497c20487dd0fcd1f8698984068eef4c94275c8251042209c43088650ee6509a205c4d100ea14e4a32850309fe05c43ba877710aa209c3f0886508161c441e086e709d5509e29c80750c22509aa33c4bd012a060428f8434a8cb134429c861128c61c3c280886310ca215441387e10eee102c0b483c1025213b2a31c53900ea1844a30c17125ea1c3aa2fc149034d51769a88170a8b74bf41ce53db8df61c641bc93daa8b304a49a953db85724f6a964c6110e1d1fc696487f0a8af1f041cd54558e3a1c6c2da54538df61c3aa28c56b0e591f7e43087dea89f4d8c0b454478cb6511aa26c53702e1512e3b988610f8a0e62a24c665053d509ea138170a88f195c2da544582a602540c053df8e324f7aa21c5750e7616329e0d3c10e1d5106438886f0e6550fe981870ea87b1c641c186ff0e654cf699e943b89f213dc5ee53958aea4e52a1cc5310e320e1499e54378dfa1c3aa1ac61100e60f0c2075433a8061f6a9dcc7190af21ccc39883730cd64ee40db44df899a137aa18c5790a861632a17c57906e603840db542d89d60f3c331542b8de24c2aa14c0731d1d509e281870ea84b18343088c66a8470f0c8fc542187be1032a0fd4030ec1507634f885f10c22142a02c43b10e250129f4c49d18a51dee1bf86fb029214e49f4877a8e9f001c40d874ea83705240b6541984023e729d7c4d1275d505e16d84bd023550560378170a8270e1c915541182fe503e0c0815706a1503628f8180a81749ec3ba54098e1e19ac9f8d3f110c5501e31590048ed71f343b553fd8f06028c9fe8e8e9ce705a49a887649cc73af473182051ce550163f88462a80721c43f8540185720adc52f53fd80de01cc5774173a7fa1a720b4c17309f205a23bcc77908ca1f343fd53ff8e764eaa9fed331109d4fee0b693f9a6a21f129fbc6110a6a01cc1ef848f08194fd641493f38f960e7a9f8c69d10a7215442953ef879e13aa9f6c7ab10394fae3e0839ca7d321c43e0885b0ede0e74387821302e14ee60798c54a5ff0ddc0a4839925fe4c5a5f0c53927d12f6e9e7870a97a71c641c2818f17b92f4639e82d907552d4e42d876f27712b5629892310de24c123bdc77b10de069c494c5570e651e0e5e88bd312524cfc5a98bdb0aea4e3c39f854315aa05243c183851fd91e0e5e98929267e2d4c0c78be106e6069c3c186fb0e32209c43c8732a7d305b419ed2f50e150cee19d852106792f6e5e98929267e2d4c5e8818f17c22f6c56a93e782921bec924c3850e322f7692481a697b72f4c494933f16a62f440c78bdd17c214c41a483850e324cf42b78bdb27cb04f49ecc1570a7e060a9c3c60b0d392f5e06e811a97a74f645a98bd715aa05245e98bd1262e1e0c413887906ee4f5c5f04bd7a7b22d4c5eb8bd317c2150c5e88377247e1f043e2887110c21dec42f931709f2140c38586e70de24e1a5ebcbdd17c22f4c29893d916a64f9456a814917a24c5c3bd887117ad4f969ec8b5317a62f441bb818f27ca14fc5ed856f268648fa9f2c18f17a60ddc5f08531247e1f149b0934310c2140c2b7885f17b61c2c268813d0dce13ba9eccbd3125215e40af922f17a20dcc9ec93e390de21c49f0c7c1247d4f7e37d837926454f760d392ff0739496621d866b24b21cda9edc73325fa0e6a9eccbe106e64f5e37d93d58e321cca9e9c09524c94f462ba874127294f3e930885ca79b022c03f8024a7971cf49e2c2eb07614ed6378870a81ab15e40ca81b101b60354088931f03014a8626892a0a6e30c649a0c3670f5a1ede43687b697ab13341e184dc979f00d406347ab90e21eaa495c1950af2054c2a1922f24e216341d19341034124a65ea892917ba15d49c7873f0a860d547e8492997c214c45e7892916a6053c1c3892b034204a49b88ad5272705b49da876ea6e306840948be10a624ca45ed9319899a15bc91886f1263124ae5e78387031248ac5e887830e324dc2494cbe10a622f3c494892b0af206549e281a115aa00f4094814d02da1dbc3b9887110c221bc410939324620dcc5ed922f036a04e49e4c15d015600929e3c70b25921eaa9e2c1950af22f845e786fd02a64ca49178bdb06e62f4437893c38e321c2c9e0c733277f4cc442d53bd87be202643888090a092f5e40e85810ae22f5a9ddc8251042209c43088650ee64ee691b830d02d94ede99a839ca76b21c43bd886f24564ece2ab9326a763134409e93af8a7e13ba9d6c6e70e154ea642f857110c24ea29d5c575097215042c453a9904216025eacbd516a62f3c5e9818717a14e9e17e8f60a74b04a49c8c56f0de24c429bdc2bd1f392f565e98bd515aa2f3c5f08539029a065437e837d26b621c4437937a8f971f343e54bd58af24e442a18bd50b194e465ee857902a648bc0ca8bcf17c21bf49d2887110de4e429d2c81d24624e925efc8770fef21543fb4bd582a615e49388bd5032a2f7a9d2d32917b54e461b9937a97bf068409d8bd98156031a5eac57917c22f3c37e927917aa14d45ef92950b162f6c2878543099a49c456a80e3029a)) (q (ReplayFast.packedGroup 6 0x13b49a9942d8bae0f5a988d3cf09b900be9888f09005e4a5462b927918a200f462983d526e94c4601792952621209638c838117b900be62c802f29562db462e895712b63f1c784942d296a315a017c82518ba075c07b81ff1f8e391c11b822d0466025c7fa8f691f4a3144303802f0c164af690b92bd058d52ce21d8462904b316441294ab16da52cc62b895712b63f1c78494b581b6050409c802506a6057c99d54ab95da14cc0a494ab02d920964ab895b02523f1c4128b6d032a036c05f80b906a600940af8127063e06ca412caed02ce01a462c8c41104a52d2a5bc5bf242d52d657685330afe207494781d7031e069406482d3023552ce62c94b198ba4a14a16c56f15da14cc968c57f103e49849cc495982b2049a4aad313081116563a785949087039423e474b87fa20221e2c5cd07ad04ae33280d183d20a92035c1e9068500a60a4853912b2255440e881f10424a3ca0187e726a251e40b68029025650b462d84bd096e314462a8c5300d60f7c21d857129021184068874b1086497c22a83c525a150b629c9439285a3142a1cc815287252941e094af8dce13caa56c1e9047d1db63a2876c8c8b191412654a3a94605c2a55caed18ba14e4a51d351294552a69818584a94f1c3427f8406a94b182c38854a390421612a36d28f28cf20742c254398fbe2054305840709fe1c3aa1ac5390b0950b629e84eea80310ec23053998de21382988d28518ad4beea018460a5cf01141eb47718ee2137a96dc5cd07a54b6609884dea50b04c4576527387ce10b2936c037007613b2935c16124d3016c291524b82b60092438c4d1285921b60af92fa8eab14dc3aa486b8af249b2434c54528cd21860c7943890bf14a4a1a48598ade4c4242ac531273121362bb9268909300fc9354841870a492a41ec30d28d920ee1559400839b171c0e648398b724b62417c1c725b5209e0de92e68f9b081c939424784164a120f0c1bd03c107960de81e4837f06fc1234243837e090a122c1bf04890f2e1da83ca879b0ed41e644e3899a138a270c4cd09c1137626684dc8f471f343d14559904e15623ecc8270fb11da641387688e9721643a5481390d6204a3e8c86b0fa11e264358788905b21ac420463790aa18da3f5c8550fd51d9e42a87668f3321543cc480b90c2202a40ac86110bd20464368814901f21b440747e790da1f9a3dfc87110211ed643887b48ea31efc3a8481b8f7e213240cc7bf10711f563df87d487cb206c1f2475f90361d7a3aec81b0eb91d164348744902f21a44244637907a18da40ac83b0c6d16564178594902720b42ca455990321562408c8150ab1203e40b85588a0b203c282480d90261412405c80d0a091f6640885048faf202c28243e58fae0f923a8c7d907c9001e3a880068e971d2c00354a18df62f4a0f3c1bd03cd527e00d82faa93b1b7c092832305f1526e0ca949982a606caa4bc6fd246d51162a29444a68f07249a352f989a24be29c7c575271d4bae0df92ea81b715e406d52718af249c2944c5d925114a7e0e4929ea4bb15dc92e43d387760f4a1ecc3bb07b11b9626a86e4824f135c09341fd838a07f22c7c5750b1d162e2ba858a89e7134427944ed89a213b2278c4d109e111261df844887ab0eec1ea43d787760f5a23cc57708f116462ba859087e70ef41f9424d838e093223dc57708f511de2bb847688fb15dc23e447f8aee11fa17dc1c905f50be60e482f885eb072417a42f783920bda90cc1c9243106de2bc81b6836315e40d841b38af206ca976c1c725d94a660e39298a48b15e49225495817e02e4a35c025263e4fa60a881808b134fa462d41d78b12075aa1ac49b2869162657687830b12163452a806f27fe028c39d8e4ea7fb0524428c6fb28c50cf637d833c8b1b15d425f873b0b1d162662e857515da1e0c62d860d10a2163452a82ed00de0aec9fe8e8f22ae150421485888b1b31743c18c5b0c1a15d44ad858d24f214ec628862b18ae01d475f8c53078652548fc485198ba1e0c62d860d15da51ac52a82ed00de0aec42880a30c563a2a428c5390aea1504a29885f10c221442c5848128ca1a72a4ac03b07a951ae3c1927918a218ac62e8c5b0c1a51ac2c38ff50932314aa35c78318b62bb42ba858b090249e425a8c5318a2315429b80750c1e51aaa49c03b013552460ca948f82be0e3c0dcc579037152362b7930aa6fb15e49be522f8af248baa45c149291304c40b6548787d2148aa42c3c30811520e2bc80db0172042c012815924e151e64ab895b0252050409c816d028a05245b6857901b651e2a40c1a528ff1554231547d87ce12c421a547b829a488e299817126c6488a962d2c510514d660a49358a8f34cec01241b58af206d20ebc35703ad50be9df870a986730cc620486f83ee17f23b9c0350135075e62c81d70a12143c3b98aed0f06314462e86110a661bec387946310b6217c0a4887110c22db443788210b02152c3998373245d1dce29e840ba85e315a0ebcaed18b2102c3c18c5d12ae50bc62b93a903ae1bec29984ef02521dcc2c088258ae2314a3b9c8251042209c43088650ee61c3c0b482111ec150be62e86fb15aa31629f7c5a30c4930ce38c943d0e6630cc0af942ea753134437a93ee89df1bec26884ef0dce314c9d4870aa85704c4a1544eb8df62b52205c78315da317462c8c510c22) (q (ReplayFast.packedGroup 6 0x4a9aaa4c6fb0e15551e3068782aa8b186430f85b4aa8307ac11c55038df631faa1ad303292d4e8e037922298bb01bca8f886525e605c24aac0cf12aa119262bc0cf0349315616883aa98a7063ca814c5180de51ea620c7d50f19255e2e983d688171bf438640298052255c09e840a96db067407481b092b7182c29a86fb2745102e014840b12ae150c27693530bae4c7426885750e3e488402080c724f20f5a4abcc5718ba1bec2958c530ae6255c094943492af102c62e80290a861bec295858b18a6255c4ad8c410de231445b6815301aa55049384c518e3215cc266840b031e0e14399887324c2203c26e843b078631542568c50aa87053c4125541830200d45ec553f819e075aa9ec4dd2a7730cc22b55398ae6497c61984dc8fdb1fb443c553789ba4f3c38354d78fea21d4a6b5535902a1c3aa99c7d910c954c637f880b10e954be432952da696160262cc13d0a7e52aa277c65b07ad102e2058029027a31642058c5d0a6200a429f84eeaa57205438555298a3a10d2a93c5ef248154960ab8184aa470f9c23b5521810a05540c0551f8c1a1c42a8ec55308a9546e04a817eaa3310ec3df55178a1a14840c0551580820f52a89c5210305544606781a8aa1f0f7ca0047f98ade149c24b83c30ff1543606f8024aa1706e4a7fc0e701da0092a7ed267034152061ef9480a9df024c0bf533b82a64cec06d931ea8fb176c1ed54658dfa2b529f3c0cf02014f56414876b02014a163fb8822a4930e040c7922a95db0554a354a558cd6119c232850112ab15540d2477987ce131a06ac15301a905ae31c8662805300a452a8aed0ef205ac92493ff0e763174628931d0b1e01c429d848118ae314c2b986f112a9492662c802914aa4a14924853d18a2129457680710ef21614410935129d600a452a8aed18b24a14924853d18a212943bc8c5d00e2161441093510fbe205437d94eea49331745768c5924924f540c4819516da4f9c62052498052492452a5453808253429eacaed18ba4a1462c87790df613bc2c28129103a2084998935102da05140a48b6d036631041b993d4a50b3164a3e8c56a493127c6294c5b8ace1cb23bccaed0a7231720b5cc5b02d64a1462e86fb15da1de40c4819516da31040a492488ef34a5429d8aed18ba314c37d94fd005229540d081290ef2314403894528ef300a452a8aed095a519462a843b0ef22db4a85816d0ede500c998846529fe1cdaa85c1450a0206cc23083732a131fdc43b87368ef30524067877902d94a169428c56a62b0f0c2b9931509bd4a169428c5caa0f033c42052858df6314c2b99285286b1bc49dccbdb09c105ae62d94fd005229545768c59286a31742c28821102a1f7c9a893b918a201c40b553b998b22bb4a1a8c5b18ba53f42c2882126a214f46298571103a4cc437d84ef025231040b68861028a4ee45b65435a86a315aa82c6650e61540e1c2945eaa0301041eb54ff81920dcc0da54fd890200a452a84a9094e3164a798c50a9f71184a7ccbdf0e61514e305875528a552d69a894b4a9ef03bc93849558966314c62a83c307be255426e54f590e6498427054f38a82162aa78c15f071e06caa2ed45d296953bea74870aa9db0f0409484eca9d704a40b454e98a6e1b9c27983c1296352c420441f183e21c0c2fe54e780760272a72c06908654eb60a485390876033c0d2877f0f0220549a887f702da118c09484ff275a4d4a412c18f1049536e37d94daa903033ca4054e38fee1e029d0c5332741538693086f109b9537e0b694dd8a061c2aa6dc66b0e6153662aa8450a9af1184a6ac5530e61534ea2a94d1a442031aa67d28f26624ece9d99412a99b1bc40988be0a99714ec2c854c98b6a531e221867308ed53164168834a98717fc36654c18df61cc2993d327277e525aa5fd2d925ea50da989d31309b952d63bf87f5290151a6a3484dca96314040b8416b8c1605aaa57c035018e004c04e416b881e10341e0850109fe05ac3838129295d51f6629857115da14cc0148a55093e15fc40f926118ba04c49cc54798df61ccaa2cc6e728b111d63208475089150d662c802914aa316c25494b0a74304c442b52d9829a05c20ebc3df08c500a6014848103ae314c93c858f18a21cec24c8c5aa4970584925458981ca046a0ebc02918b2314c24b8c510902075c04b85890c42121462a8aed0a6610c41e0947d0a7a315c62985710b02207c93092d8a4c7498c26e458998b2162401452d1a49a069292dc3c309be113c619c7eb1009215e2b792d08ff3137c93087e1903e15fa017c573005d156638c855910c900be1e187e109bd00a6576802f005212ec62885371866314c25f8c5b096a315442b816d02922db4620850309fa051421d87f928f248bc62b83730ae61c649dc925b1aef156443c485787be10ec9d0876e8ff300a4576802f186612ec6288c5d096a31541ef85370ff2043ca5a47f99aee05b43b786fb10111a6623086990ff2215a619c4bb025204c462b853b09da4d4c37a80bf07ad00a65768c5918ba50d440e933118662bb462e8c590a6650d4410935102da2bb462c8c5d286a207499880291867140c0a48c3316d900a6017895712b600a45b694bd81b602fc08780b924e252ee0ac802480534a1462c802f15da3174a1a8c530ae2315c0149222a973143c93854b5828a05249388b6ca957) (ReplayFast.packedGroup 6 0x102c1e483c7087a10fc09680cb0bc61652af5c58f09021bc429584cd0dfa54f4564814f07024e6c3d887ab0fb2216c1ef840b166e182c6fb8b3cab8314ac39f81a10b1e564c2b584810e561ca432586e72b822c3ca9e8b10ab831bf4098814d0a560fdcae08cce904b4d64ace8824abcf0f7c672559da7a21cfc0d0856b01861cac39485d10dee555e2d48662aa77065c224856c9e93065c17a4825869a4d64ae58825159a28d45808f230e7e564c5d68071029a14e45cb95950f624bcc96c48258e7e2c040a78f230dfa564c7a4882519a5520698387b09e934c74292858f09022c040a78f23069a3d2458a8a7d00e24b643b7928f280652046728df72aae33ba7a4cb01029e3c8c37e88249e473c8c1a693592b962c046788bc70702063c1778b4b2bc21bfc18c87b1260e517a791c34d26b22c041a38f229e6b065c0d04f238e7e4e3c0d0858f2b2614942b5819709021cac39482f50c961b9c7918b352a7a2cfa791c1311e46338ca9d8cd89e4704c41778f0096034d641a68347160232445858cb9026256741d181a12b2615ac0cb8ca505ea1cac39485d107a632b41e18f491e6a4bb41af8f22ab3b0d1c58093592b962e346488385068e2c0465c834d161604c49ac8f0696031cfc1a3834d26b2572c5808c8b2b3a0dcc5c3818f0df61c645828b8702922f72ae5c19503412c06378852b26b20d341a3873f0342163cac9856b032e120439582f50c962c0409895cb17022e0ca9dc573078654ecaee4b0196022c0ca9ec573078654f2ae5c1a10ad61ca439581990de204c4af395eb272a570c01f95caabd70524ae08caaabcf04c42e886f70b521a0c33182712b973c04ae4cf0505fa3beaae2c18f07024d160a79345245556f631084bd086156e606192a8a64f4c9cadc956f197956e61c1838717394c9e99388072b714c9e37e8383070e4c9c56a8b96ab731becae595e6ab5f094412f825d21e144ce12b82592265058e08f8162ab33168c37b558d80864dae2ec92a8a6b30d349b5958d26b21cfcace558d832a56629d9c00b0036050a9acc34d02520d1c9ac95af2ade4eccac6556f99222e341c295c8a767149caf093b32ade2c6aad7ccbd19ea4ece17795e126cd4d661a6936b068e56e41a3934702520d3429895af2766579cade85310df64d64ae255e78df657aa9d9c5310dfa1c2cadd885b2bce4a3c99893b3172d55beab7816cab5f1b9c29886f10df656bcaf595c5160a4d661c29358ab5f579c5cb83872b5d579ea1e838310ea579c3d78acd2bbf053caca55b9825257c4af98129264e1becaef87192bde21d43d783830de256e2af9c6f1196957c699386fb2bbe1c2c42d93310e3257be399943d2b970e14ae253278df6577c6468b1719da2e6437895cb264d201e29895de87ef13341fb87ff100e4984404875910ba05bc1fe870cabdb197c13955c5971257145c355eb991a5714645535582924d52af4c2ef06da3eca271c04507b50fe69df870e87ef133427183f902de1dbc3ac880910ce0fda1fcc3f90806202442d870cabcf05349cd87af10ea50f2af2c54b0b01578e39b93330afd57860a7814d15a5577e2958539168d57762b984e08bdf17bc2f68522abb71a0415055c7ab8e11e2aecc4992629575e5a585331ab9571e14d8476a6d70e8cae3936b2bab56fc395872f0e36574e2ec86f6aba315cc9e7d3cf09c1573e38c9326ab9b15cc22a8c3309c1572e2a593b8a6d70d1c9b555c999222e349ac8b0aaad3172cab455c7868e010c9b5d34723b70e8c7e083a306e656d4ad6518984ae097486b4e0b9c16425684a936b22f14256180830520e5382e84a918923b537066e08e0aab8b1bc4add55c38cbe031aabac6ff1bf355d42bf4dc19b820c046fc55bf8baa56faae0c573261556fe13892a8ab7b1bec385885b266256eca1e8b04ab7715bc9dc55b9968e32d4adbc14d273556d617e8f72ab674d9491255b1829a05b2705cfdf1c163efaad7d5ad1fd60c047da55ad9fa60e8c7f055ab8a5656a637895a78ae64ee2ad2c52b0ae61bc437e93b8ab470f0c26f55a18e16567e981857ea43314e440a93510e1e140c0b646e18dc24862acec2d1075d382e17e8f709bf30c2c7af4dc19b823eca6fbc4b30b1d37061828f629b5b36b47058db3060a37da6d6cdc11bf20c2c6d64dc186020bf46e04dfb9b86383417e8dfaab3715342a58bdca3130bf48c4559983660564acbc03d02851ece3d9887aab2b0e0c9cd55938a824c72ac8d4972b1f4efca1e558d99e256345a55367a87a1bfc1c19366ab1b32e4ac5d43d070656260a682ef0dfe4d9e9b38874ab0f1e743d3558587ce12bc21a55838952160aac0c37b029e4d841cc557f81320d2c0ab9264a86b50d42c0557d87a2050497c557b88fa142c2c855798c2e1ce4abbc6650d9555d6a20881caae72184575557180de05a2ab7d351104248c2095c0c9025531561a38c54aadb002c04e525b8a52496aab5c2d129591f563ea8006aad31724397556781e611faab2c4b30cf61b425e8c38917a1554e0a495532461558e9189561a99e2072aafc3190f561dba1d5c34705ce0eaa1fbc3f70e195576414876b020d556e2b7857eaab30f0c8e0555780e2182ca5f55558c1a0aec0378214aaa720849a89488a99b1beca6655518f621ebc983954f90ea4ecaaa6c18f070a1c6499e554b8baa)))) (q (q (ReplayFast.packedGroup 6 0x5a9605580f4ad47013c2f281e4ad43160c2c2854909ea118aaadc5272ab55a7e0f2969d8c265a6e40c8796ad27015407a42bf81525a4c15f52e5a5ca06fa18bc54326390c5618b850306295a6610782111d095a5e0159216ad2b107c9525693ab0e06fa797d6931e5e0c24825569385fe0bf478a5691871a5702b47c0cf092651b40d4568d87be122c231568b8a86060ab44c2d7075134be6978d290916350ab43d0610606459ab41c49d2d055a16243848d1a4d5a0e24884a31a4534be24284971a5d5a0633b83ed08ed4f9e24493e6aa7b14a4a9e41218a5e122c2bf40b3824202cc012567f8a5e1612415c5b910554db627a850126da15fa1c5c15f071606da230c4910cd659f439884f709fe15fc9428460acfb21dc43c87f72696118427a857eaa1319ac9cf86ff2a1104fe29f808b027e0602b3dc13d0a7e13b49a985d7017e02e41eb809515da0602b3cd3370b0159de01d85cd08460f5ab3ad1a722421a4c8d256738c1a182c6085671a00e3eac3499000acdf1becb0a566d827a13b2b35c2eb075d59a6007801d018d593612780c69cd3174c2eb872e8fc3125c3f04e519cd2083c10482131ca139a6b268211040a39a2b26d64d1ca9434686890ef20da094489850d1a1a2094c12e902ea1a3410c12b90d0a84b39247c082031ed54a0e3c1942525063202b33c03701415996086811908f1598e298849d2b41598610282092075597e35092ccacbb282430589d6acb7432c81e825722555966b2c965b20ee0984833565b84ba097c8dd5659a07a44f4131912aa1f30d7c87c5657acae59644ec849d13a55966251849713d5595e50289d7091a27c2b2acc3d05de312ab29c76b105159462b8964aac9f25341778950a12304b41aa5033a066424412a9046ab3f567c387408f811e0214012564d8416404ab25c5310c1a50fc2c0564984524a6ab23ccf505de32f28c3d11b20ae097c8c35053ac8e592488b825120a5592612a8259206d591e86e90c504be408ab22c5d52575590e29d931cac8317b4382563fac7e127c2548b3cac7f288424e8a1aac7b14c42c0563b871a0ebab1cc65b0dea1c9ab1bc5490afd58d63109584ac67143c1c6922eac6315c42bf562f8e3e15b2b16c5712c5712742bf562981b651dab13c0ef01d20092b12c0f91db5588e145823cac4314cc25280710b0a4d8c96c47d58faa0f32b0fc1c5038608f2acdc043008e13b2046c08d007e08f2ab0c14f0dfa14c41c3959b295355842c05459902a4d44a2c538b8a62128ca54938a863706f40e0831aa81714f4ac2440f8a72182c03881712816103ab0ec53902d9516629c9459292d586e2a98460ac3320549c65459a8b205b23f6c43b0cd611543f68730a79357f4b02922f032a06d40a093c8ac2f12f43108434ac2b1c2c9df8730ac27147c0ae84792c231114012560f88fa11ec28f85690371583631e8448ac1714f421a5609807a01042765477a4ce51da21bd5fd036e06d40ae8436ac0f035c06e8024ac0b48bcafe81950a1e05740da84ed0156010401255e1811a020401255bf807e56faaeac8490479520e071811b017e520aae4c0970235571640c878c8fc30f0c2b7925f0fce1f82adec6210da1563e38c8df8aadf3e6c7cf835f1f0d523608d84bd2a293576287851f086532e62df921725c20792096c12d197213ac6ae53c38df61bc4ac7870aa6b31bec9e18afca61716a437b4b05812e56f2096d359068e2c1409651db85fe0c62780cf012b920c0c17f8f629e033c047d983091ebd2c161d181a1032e4c9c17a91da825b0d1c65c834d025a35749ac8b048f6750f43d99594960b572c403930b10b621949479331269616042a6948d160a322c6298b86a91b50f4a098b96a617201c37d930b0e154eee394871b05ee382c993c03f2ba94c2e0d09327032e0c1c18682f51f653d269dd858099734d641a683471e922d2c65c814d2b9633c45e382ef261551c605f94709e9335749ac834d068e3d245858b1b05de572caf08ad326170e04924877f0f5e1bfc18c4f4982623d24ae5956e9e9306847a481311e0a0534098948d06023c026aec12d26b20d341a3930b197a2d3c6ae81310a5a572c5e595c519e9580e0628024ac0331041e5495983362562affc25122254c2e0969359069a0d1c9858b072b962b3ca66d5ef162d4c2e0969359068e4c2ca6695cb178557f60ac922ea99b57fc1d195fd299957fe0988f0ea64f3c1cae59326abfb05140a6922f17114c2e1a6812d100e0d1c0d181492bf61bc4098930b02da15343b7928f264e517aafdccb52bde33b2afcd3050b0120de309807780ee1d7441b55f788e6131aafac4852be710ec23255f18cbe1caaaf7d5df2903520492455eb8cd61cda9aed35d0edd52ee0ae94baa73f126421d83df273d570607081b4a6830bbc1c093412bbd567625a858eaa670bf47994f238a5614d45974bdb871a03840db4b01aa661c3a46ec541097610d246dc71b05ed1416203927b0a09209630590048f5b03cc0da46d587863fca096c347069a4d645808f23104a5704177812d026206840cb82f51e0104b6ae095cb0259102e5ed84dc825b1bc429584cd0dfa1cfcace81a10b1e564c0c4856b09021cac394864b0ba21bdc36a95eb158e236c46e8a191656053c1c0857327361eb43d887ab0fce498498387d910b6115c22a95dd035a) (ReplayFast.packedGroup 6 0x5d1a9f8d3f12a3d5d1e30583c326234c4438853c78dfa4f1caef413facda4d2409f942cae8b1bf4205574382ae024c1a58184ae8303ac92e573f91fe240c012573d82aa021c0c04811acda4d2437a9500881714d42b983c30de2102a2ddc543022e162a18dc6fb0a561c2c374831b063a0c6437d84cd0a5615cc3ec870f0e160edc2f180530b761c6430681e50f22204c3268667087a20441b2880ea61716649854acb892e2b1c240849d090a2b4456580e52e7719ec92957398df61c6433594faae6f0dac1598396ae6b1504256858aae6714e409895a8ae630de41be8a62811b0b6c0f4808cae5f19ac243869aab9312f4ae452b98db24ae40f2572da6622024b95c55128f15ca625a858b0a16143c23c85690361568e2b995a2ae4f057408f8024ae4b169c0e281c70b5a1a0414f56758c1a182c56d408d8c42025c582823d011a176cadc4d639ac6371a8d6d1ad2ce94d060c79340ae4714e4a0a55d98a525762a5fc539297d4c562949314805f14a401754a58a5e5292b6ac1c52da95af61be96bc9a5f5a0c697568589225a12899c2512265575e40395d6acbf14e4a1b52d98a724b623a8c3b70ea10f961db83e4ac9317acb2f4f23807259220e6c5391e4506ee0dd81ccae434a3ca2f571f8a7613b2b8ec543271d4ea629e93a8ae371c641bc9478ad170d240ab968aae2f19acb0d8734accb4c340d4561188fa11ec1f79610a59f1344967447589a202d62b680b508e9595e21d968c88c31c6423055c19f8a0e547ce50c1832a570280ec1952d2124b639f9642857f0afc9e596fd2e265c6c49683bb077a16942ce853d218124b69e582bf2cca030cb8b85ab003e0934b7e965720390afe2ce801101865c5c95485ab003e09349e596fd2e2603dc2d281170232043c1d883a92e360afc258862304820e2449642bf87260eec1df85ab09a60ef42d2859d0d02130429e92f908664d340cf86250e3e15b40ff8dbf057d5c6e00885af004616740a186f72e335bcc39657178e7e163c08c83b0accb0efc1de966508ee11e414d83a8a03b16942d586811f223fe47eb8ff704b64072b8ac9a92a862622b89c3bb2cda5c3e2d7859d0dee5c3ab88d1b123260c2c83050538b4a16743148e510c4924b600c85a503fa167400892a90b5e008c17d85ab003e09343e68783125a24d41779052ae1f5c3c008859d2b715c3e2d780232e1b0bec6e047ed890e1fb2b85c53b26995c260728478ae0f0eec1de85a50b3a150425d90c1885a10bc04b8624a03b259433589709cc74304731820b04224072b82c1fd0f995c0e24e88aaa3ff47f48a4868923fd215e29889ff13d6215c3fc84812dd62762b80c53110ad5bfe37d958eadfb16ac2ce923cacc715ac395565d864e1f32860cebd2182080c846562f941226243d989a8a08715c4b31501b87760efc269962f269939beb2e8a049ca312f4b7547cd9ca2410c3e6901b041a39bab7dc3bb077a151421956f9870a4c22b7bc503034d5bd617083b0ade715ac0d0553d893654f2b78c389075d25b64d489450022008c00f801912da5b941b681cb204e4164826836106aa0e2483355ffabfe4132b77c54507760ef43109238aa230e14a88566d8a7e59b2b76c3bf09a606542b656eb87760ef404a8545085d55662419558a14712f404d50439ca23a2c821820321454dbe11592a2a4e756fc7804ddf819e3b326e8d2a905ba4b026e7c9bd07862712417c0af105d36ce06c8445888a11e263ac4af24e53196999943c98c315dc2ba8db318c231d42478c6498c3124c2528c609b6715dc2ba8a5d14b6122c52b4d9da8da06aa6bfc5312d1d35ce2a5855726dd0afe6c18d731afe0afc6ce4dab870e0e146184da79b5636cc6e8825d1b4d36ce1298db29b57377c6d582571b9d5ba62bb8575022e131a704c0091bdf004c0634dbf9c1236fc12e82631bdd36fe6d582611b7d5b9e02095418ba60f6a702ca8d1a12374e24d8cfe9b970204aa04dbb9b86383412e8df48ceb19e433a85b49b7307a41a04da39b72374c12b8e049adf15dc2ba84c69acb15dc2bc8b650cd62d7a123c1bd048d358e6b186c31b9a370c1018d709ac735946d18dbb0416358a6b2cdcb1aca08146b74dcb840608446e556e5838e09342d580249b6709446d94e099c12377c12f8db2adc715c4aa656e1a5c20782b67c18f28bd1f8629a87e0844b0894b6756df8b42198ab60c24b04925b54b6081fcadbb17c4b6c56db8bee07f2b6cc6b525995b5e28b851b03ea037403356d58b4a07e401256d380b2015415056a78e525a9c39656d1974a0f0c5cf56c78af25b1cb5e96c70af22dfc6e4c385190536be6ed8dc9040236bab67c5f12d9b01640fe56cb8ade2182a30c14928c1371eb658dc71ad2080c6d556cbad9608041038d62ad9735941068da28cab18c432a56c988ba491aac3c037013d0b0eac382c29bd737acb648da3041e372ab64c209040236ea6f5cdab1bd608146e355438dfe550ab63c5792d8b0dfc1be837916f95b0e2bc8390ad8300642da56bf8ade5532b5ec38707062e3ab54c04d2d515aee05481be83cf01340f356938aee15e4b4956b9821e57dab49c0ab2d255ade31a81bead27042cb4956b58d1a5ace2f08612ad63013cb5456af87060e145aa56ad809e0792b55c5eb0aee18e43508680ad53179c0f242bf8c6a0afab53c65f0e85)) (q (ReplayFast.packedGroup 6 0x14c42b8972706e65fe459997df16315fe60948531029a6004bfc57fd829a1eca659d5cb2b524cfc65b8141196556a699f84d92b9604a43fc95a919455fee3789262ac534cfcb1497f7969a32ec0a687b319e558a6bfb86e72ffa572cbff85312ff600f4c01853d269a0eecc02814d11d258a45105805aff21ecc4d657f9807a58a4bfc5803969205343d98ceeaff704a42b8849f0afe207499897fb30030534ad957ffa67e32dcabe8cb3827232cabfec6f12fed5feea1e8b18996714c42b8933f1316263437d972706e6323c38c8df90902127c2428cb2ae4f0654b93922eafef14c42b895cb02525fdc37e870b10ca4d2cb18849f203a58fc0a697f98f662a02b93c1b501565c9abfbd33f1612584e2988581104220549a894de99674cfc4c5898d14e232cc071961324e15fd629885712bf15fceabf940e8ef310cc3bc8430ae8b5d1468057f18e060fa44375375a6ea34742b88ba910c2332abf7c53d26a65fb63739548afd714c42b894a8af8f15c424b97c6afd3127cb8057e78ba6138aad4c6fd0a6256a469a57e58dfa1c2abf1c3c323e9498e24b83c324c615faafcc6fb2bf111ee23d847f07ce132abf0ca4d00e2304abd9d2a509e54dd69ba97b2a9eb0e1437d87190de253d439957df8e32125c6fc57dd812a1514b9e9494afb732dcaf78ceeafb3328caf78cd6afaf02e42a293d3012a147c0aa8aed2ebe5da40e281c3023208e2beacab30df656aabe1c49715354dd6be1834927ca4dd45e484eb17894dd61a493e502ae4dd46ad8cf32fa71becbe8c3852f9f1c6439988752f9b20549da53758ae25f34094817f03061514a8a9375022e132abe6c5310b02207c930954d2f974e6467753758ae255346778cd7092e4dd2be1d7c317922e2c2b885310dfa1604410881515aa1c2c5e286e727615f26ad58d5aaf6b0e24b4457b3af662f242b88ad10a72248c49097b50b02208440a9351173621545c586fb09d61c2c3878bc50dce17fcabe853d26a604a4b0e8169028a01a4ab58b6500de28e486a9476aad70d1cab557bd87d65d7abd9d7b52f660524bde97bf10424d4440a8571029214e4b0e97a502521bec430870b19de5f1637392a090e314f443857b5af6a2b445e48bb10a7215c424b857f103a4cc4be28b8b287a2e6abe3c40308ad5f16bda86fb15a214e45e485711762125c2bf881d26622e6c38c873306e61ddc5b2834705a20ea2be1d7c319e6550c65d57c38ae22184ab08c8eaf831ba42ca57bb9ae61ccabdad7bb2f6a5f02bdfc57126495ed60a497b52f7a052429c8571092e59fc911882100e24d44bdf941b0252030c0d096f3032e02fc17a8f01255256fc2ec872caf832c64af78b08af7f558453857bbaf660524bda97bb2f7b528467957bb8ae21ddc0a485390df621847a48bf9068e3f0abdcc3852b1d5ede2b8941b26c74d8c992577581025dd2bdad4a119ad5ece5a68b190ae221825eac6f117a95ec609e8c5924da06023e3c8530f8d5ebe1b493deaf5b0acc1ce57ab82922f4abd4c60b2a695d1e3789746af4f182c3068a42af4b5ccc281942aaf471504256931aaf430dfca2084f924fd5e7e41d82b10f055e7621d80cf034a538c231541da83a1c3abcdc2b905661e0a97fc36925fd2d4e0a486fb06fe2d4cbc6d28f26625e32bccc36f05620e7abcbc0f903555e561bf93010aae4c8a9c9c14d27255e4e0c7837727b954762a5951caf230bec1a24b538f822d4c1cc542b8ae650aabc7c139028200925a9c53916a5510637d837f073a4f743e0855728815e361bf978ba8f2155ca2f57898c9e1934409578786f25e16a2d971aa49b0ddc0a496cf249a4bdabc1d28f266206a42ab9478abb714e438754618a725182a9bc5350ae60f0c3789536ab2f10ec1ef9738a1a7565c0d04ee9a08a44cc8694e29a32643941af91669c4337b4710868d1c513b967798ee504ae3ba28bdc5a7038e16b4aed50f1a1e243dc8bd835f237543c6bc190f106b24372bc1c36106b645d2bc0c24d0b324aa2269c3bd09a6148aa9dc01b09ae54eabbfc6510d355df62cf85a70c46587abbdc5710af94fa629f813727d14c462959310aef34b342e496deaeef32d4a348cec95db143c576577581ba0b4c0f5811b00ce5dce1f784c0a2b75c6c67650d581ba07d4b7d5033a066435412f8251221943568ad825921a95dc60a88126aedf141c28a8182aa271434a89576dadaa07f2bb5c15500cd503e2a28095281e546abb4d0530a8a025405f94950b3e169c1ed86251ab9162616d84b70b115d9eb2292bb0bb21c9abb2c3c30c2247e2bb1c6fb08155d860e481c50681503628984d505f60d02890c50b2819447e892911f089a4482b7dc3eb00cd414e04a90532df55d7e21a842f2ebb17341ed575b8a7e2042bacc055006a027ababc13d13f227ec98f4a5d916629740629266aeab15140c0818301320d42537cbeb056e29baba9c19703920be42d79266a76b14ac9da57518a8a59b409e841f03012aae250849d090e2aaaa34d71b0e320da417787b790e61edc1b35409a88613142c55313899a15cc40752fb8cd61c4434e84f525f6213a388c6fb2811101e989840680fb14ac37895a90e1604a442e818124c2147ca34407b80f6000403e47098e1213dc38853158932182c98a574fa6625c6aba6c6fb2e9719ac39b974997be57caba3c5730a56) (q (ReplayFast.packedGroup 6 0x4a44308c8d07121becbd2873d17c233b41d586e702721cbc394865f2c8a2b2e38d935690c30b645658860aad717649604861825221829abc2fb1c1521860a4853926ad1dde39e966a867b1ddc19e8861159e5ff45cc4861867a1ddc4308856aa9f4a84bd954458efe553aa1ad0f521ae097481a53758efe4d669a89722a6230fbc23f4bafa5420f5c2794861829e21843d98b1690c3053c37e85390e7a0e1c9c9955106320bfc7f0433d8eee215c19e8b89159e2e6429c873d0df61c64b998bc3262228dc5d7837328f221d440a870b0dce4a844304baf8e321bec39e8539123e24741d58b6300de4d64171865f0e5e1cac37386f50e165854a2a886310ca199493d92f30d961b3cb9185ff0c2a1204280840d175d4d665bb836d055a072c75491371e4641ca988c73d01864f2cb798b77068e5d9c1b6935916c50cf63bb8857067a2c1c58b86fb0e7a063c38c838528f221d443c8815260e44a457b865f0e5e1b9c0d384f90e1544a61b68389237d0cf63bb8857067a4b24646433da69e052429c86fb2e664b2453f8ced0e7a4c4466a92a10dce1c2c19e885b10ca2fdc94792f305ce0d1c1d5817122520dccbcb53118a7201c4a31817117ee1d641a38867232e3d14186870aa5931becbd54e3399aa18445fb4cb38aee0f9c9674b878c2215cc1e1931091ff07bc012433d8a7229fc19e972291b719ec23e48c181e200923bbc8570ae214c43bb83110dfa32cc46088ff158e125c48c857f159a208440a870b0dce236a47fc5310ae254bc38593b50dce2e1a460c5310ae2053447f8e330afe208440a88c1292d38ce24b87b31721236e27992a50e7a1ca446d8e0a91ff053437e83110a6238cc95086e711fd38ce298857121221cf47a4919699675fac3bb48c18dce23025c3d2a11599240e2b8858091ff15c4a1a48c18e7a5bcc394477790ae23043bb88ff12062b02565c73d06e60eba481c5310ae22b1c24b857f1042205437d873d15861c646fc837307564b2455e48ff8eee215c4608acb269e2b2c06185310ae22e0447f890316d2125c39e93cb2de615fc05f81a106aa1ca43958b7d1042499c27786e706da205404091c70e12100c7544acb8a6215c456584970afe207c41087e7102a1bec385870f0dce1cf4397864b0cbe52bcadf97c71c663992565c531145e1cf424f92252742208437d8bad102a1c2c37388618e5e13cc32d95008eef215c460877710c21cf4bfa86e709e639a4a804a6783d20a7a430c57114ce24644304a67965e1bc4bfa49198a6215c4bfd477790ae24643bb82eb0e7a4f2cb7980c3075e0d1cbb3831f1e011dde42b89192f7e20849a8881d26624a3c0a488c10a6215c40b88acb0eee01c437d8c532f76299c51f4acb82922b2ca508a7695975efc4109351103a4cc494781492e461bec62997bb17e2299e1b99444800f10fc0034919af7e20849a888c10a624dd448c941b0e7a5bcc06180bf1fc258e495483091ee524660a4857114ce488ca508c8500e2298a460ccb312322b0446188c10e7a2b2cabe92a12ad60bac5c3556b8dce2e1637d85310ae2283c24f95a0959715c45668acb0df614c42bf97cd10412b2e24f8acb141d2466659891917094d3e1759604970f4f2c0d09477075e157c0b083eb06564b3a48cd56b12325e9439e80c327962dd45cb8347264e0db49ac8b60923314c439e8b87093e48949d097f5103a208448d8919172e1b9c99888150df61c64394872f0e621c3c32d86650bfe5fc4a2a4b87af4a28d25c2c8ff12062e1451482eb2bf255f49e5947706aa0374ae44b858a6215c424f92252742207c4108b870fce20549a8853d25424be437383c10e161c2428185ff02e201a4ac2925f170932ce9a782eb1966581639e96f0a6b3072c839486190c22c52659d34f097a0bac29895f925421b9c659873d075e0dcc9ac4cb385d614c40d08189196557e684893caa69f4d3cab5d2a10dce5fd29a7d34f0ae21becaa68ad5162951d6257973aa69f5efc4109351102a20749478149269e14c437d8c5309d605c43878a7d00d201bc2ff956b17e9511639e83aaa69f15c49ba92a10dce4d3a9ddc86115f94dd639e97f50dce4eea9a7c5312bf132ce0a497bf103a20849479351034a03249a7811a94cf125c24f8a6699470e149eb4a7187120ea24f9c37311d30b641d74857a6ea23a442b89cb1a3a27344f98129027a4cec68c97e9151d27ce2b8949b1966125c24f8d01288a2a3a42bca710dfa572c094813d2f9204f409486fd29360dcc0a992710ae2328c24f84852faa215c07189f32675328e298857f1bf2207c38c92612f9529c699f949b06e632ec4c5898d191e15c429886fb0e3237e424b849f194629c49cdd33b288923a69ba88e9139634744e68b272c523404bef8c9b2c422a3c06d939b02521fe4a3a8d18a7374dd44748b271a3a58a468097df193614c42b884970afe053437e881d0f5627344e5840b1a3258141b9939b19955f7e6808571092e057c9178cb39966332ab14d37511d234742988b27139a272cb148c9b0dfa5f7c0949801151e036cb998d192afa51dabefc6fd0a6215c4b998d1925421b9ca1a5629a6fa4dd2ad4c4851a2532ce29883732dfd23a699f96292fee32cc47488eb2ffa26c2474d5a91966572cc0181290a625f7c474814d30026012befd5a91966572cc0181410dfa) (ReplayFast.packedGroup 6 0x19446f791291f9537be17086e70762461c09c839303460cf46e588ff0ca20ea41c491af2e221c84b8a8def09a20094a868da72441372e06180bf057e372c0e1929b255251dc04085cf2f65372e17086e7076202fc8c382bf0726068c19e97b5268e46bca3b80131b96468c32888710e5a605471491b18e3a0932438c6830e425de443851a395ee312c8d18c3ca35f23944d38987234705243d943f98c1a0fe28c3cbaf2e310b8649682e0a2db03c4033500f8a764d4ca16971e9ba30b2ca684c5d883e49b41eb4337833e15b2170c337028204a41c981a3067a0b848c38dd1068e31748b6900f07463faa8b6c8472ad645b47e095b51fc145b61d18fd31eca0bf47da4dd1866e04a4170918702820e4c0d1833d14e23f3c42386f5234637448b6919705fa41928d1c725074a3f2c32888ff05ba31747e251878df65f7cb9d981b162d3d061f592ce88af166caab42e185ae0b8419b81410726068c19e868308ae4d1c1aa8f410186468c1d1872f2b1a604432891872fea47628d1d73b3026563411791ef22821a4c8f54f4186aa5cec06191291e82382c37a86630b5a16ac31c863f301a51da7a0c3a30e4a45f48de82fd20f1115e170833702820e4c0d1833d068e115c061929b302a0e147a086512cb20e8c8ae91d904ba424a22bc0c3068e1a0cbbc96f102824b0c39083a30e4a115c43883851895458e31f824c90e30504961868309a2067c9768da721a215b4b39863d10e1115e83c9141237a47ac12e954685c30cdc0a0839303460cf48d791a32f6a5cec9a3845705ca0b841d2929b20b6462c17e916288af0cdc1c981a3067a46bcbda814108ae030c94d98153016573a22bc2bf01864d1c22b9195224e45ac8d882612ca9115eac686f31b96115a8d1c72f076213a408c91b3234611348d5580b8ca2464c892825d20c1115eac6814101725e3c2d68456b00b02040f7823888af1a0cc02845712d60db44d34457a8ee020422b58058d06464c88e86510d2a25ac8c7811708ad46be8d787252f6a4d1cb7ad16b232a56fc939c2fd20c546be34183b12dea0eb417297792c8a09dc8d7906521ce465c30682570f053c1e341980a88af0904aa2924088a7114c2a48456866f0cdc939839303460cf4c0b980518ba60641d196f303421cb40cb929f1fa63c1c17f8fb4b00b0d1c37d973b03420624c0d9805162d606e37d871928f221d440a87af0e16577c29c8b06b0335bcc3955817866e49cc1c981a3067a030c05f96f30e561cb41d183a70dea4aa4c098347302a0e14b2c8f40b02b312c5fb865103960abc8225813ae765964c08cc4b2b9f2bdcae78c3cae770e141c38c8ca4e70cdcc08927298bb31741c28b169eab46fc7aa830920f531760a4853930263174b9d5813870a29fac08c1a1018a09c42b58197175e603eb14872888eb0a7c23a829ca4e70e4c0d1833d2dfa49cc34197792c2a198c31e86390342066406380412c1255f4279850b099659cc39284771556480a939d6150726068c19e86830cc616a41a382f724e55bf6b0a8683017e068491e8baf01724bb4b7e81970b5a18e4012980d06aa0b5cb78580d85ca03740f582a0b017132cc04c62b2359600658b91b5abde2c1a8d0c03f25521bd42ed84f29e8b031ca8692210e3e40ca793cf45232e0c2483248ff98964b2457b43379e4e06840cc81970ad6062419b839303460cf419c872d253e23fc063956b0596468450f8ae31e5e0aec88e51a187520dccc0448ff8d060104abe84cb2ce618ac7e591a1089a469219cc339018a09bc47f4f278342065c1c981a3067a0cdc8da856b0332600416e872d253e0ea41b98fcb30162c5c38c947910ea205438486931e4e447417f9110b0170624c04c6fb3009601e5e98c8cb00b14e43859803ae42216ac00c683018e00fc02080352afa13cc1689241848208e42f89240a36b0ce416e80c511ff2ebc1d84339ac2a06840cc85690d06031c33180412c1255f431c84f30a16132c23b8725155646aa19bc39303460cf406180bf034215ac0cb833711fe4a6c16b83a906e61cb494f83390ca2312c7a0caf70f061c6429c951f277e51e247fc0bf01861a0cbbc9615175e198c1d88639023246d48d5868b235d0cde0d081970ad6157c05c80bf01860b941d883a9057e2ebc39686f5253e4aa419b83390ca2312c57b959118790ce6b438f40866f23fc27683d7012e090411c841306720cdc9674baf8e4a58545d757ff8c1a303abfdd3bf27190f1620e83c4aff307d41a257f78f1e0782bfac2fd212546a634184cb2c7246a2b12ce4f2c4a3ebabf8c7412fd70b8c1d857e9859629c247fc50f0a1a0d04bb088feafbf05245f057d583d608f2be5c0cf08c55f261c2838714c55f1e02a809aaf6f176413692baaf6707ac11f579784ce5432b1cc4992c715d9e2eb833380820f6a198c3330662148ab9dc38517ed59ae284856cac73128454c5629a53e3c02b0ac5d10ba613cab02c2cb075157e616c83b0a99b14ac29a8d32a7770fac21a43ab80d2046a19ec3ab2ac20cf2430c4852c610cf61d594cd075614e419e812910c14e4e29c8860a25317549544861870e4e4a1d5c33d075621848948571277544a68948856aa1b02bc06351298e7a0b64b7840d981b25432430c53102525eda1d5c85707562c1c58b83850e7a44a457b82e32de10eae42b833d0292))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf442b8a5d2402546c39692c31bde4e4c8d485452e7a060c012814528454e4e0bf80c31b964e4aa8dc2e107521cf41c988572de6068452e85690abe05fc01a976f2ad61c94a8d94d12e2a09cc0e3828f0522499c02d808708fe132cb39862b155647faa8dc17f2a36045cc04520182fe00d4a89815703065d8428585452726132cb39862b2eb2027c23c805915560d0494f920094bb157c0bf80352ede53bc04c808529a2093c52e859f0b4e07140e18623047529762658199032e009452e859d0b4a39bc25086231fe951f6b36853f027a4ca440893e50776060cabe973d028a499ca11c9a70f66261aa03c52b27714ece2a98450a2fb0c0c8be5393ae2602e49e64a1982a20092035c06b026a07a43ebc34306761c0417d406b82ae544c035433d827a59b41a6817f013200ec62c42e185c20cf43eb8a190e7e4e3c2a08683272659d4a035393825a47ae16888e4a35f04b417288e49cd3182ca9b4a198fae28649c7873f0a8223fc734812d014605248d795471c9e01c4a508bf0a35f1a0c31585392f4e47e471291b3078629da734c683271e150439f88e505a218ac802860b0c1a5e946074e25952e29f4571c60b23652b8620f841d04822a6e023947c94330b5c93c85390fae1a0c39f88e52a2a0ebcace812d06e618ac54d84cd0ae628648d78bf12aae303254dc6830c5614e454d8cd3181e2b7e30691b29537182c71281490a721bec8d995e71601286630594228faf28643eb8a9b271e1cfc2a088ff15be2d2459982d123d52b7e39f858f05c61afc395856b034200f49d980c695370bac93c82e516922ccc572862b0e7e23fcbb247d794324e3c39f854111fe0b4416b80a30fae2a6caa397e11c9d2a6e5598a9b272629323ebc58f0a7237dc35f872f0e561b9c2b581a102521bec3eb95472b4e554250ccae32b6a4e3c39f88e5075e14942a0812d06e623fc50c8b4923d62cca50cc8ff1bee028c56f8a1915c22c3c59795d116592b86308807323663ad41e18b14943328547348a1895bf2b8456b8adf2ba313342b99556ab9f53843f955b5a7a249e45a48b330e7e239447f812d23d72b94315976495c7239409691eb271e1cfc2a083af014623fc1b9812d2b6a37dc57155b58df614e43eb95472aa213342b9939314ee2a54aabc18f0e3210ec6bb9478aaa329f47348a968faf0524aa887d717a6393c0388bf08faf13345218a47147e10ec1ef818f0e324c4c3eb555182922f4c5fa554780de393aa0ec0711c9d4e4e1e180751d694d5e03a8ebea3df028c72751eb91ca04b49e8927915c71bec29c8ae32e6646f66778d351cd318448d94ae3ae66309a47fce6907a5239639f83b0867b0b841c981a3067a201c47f812d11ca2b8c3068b1723671bec38c8385278146be37881312ba2547a8d1c5990b4218925a3c04325811a7e328869e91ff23fc37d82e1168e0aa41c981a3067a201c8d18a1f09420b441658ae315ee1834328941c91ff468c5a382a905c20e4c0d1833d05a20b2c37d880711fe19449648a7f09422fdc306941ca3470b5c5a3431b870a1c64a3c88750f5e205443c8873029e0c6a5a3c8e505c21bec1d48373168e5f3c58b5187aaa20e1c18c4f078e16216c94793311252517a472c2e111c936b60379460959710a431548e58df60524bd28bd319d9200640095dc90e31bc467684758f6632d21fcc04322510b8649682e08673048c17d42e186720b84373839303460cf41fc872f074e3f2c32882cb11fd0fe619c82e10dce25b40948141027221c41fc83a7068e1ca49618aca87f30ce4165833905c21b9c4b6814111fe44a41fc83a504ee41948738257232d0fe617086e70726068c19e868312da04e40a091291bde115c17d88e509a20eb419d872103ea00946d6922086730b8437384750e5a5bcc094887108ea0b84373872d0e361cbcb79813905f6050419c83a307f223941c981a3067a0d1c78380bd230e4adc960934d0b3a143428797f92f1d461e396871b2de604e4b864f0791fe4a6ca86865121e2605223ac2e10dce25b4094847510e3600437d81492726601a23ac2e10dce25b40a08339068e4b0c23a83a3063e382a23ac2e10dce23941c981a3067a25b409c814106720d1c9618def10e238a405e978f249619641d7872103ea11d41a24e298e061c04330447583ea04e434182fb0b46067c976829f08ea15dc340487192da050496181390d0623fc22b887126ad25b627992a12c2a54021fcc33905c21b9c1c981a3067a0fe4b9d896d0e5e1cb41d1871d018602e48d1824d0ca243dc89e8253237525b619c83f905c21b9c1c981a3067a56fc8d780bf2e2a51dcb7e934706aa382c1d180dd03d64bb414e43f9817e0ce417086e70726068c19e834712da030c397872d25360e8c3899815070a596457b87830a721bec1fc947892db030c4b64def8b5e5c324b6d6fd02720d1c05f92c30d06115c17d896d1b9651dc009838903ea0374152829d0c7209326e5c59f0b5a198a19ccdcb07520dcc17086e70726068c19e8339025205046f780bd11ca38a48d98f0707125c54bc79801230e063c9c98c8c9e0f4b049d48f06a36756fc714518783d61bec29c9187047e17fcc01870ea30f0524034816f2e421dba714c2e10dce372c1c981a3067a0ce453893471b81239647292c9134d0ce619c97189bdf0e4c0d1833d11fe) (ReplayFast.packedGroup 6 0x148aa7ac53b26a551f62a083e7095a10ba96bc3bd25ad51be159836f073d51861b78fc2a8bb1cecaf8542387fa202a9e6c5d304e5480625080cf24014eb63b08104a727488422453798c1601c437d9460a01f14ecb04900e881f2d4c2074f2fa8aa3cba9b4c85b27194d1637d9794a40319acaf987fb0fee1e1443b81a50aae5302207d2c90a721becb998cc70a764b6c53a9201199612842078cc50cd64eb406795f30aae53e2207c1490a7214ec96d9201199629d4250840f2e6a330297ad24b1c5251ba900ca7527fe1cec66094cb093612cc90052db8df649e42c68cc10b16332c25a938d198a4a4642d9403273d4a363e2839c9e0f14e437d837f1e0d4a0605e924aa4d719ec36652558192199492a522ba5220412904cfef25b63fd2903c4fb101d103e207920707821b9cb8552078a7201c4305817125ea1c22900c14914ea33046628071019e0f7ca2e51a9896a4a528d2c25120e5466e21d931281bf037c012517b81ba07ac16992ed0541453e37a9352a23f4a3c998978aa0c705249a2922b05fe4da27abc6fd0a721f043e287ab102a4d4418c9497060e05b27a2c1731e8a33245a98b168eb71c646bb971a80f701ec02697f70eb53d16bd7817325922c9206fd24b03de020406f83ef00cd3cbe39587290de6198278ec6511bdf030c0144dd1870a0dfc6644d51a4963d0265ad1950612418a170cf2f20b245841818f3c82e70b84b8e817295c317ec0fe4a7183864b042ce946a89a716942d7870509a529760e2917a8c4716742d286228ef35e5c1658bd9054d0c6e0cc856502ae5d84269926b263d05ce1708173027a1de409486fb2e76138438c947910ea1ebcad595df196905ce3bc817305c20e4c52e8857034215ac395819705ea0c6c1a681992e2a37bc438860d14e218acbbc85452e7a580a538cf5723aa0bfc8c24a5d82e60b840d0856b0e56197cadf87290ba2192c18d834d0332065c3bc97152e7637bc4388f55074229742a2973d004a00d4020912108661adc2174a5d8df61b9ca80966d0dee53342d1870b0c5215ac2af856514e22974a684a71801200d4b824a5d90ba1f9c42d93310332065c05f93cd24ce037408d84812a3a51e2438c9a72bde261a3bcc17305c211d61a4937886370ec40bf81a12ede00d408a855f0ad65344137872a82e70b840b983490df60d341c9873d10ae37bc306831b025204f427091b309f214ac23a44e1ab5633b218dc3930e7a215c1708173069a0d246f7860d2e760e8c1d381a11fce18ac2a2973d2e2a085493380c5006a00fcbbc81812cb260540a287b3187908562cf85a70c4905ce170947d14ba04a410a87790df60c6c1d2813b07261cf442b8def2e7618344388a7102e6021c27080bd253656ac82d81cb18f105ce2a282a90276499428a851b0a3e2b84baf80bd0902131ca6897410e2619940b9947894e304ecb8997d690e30e4c42b860d0c56466a3bcc2d10635085618d83a505520b8452e813b026a04a4a3e83930e7a215c0ab87d703be0b443bc926500d20b2c94d88710c1a08543cc88630e121bc46768c79070a072c82d4871984a2fdc295857329e91de609a81570fae1de419f850d030a0164b4495868ef304d40ab87d7108e0bec2d7871b0e5a07d478e431b85c20c6c39e839310ae51f452e81290ef229c437d88711aa2021c6e880bd1bde18347e495ab0852108cbbc8ab10576447a6f7cbf717d6053c8a74d51ace618ac6a84871ae2601fc9c0801d1ba113860948def2eae14ac2b984e10ffe4984998885d2a3e4f5c5fb431b94e21de4170947d0e7a0c6c93281552ed2146c28a81450ef20b8452e813b28fa0e4c39e885715c202f4910929b0e42605443887b31e8a30f28a7c7b317d50c6e39e87790c560e4c42b96731aa20b841d48a710e7a1de4315839310ae59cc37d8a5d027651f406180b91ba24a6c57080dd030a142c033828921a2312c61e831b18f13546265963923492b8637d81551ba11de61c9873d10ae0b84a3e8a5d0ef20264049808514e21bec4388dd1017a02ac0578ae1235121c63788871029e32d2570c4cb0e4a5634570822523592b8611d928d05411de653886fb05c2297409d947d0e7a35442a29265028a145428d851f02aa58bcbaf97d715c21de430f86191ba20074a2a92209ba304a46f797570a56569a6a8c2e1075229c452e934728fa453c37d8373027604d41c9873d10ae5df490084cb2e2a37446a880bd1b820fe495485cf235935460128aed03d60614285976b019203c455586f12e9a35426e8c4cb2efa04ec09a8129240e02f405580af24120fe495485cf047e0a5cb088dd0a413533412082390bfe17c4383862310ba172493090332bba31e2903c4cb2efa009457681eb030a08e4940823f0a1656fc2f5976b01e23742900d713017200945769774a29f13a438f813b026a453c93281450a2a146c0aa8d5d2c5e488430f92010049453e39e977d248256342ec80bd0dee5c542d1802503d64a0278ec13503920bec98f80bd08ad37be37897569ba32aac90492070d12453a52ec2e128fa0e4c39e88572de605fc0d0976f006a157c0cb8dd10dce1cb4adf939329a209bc52e8a711bde15140c1814510e137beb39862b1e39374617081a10abe05fc01a976f2de637bc08a8dd0a40316c437b4def85c206840cc81970ad205fc01a96f30726)) (q (ReplayFast.packedGroup 6 0x321297ec52b0df61c2c42e92612fb20f0c6764ce7997614ac03e973519ce1bec1bf870b10b64a3c99887370e665c6c335855728263222673c17309de01f49ff8cbb0ae614ac37d93b90e1604a442d9755251e05146739317191d32ee37884ef00fa150c2c58cbb097e12ec25a852b09024bf44fc86fb06fe1c2c42d93310e6e5c6c3358cd0a5fb14ac37d870b10b6217499892612e3633b41e18cd699771bc465d92fd09de01f429585430b1612044fc93f10df61c2c42d93312e3629da9f8ccbb25fa01f429597350df60dfc385885b26621cdcb8d866b14f532ee37892fd057a0dfc65d52fda76614ac97e86fb0de21c2c42d93312e362a0297ec4ef27664fc4378852b06fe54ac97e8cd6a7e355fc378852b0df60dfca959547056e2fe29d9c4ef00fa4d2639d83169ba35d1464d49f98ae60f0c30589f89ab710eca8d4b87980e344c5c384ad1a0134ce5f8860d19ad339e1bd8ce699db14ac2b984dc99cf053c37e852b0ae64ee4699870a94df1bc4a95407d89de01f437393b119cd01f6277807d1ab629bc0b98dd12eb654aca668cd519da4bf624d86fb0ae60f0c26e92918ffe201499887eb27661cca537c4ef0a8a29bc373934919cf356c37897af19d929be0b98dd100fa356c27792910a8a29bca958cbb09f213d415e82b7268233cc5fb8ce7013258d2948cd5b09de01f40b98dd12a5632ec15482bd056e33cc97e8bf699771beca2084f92a8d29be1bf86fb0a8a29bc9488cbaa7031c0ca435341819e10ecaab52fd81320d2c31094ac99770dfc37d870b2a8e205415e944519754a4604c86212b0a1c2c40a885b288a5e0c0678cb094df0dfc37d80f70e16551c40a944514dd49f6134950ca4ab20548adc6fb27693d1630682bb27e13c7612794d09cd31bec9da88152889356e0b984ef1ab6151478e8cc91ba239a278ec6e70de24d2468b4e698e3251e443a88150df61c2c27c8bd29ab705cc67f84ef0df65d6c2058d169a67216c43387ab0f960c6417f839896870da417782f722c10f4e2e983d293f314d4a534871827a503a3f8d66d077659ea34cd71b03bb4bf4b9b407d80fa0774270d7af14fd077627781730d32077437d837f0fe221c409495ab1ab656ac270915b031e0da443d97770f9655fc1cb82b9184921c604a85452e7a5fcc0c08871028a58bca4a47f1812a151472884bd165e04a409d95ab2ebe27e43f84b2fa81e188443447f187d652520eec17309de1a6437d81dd1a664ed442d93312e3633520eec4ef02e61a6437d94cd081607746ad860b236633b23add5a70e550776afd875b027627ec4fc80c3270202e4bab87f105d20d2c0f781dd30091fc663c836f184a4a6c0e58611055640ec83986c320d91d6e1bf8ced031e46ccbbb8611184a1c9e1a594ee8d3359b409e83bb2eb65fcc438967a80fb05cc546817309de1a6468b86fb00fa215c7348cff0e4e04a4ad5472781865fcc0148cc919320db438c934080fb345c2b986fb2ec633fc2a28095097a01f234cc9c9138e59ea277c1731e8a1a64277875b081e1fc43938b2f27fe1bec1bf8b43057a577c1ce8b412f9a1f125a1c6fb16863c745a44b2f965a2cbc37d837f1e3b033c9da978310b51fc6bd787270fe2495458a86fb06fe3c7442d93b4a4ab2cbc59986fb06fe4ed415e927c8fe34ffc5874727af5e5d8c58a44ef881e1d6c39397af09de2c3c9ff86fb06fe2c64aef8b128e4f103c3ad84ef2f5e2c24587837f1e3a1f041ce82bd163113be3ad840f24aa103c3ad92912f5e14d41fa86fb06fe502427786e70fe21c2c43387cb28ba5e6457944ef8e7614ecb8593530e4e050427754098e2651e458988770fee53e29f1c6fb2a0d4a465849255a4aa0af430597a0a4ab5ebc58c4b098e7612cca65475b881e1bec3ad8b21019e12245848b2324aa15cc29583c32b9e53e2584c40f0eb62c8424480cf0df62c2492acb1d27fe2c9cba591f5870a2c32584c53b0eb603dc1fa94088eb7103c3ad973516391d6e207875b164e14d430591b316191d6e9ff873b09662c74a65849b16460f0c47f91f48d3305cc7a28699081e1d6c5849209af5e28525eac73b2c852c2693c840f16122f5459686fb06fe19ac39b887b0f96030cbd68aee97ab103c584860b0a6a1bec8d9938d25222c4a584c58d16862c24998971b16312c262c69279166614d43ff8b09169215cc5ea4b098fb6216c3e086fb0b1a49e459983df090614d4385870f0dce17fc308970b15ca0f04952840900d22c641bf818f06d251a41cb8b09055246a60f4823c9e3b1bec998978324aa1cda3adc40f0eb628541bb93e32e351d6e2078f1d096a46a493c875b161e2c54305849924111d6e0c7840f1e3a12d42c5850b24f246a43ad927923520734571475b965e13342b9875b08725c2278ec58d1632163493c8b3323522d241e18573039a5c6ca7088728d3305cc7a2840f142e49e42c68b1d164e182c24c8699164246a425a920916451a662c68b2724f22c741ef843b0932182c3358f1d0d31577e25095d1819e5d2aadac2732b4f192c22a552b8df65c6c5e9887509f254aa9e6d2a5279a0f5aaabc1ab29c6546a3f8c53529f21fc438554a789ba2014930927b10ba529aaa8c60d0e11551e93e870a8c8f191c224553f8912497aa8fc81529b948261e19208aa37122423154f9893610eca9f43238646) (q (ReplayFast.packedGroup 6 0x2fd442586710fc22fca719d7af1c654ece1fa849717e604fcaa6856f18312fde29a935b23662fda6e8c07d183531b603d83f518da18ac3088c2b200a1d0c2a1858b0af6030c03e93b31ba131b603d858d0c22508c061807d18da0aacbd0542386fe184429a935aa78354b43e44caf86d248fc9808caf0f894d6e37d92f70e1e152ca9752f78df64f02691c043253530ae61592f71a4615ec03e8adca5ef052403d8c9f8a6a5e3464f818926b5348e03d83f518561634315861106ae3f2264fc1490a6a1becbc6837f17ba216c3b7945f0aa21c3c97b94230efd30ae03d83f5193e1d0c31590050c161844615920115c9327e03d8c9f06ae0b6c7ce8d232f5e2b5a691c5350c220aac8d994cc993f0d5c3bd80d7818651843c1407b80f6035c2a18d2324f215ecba1837f00fa333c64f818f28d1348e06b807b0a86162c25a848124f216342bd80c300fa5d6c62f8d251a52302c8c38d23055614ac3885487812a1884b0f8545012a532cb0b80ab25ad505e3a18fd0a78f4cd491850d58a8a58227f6c52b0de24f1a06bc0d716635ebc3d8c07d19bd035e03d948701ae1ec4597c74306d23f823d8c377031e0254a0b80c91661035e0d180d70e861ec4538c39106fe3fb23d8c0d70f6214c4bf9957f02524c645fa8cef05721834bd040d78f622cbc53893471ca20254a0b80d701ba4c7c2cf81c32b4129c659787b12afe04ec7288545012a505c86a80d714e24c7c0e4859f2b4316c4ac2c6f71b811ec643887f12afe1ec44ba548780f65ebc66a8999132e1bec56a967b19a504fe29f813e80f701ec93c857b290e555e03e8b2aaa8f1bc4a9ac6fb285f50bcb8d548780f649e42bd807d290d547e3478fc6aa1f081cb54407b80f6541e03e8b3b00fa4bfc66f54e18a621f043e4935fa6624d2c9af54dd8a9651e27a2d78f254101eebd7807a966306a494787c1149101ee598920101ee1ec457e837f1e8a1d0c7e88fed06ae0c9c0ff80971f0a01ec7274f4585b602341ab8ad71f3a0aaca6647b18a620decac08f4506021ec2a66c0c315d5532e17495c8a967183415c869ca95b020c86ac16121a9529e021956aa90f4bfc6674b31a90e2d4c5985487a402030c5778b2b06de1bec1bf857126460e642ab9342a8270f7c2418408a81f15ec03e540980be07f20d2c7fb0f0a06929f9c07d1a154fc61088f72a5d3018497453b98292528466153b385560ae4637535fabca51e29a2c37b029e4f72915d22b03514c5e2ce8024a61b1dbc97b52fd894650e290cc12924310e6e3e5839a907720ecbcf979b14994bee176979b1f4d4b6e98681a6a46b120ca8752018a620dfc37d81492f1a35cc8dec81d26be2f72384c6110e11461e8c38d290c2230728c3c60d0c16302a734c0cf2cc93546abe8d512f1d1ec637e814f06321ec49a593071cd13d16bf2885b10ca4a3c9a58e69a6be48d2712c5312b41357637887089aa74fcc4334cb789f25372657c5032a6932867d78e4f041a3dca62ec4f92a3d29261bb923e92b7121453d4811831e0ddcb474559856e0e72277c485296505ce298958080fb05cc277807d0a86162c4ad85592cda04f49a983bb0bae31740c0814502ae068440881992afa2bb44c987b312f115664ad855900fa13bc2a18173198e510c68c86fb070a292467e8b878a6a2b8a524d2792e6a2a2caef8d0e92b71564277807d0a86162c24093b3149232dc4088b87096a5f6c4ad95ef1e8a334a4adcca112b632ba5c3c4ef00fa150c2ac8cb710224ecc5c34cb789de01f42a18a49196e59b409e957d07760684b9e975324ce070c7804cb789de01f4b9a92790a86162c2ac8a492766120437d8cb71aa6053caf78ce5240229f26a9ccaf14da0dfcae84cb78df632dc5598d5306fe053ca22918726824d1440a84f506021c2a689d66d18b204f401d817e949313bc03e854302ae2924bd893b30ab2344cba18b87970e372429a860b1aba38926e4d7af19a5344e277807d0a86055c52497b1276615642c583170c5a344c6738e691b913d164ad8ce49cd3150c2c580c32f36374608c8fa69b93339c6ae8a970a6a38926aec2bd2f41344e6138d350a6a46f2673c60b2ffd292627781572766156403e85430b16120493c97352afe5d446898a491552339c5594d13a76601f427797350a86162c0ab97510ab20dfc37d8b87057a577cbc38ce4970f5ebc67749f9870e37222acc17313f22e1c9d985591ba21becbe892fc8ab313bc03e973524f205cc9d989f9170e1bec29585431cd2344c37895ab276a0264094885d030249842ac8ced078235742ff91b319064b6c6624e699cd22992689c17309de01f49d989f90a56150c2c584810ab23d1468952db870e577a5c3c9f90a5613bc03e85430b1605cc5c384bb096a5d0c25f92db262e15625c3c6fb09de055c4fc852b00fa150c2c5831702e61cec97d84c508b256ac094818306962e1c97e9317a36618343058bfca5fb5d1c6604b878de22e1a97dc17300fa13bc18b85430b1627e439d852b09025cd4abf85591a263d145208adf14e93d1633586fb0a56577c1c28bef0de23d12689ccc515be30022acc6fb0ae613346898ccb276a10ec0c7855899cf10ec15c860d25f527e637889f89977569c39649f9997614ac277807d0a86162c2408ce728864bf44fc86fb06fe1c2c42d928f26621cccb8d85572826) (ReplayFast.packedGroup 6 0x5602a34c76f02e135ce9a59307264a1534a2f4bdd8a6605241c386ff295235cc2a68bdca8c3500c94780cf288b06ac0d4850128fd50e60a481aa9bdf14c46f75437a66a161238bc5310e2d50aeb6a82a4a8471bc4aa451bd9ae6052429886fb223e46f2a0bc5f30e094f3e30d93cea4fb00fc93e53fd8a62506a9f9c50f06894fa6415951ca79f18542da53b986f60e729d9c1492f254e661588104a6c712a42c2535f8a621bec1bf8932a6330dfc1cc52fda4ce15b291cca85092633ea8c3c4a509162a226dcc157069636e286ac59d0b5e1bda829c4d50ded40ce37897e49c67151491c4def8ade4e62676c1eb2ed532be310842c993f129403894a294ab033c52a48c18a62182c4a384a310424864a1c40eb81d6230262ad56119092f5e28e806692ab033c4aa850108cd21c61c48c5490d31e0494787f7103a58dc23142e785ce56f242ed5690d951c9e30a84308e2b0524a1547098de2556c981870889c74a14090413f85a62f5a06fc1f52ed501ee046807b01be04fc29a84e31a12150c2c6858b1a16120425a86fb1a0a0f7c33597a929ad04fe06f807b027e49e403e8cf88b1314540aa938289c7037c03e444b87da148a06fc07b0896037c2718c9528ca341a06fc44b0af604fc046807b09c626f44dd8d070b122ffcba187270a1604a409d81352e02120424580df1a091626298861126bd138e29885710af604fc24b807b0896246437d97b9198d112e2bd813f07ea5d6c046413f80f632bc03d813f08961624271869f992a341c7f68cc289c715c4046844b0b12138c03d86fb0a62327c24e97b90a6215fc4108815276a331a271c095097a1a7c1748b052996188443496e709c61b342ed829904791a7e2a283512822061428f975f008a10ba2c4c44b011a151404a853100f6055c0c081290b124c646834589811a55fc22580950d3e12f404680950a8a055c0c081292afe414c03d813b2ebe0fac37d95ab13865252225c08d00f6112c4dd87f0889701ec225808d0b1215c42988c9f093a15fc41088150fe24ec438a89788b13023486a809527d2162417494868b1321c4046444b811a55fc438413f80f6112c09f8c93029e1ecc660444b8df601ec67c8571011a022c62c8cfd0de24ed4712885d24c233b4660844b031e1c64989413f80f633e42b8808d027e33f42c48def1c65162603d86f10df615c471284850b1233ea09fc08d02ae04fa722c5310ade1bc49e795509bdf55fcba187271a0214fc09491872e0233f234fc07b193e14c42b8849d0afe208c429808d0a8a5044094970100f6300c306869f1bdd38ce2988bfd1a0233f48c386f10afe4c0caa84a71893a56a24a4c35f1f251546306943682b71274bdc412b89324e7c335843b07be1fd4a7d855110150236046807b02562c7c37d807d0ae2127429893b2825701ec0959279081e33e43058cc30a7246ca095c07b195e1a0c3a18da10a7205249dc849d12923ff441093511c66056ca0d936302524bf2046ce4500f629c464f8caf05d204ac58f93f3163a2c14a658621097a0234bb396e71646030c05f86cd0de200a41ed85db052640ca9f9c5710df601ec298849727675ee4586412b80f604ac719808d812e0ba405f80c30c424ea49548241011a0d4a719c14927725e949d9412b80f632bc0a482e927724d8c4a48497103a38cc7eb84b72942500c6629561223e48d4b2b8c8306e604aa9d9d4a1198d4d8ea508cc0a6ab15bc09886f12c252ebe0f4823882b714c4240858510424d4440a93a92afa14f40a4807b28b2506c09480c325424be401492a90dce1bcc208870b0df24b3c5d7815b2c512ebe0948353192a0bdc7e88651175e5a1a8c3c4a3093a33e2722ce4500f61a0c9aa857b24f201f467c91870a6a4d7e8d98cc2a6ab0d5c34194168d3f0abc34f4e4580f639142c69279164e301c9fe8d009c8b0d5c03d8fd10e863f0c06180bf00524a6c7b0825d05b63e72719c14900f632bc29893b90ae21bec7a44db384b23e32657c07d1a11327e42b8d0a94e301ec2bd858d27e524be2428ffc90873dcc1008f848e2b1b9cbf243fd896a210a06fcdb301bd035e37d95ea80f729c403e80d7125e0ff403d8c9f0c1614d438a8cdf0df6150c9c69743102a51146434c9f80fa327a538c0d7125e0ff40d1857b0e863f441a58a70993f3384a9586e70de24ec46a34b3183de019a497c3fd00f614d4061892f1662182c1bf97a126b60acc636c07d15e130ae1b78bf78e863f82598cb3d15f20dfc03e836f14df53841cc4949af7e01f24a3c4a30b0924ce385871790b64d7c43243fd8b1a2cc406b871701260ba403d853507ea068c499837f0722390c37d935b07fa100c2028fe32cfe2074bc1972d0192051409f948c92671c5c06b87270696024c174813b03d208fc11c861d2b7124be0a48c9e90974d54a0d854d26c51f86ae08fc28e2f1634a83837f240253841cc97af06de5332301c81b0f2d035e06b8c6d185601ec301807d2f5e2fca38ac18f06ee32ba301c6032cfe208441488150f961c5ca5287150dce0ddc9d886f117e91c5e5248bf88e2b20a43e5839d01865e6a301c4a3128e25245fc967b14de309a06bcc6d0c060d4406b4607aa2a3912301cc2b18da01ec0ab837f0b1a1a0c1fa8bf70c0e180c71993b32cfe207499886fb0e6e5c6ca3c892f12661c5c38a813f1026)))) (q (q (ReplayFast.packedGroup 6 0x5e36a278580af171bc4a0354278c1a509abbbc4950e215d862f28633258d5d0e0a79792ae57135417d562b921e503e03e89bca7270164ac353679a162ea4926c07d1a4148ce54382bb1a150abe41d8029055e301c15a8a40855f0ab41578a8ea27f28b403e8a86a27744ec89f86852279475e0ca890f1216499a307c60f153947360aa9268a2674e4c2b650c9838a071c150458982a216226d6c60d1b5941be29b95b0a09701c49264f158a865d0a65accb52466472434291ca996b47348e9869123ad2ad655a95af2266432255ad03b20de0954813483d9e2a20f465a4ab38616412a558c30123292a8682c830522c119ce339952283cf00ac0f392e1242d2a5ea019331280213fc398457d8df615f2545c03d2e4d29f624e858294db1d049d548e9871a23a251ac38d0751287655a9367146a29b453e8a9715162ac429892c9143a0d24651887926962a845e88ab295632ad455892c914392ac65588a972e3a2a2a9b3ca6d152e4cfc54547b78e320e0c3db4a6da6ce29b451a8a972eaa2a2a536ca6d281e29f2a96c2cb0761503eaf78ab4956715c4b158ab2a6cf29b450e814d14fa0bbc9b347b785de1edca1e4a97a81e2a5cbb08a7ca81f2a5c558857115413d0e27b952c88d70de41cc43f382ae36e4abf808505f6168c26a86e30a4615b423583f2952f2ad45508a97281e28d2554c0c92dd92a5e554972b152d2aa655a8f43156606549c48a6d2e6a2a84554837d2dda03240d8815902a6434ab95cab5271229b47a18ab30dfa4e3442d93312e3629f27a1cab527fe2a5c29a938914da1bf4a2197031542143c2a18aa9090648bc9388a1d07be10ec1b980c9029a118c3fa87f7101621dcb9540b38a863d0c05981b2aeeb150c2c55769ac062072bb0cab1156a5d6629893972e354d863e0936126864cc4494c4f712515d5e0af922eae970dbcba55709871e5c220eec1dd28795d561c6949aaea705540439264aea34764839825921e950eea1d974daa3a2072a1bc533286e0e62ba5c37f29ae515a936d26d2955203e2429631101e2072963d2c7104d5d167e18f03061a3f3ab5dc6332d755cf6226840107955cde31585cb293a1b7c31285ef0a7a1bdab99c24f0cc512ae343845d09555c5e287832d1e6141c618183071ee13d3e79c8fd306b20d847c64f3d9e7a4b0279cc35906be3e3a798d2cb03fa018c2914f1f88465c5a6e9cdd315193c5e7cf82011ef53c4e78997291e620c2c17e8f389e273c4c78b9071060e413278bc2ff061a4152789cf131e2e0c0478f4f31ae523cc41828f4eae530c3c184830322ed19563438654ae4305e40d04425884a18aa3cbc7970f425c660f28005037d583e079960eae2f173431457158a8216429cec537273947be07b807123dd1eb61c687acae231bfc0a7818f06da1c641779370ae1b0d24bda419b833606c2b84c15f2e0b03cc0db460789b20f0c30357038e7637da7e0c2f71e013d461c7949a9e77121cba54f0f9e1e0c0c7e04f219ea23cec79082ff20ad3cee18482fd1e753d468398f51060645e2b7ecea90806471ab7cc3e908655bde00f8011018d5bc62eb9500a42b1a343499214a4b3121c92c56ed890e5d32b6ac2f5268e04940c056c18cd6580ab47c5712b3d5a260e181c5069a08e2acfc5312b3d594e24f8bdf29ab594c08252ada9aa3d82121c243255a078a383c01f003a004ca3b457d8a62182c2be93030e0d02ce0c2818300aa00dc059531783864c5c96056878dbe0bdab3dc15317b559ce2dc85e5080a1a4430956658b7a091c1e587d10f2159567b182511f1958e627c8501081949ce15e927ea32b45ac9399194a5fb05fc0c2813b0a2a146c0aa92fcac6f36546cb856cac6b15e4b76533ba676572ab17d6152c3f4cccb8d56178c564a0c176913aac2b14c42c25603a8064cc423255fb86924f92af5c19517b206c2af3c03903b5554681c905f041240520dac195036953567ce820f1f914f4e37f831c8edb0b3c33a86ca82671db40994bdf8ae2127c2c1480f8ae2546227dc39300f5117e27d845f101d1196233846509fe53524aac0e32e5111a61a493d2834b124c4aa881d2aa206920d4c1ab0352140428185550aae11a45ef87389e87054c0db4f3d801a002417c85a303f93c5679e8f4306163c52aefc14d1eae0e62ae8c377031e14c4926945f27664a3c07f9466a4af0dfc92b543b831e1c64a1d8584a4af4cc49479256ab9f19ac6654955a8064a3c4aa41a58b0616142a481a4ab930dfcae0c49329c7518440e94e2a8db51b4b675091a1220d4aad1c5292b4556f60859758ab771514b9e4f498a663d22adcc1c52d810fde29b83f6a9bf14e4a6f5477817e51daa88c52b2b751f7624187dca6db12a4b814869870a063c06784932a224db443455a98cca1ce2ad0c4ff0e7156060378bf0aa3b063c998928f0e325be28f1c37f0cd6535a8efd1e323c21a148ef54e3819e124ca8e85850a9a152427a81a929c65f2a0d2c4f9034955462a68582834b033c0d28464aa5f1f2c1ce439b873620a292bc1a90356155c92b552b894a59faa8ec4930b06518440e55078cfe11fa9b2d3650b09535e94793310e6a1cdc2ab96f6a6c30dfc3e087c926c24cc49a594cdabca495aa65c5cf243952a60f6823ea94b56341fc872ca947293c0388c14a91b1cdc27f9716a90f1b9c42c547f8a66) (q (ReplayFast.packedGroup 6 0xa46378a5918d62dc415e866b02a6526c938828311930a6c7d5484faeea12044278c6f14b22314635484faeea12042bd807d190215ec4278c77118b0dfc069488f94b201f4530488bae6a222c6278b6b188e054ca4d927106e62aa2445c57b00525cd442785430b161204b9a802911162dec63b83790e32054c33592710e6a0324ba4488b8052150c2c584812e6a1becb8d837910ea21dc40a87af10a6222c5b9866b24b2509c28087832afe56545b4488b8df6054cbe6927101923cec8ad8c72909f29645298a6114b601f41bc96ed144e03243afc15324e11b6601481a90db24ffc6268c7b035706acb8d46d9835203342bd9295097231bc03e97cd307d1196b9c920710e506a6066895d12be610c06a8b6e81a719ac23280cf035103360668c5f019a31a40698c6715de510c29d97a518c51a767ab839c81a703340698c5e8357495443a40d3819a5ff40148c6901a6295c15e97871885034e0668c690af601f45b780cd15de5f5c61a40cdaffa51640698541005249e4b9a8af314260af42c58481118a2324578857b15f601f437d866b157e1d7c43a8877102a1ebc3fb88532be6500434e972f29660324066850109ea0f84302864d24e206d40af837315d25f949e992b90631034ea2c85412ffa00a42bd92792e6a162c24080d3057a06ac6389787188906ae014848101a60af40d58c772f0e311a0d5c029090206ac069431d850e0a140da41ab83560c7437d86ff109d06ae0a480cf06fe11940d5431d8db21f0433582bd0ebe21dc3fb95f301920c741ce484f96f64df461f431d86e60de418e475f8e621cdc38c837d18624df45b546d98cd6500c99891e32c062a5ca0080c90e3213fc39b8373063b06d45b540d394b2296c530807d0df619ac51380d32662580c39b80c906e606d2069c6fb0876216c3f2884f2bb648dc37380d30a961c4c65d40d38c0a1804014866b2966289c37d843b111e222ca6094fb10ea21dc28083e30f5e1fdcaf980c924e206d40af837314a20c7418c86d901a65e243c881e481a719ac21d96ad0f221e54409875f01a618da970d2e1048d5166bfe93ff15f231bca2c937d16f2103c640545980522be493c8c6f0a8215d44c5814d19020d4c6c497a518f655f4a2c94d110ea1c4c99757fdb08e5ff2c24c38d0369611e2a0938eb08b15ec578807d15f55ff65778c6930862dbc99f8c35986a5ff462158438af631a403e8c5ea3f70f7c8fd54b5819e123c1ef8149296a4e72acdd59b26d561065bc8b7b0c162dbac1fcb7927fe2dba9d3c1c5038608ea203c5290786120c1ef8406a15b3ec49d38fc2867f168c38182fb067d427e856820f213d513603a944c8fbb0f0c3ee583d9eb2083c7c0583b841a3d62c1cc4d709a215948695837806e050ac1ac04507a960ce0bc84e90865418e1c386ff029a1c641779062b0633d74c17c2fd1f3560b6299982b829a50529e4c38d279160a637f9481829e520418c55eb832a57ac01e81a09d630f0c75881170145609e1e18eb098a3127c628580f834215ac0cb980eb04b1d543865813ac8604b2831c18f20c54dc61ef880ca0c7418c9b8529db0264a743259816b0431734a80529db0424a7412d824f10923f52b4dc523065e2b82949c5e50c265a6c94958238a7e4d32b4ec20b2d39608694e825504b6604c32598171f3e60840ff82290456085c7208fd91ef65a762f28403005a1704b3282470ca25a72c10c64b30260754c0b581f849e4a6a94ed813049e3d6c7c58f8d007e098494e8f86a5ab00c496a581d849e2122c0dc03925353c8e1278f22b033015c0bb809aad3f08142f2804f2d3d4aae12792aab02f3d6c7b6825b1ec560562ba8742b0236044c09c2631b6560467ca82571fb54bbe35c92eeb01708cc0bc8356b00f00ec4ab579bb00e5956c05979b04a65952c06c3f50139602ec038f871eb6602612e8f8cb00f56fcc02d801300a3e541298fdab00b098412a8f8cb0071b8c17d58019f0e3ea412d8f9eac7358e49ce4f57829a3d5abffc0db28e15fe60a69458afef143c64d57f586fe535aa22cc5907a911963c2887b0f021fdc067866b08c91fce3f9877d288931062e383cd188206eabf9c37f29ae4faabedc4f702e15f6601a809ca9d753acad155f18e7a57c2bebc0e129215f46038848f02015da638c8734a9bb5da4aad45538a62122c2a9968d28061fdc40e887729ba15fa2a9c5310df6154c2a48df8af9f054c64d57cd832a4ca2bd9c57926fa134a06ad7750a860354a21815324e21314a7b80e9263e572a711c6890d26388abd6c15301e649c2bd0c08328e153ae3ff940324694fe69fc8168a9d3027472354418e7e163a083c2b7020d4f1e24781d6a51b53aca744cbf87ea0f0c24d95151fdd326e0709270991f054c9388283293511ae9e3836908d5262e6478cbf13165ebc64d4cab82925102321c64308912e2e9a8928c931b0dcc86047698ed21f224c5c98b19562e2a4c5c38d1316263454595ca99575e8465557a995da0612bd0d7a10af60e4c42b8cbeaf4301f465f40b382a602ca20cc52308320612b8cc1c9038a0cea413c5e70c6a5c622c9c78f0f364a4c2c98826a3f70dfc0a493409d873b0c909840323f543ee37d87369cfb43ec2018e7caf3f1becacf579b9f0e3e7c12b8f5caf2b1becbc5526581324992bc9d4ff051e57f2a7bc15529ed) (ReplayFast.packedGroup 6 0x4f5c43a88150a56154426687af10ee21cc38c814d292e597c9e9831910161bb4374860100a607943c8879510265e241f284410cd218dc1b29312987338e471e835f1c8130de1ef83c30876504ca19846297b71c64a3c93332c79295e29593c2931b06f42f388308d3b396410390168637149c6fc419d8af20384b488bdb05ae0c6c2b2819d0a1e148479885a10bee0934151431b81c25a4416b829d054a0674322412b82564074014412b931a1a7409597cf2fae30dc38c8a570ae2127461c831b15d130e6aba85310a662bea61bcc4518622bac24e86ff12bd2bce3358a9694af2bc44468c3682570334625812b2f9e2bda095c88d025525c6248866b29b925be29983990f821f143e4933126a24d2ca66816c8d3b1a744b78a57019a1bfc1c1943d10ea1ebc57997cf12e12bceac58af318725f3c5784af3af9e2bca61cc571287a21e49a584850b05295e0668c4b188a311cbe78aeb131a121437f901d12be00a24b7c69d01b6222c0718159036a0dcc4b7895312a251c24b8cc5f15ed25be445815902a6036c44688cb118e51c2446d58928791a7606697d7187a253c4a6898b186e30c4be78ae90d3a30e425b82db29051a76242901d218200a41b9831b86d250da095d7d718790336095869d0636163406686ff111a32044b7897101b631bc205947718f5223637f80cd12aa163452f873f0052295c1be888c94af43041b98a5694bf5fdc98e4a578a6a4e34305885b25ee500c998871914b2311a446cc8118ee542463847c78c164bda18dc31b02561a743e38575019a295c2a1815309a6223406683f514be25cc06a4a5f8e7e00a40a9927106fa03341fa873b14be25bc06a4a5f819a14d415e860b2eee4bdc38c80f3188d22361fa888d01a9295e39f8029019a1cec52b8afb15f214d41be860b25ee1c645754a57805214dc52b8a6114be0df430592f70e32294a3e3c31b0f8e04aa61fd633271d2e2e0a683fc94af295c37f814d273a20ec3b7974f1899295e57d8c81029a0af41be83fc94a30df40a6939d2e5a1dba3e3d643286231b234dc7c70d351a7618d869d005230fcbd78c308d3b0c6c39f971d18d50ff60388537171605c21f9c2bd06fa06a60d493ea87570df434e412b863603341f9858d07562dec5b48b790a6a1bf45b8812b0e7e00a41fe938d157e294442d412b819a0c5c2c78abf096a05340958b728757319c06683f518e20eac014873f2c8643ec63e43ab98e2033452b8afb0a6e30fc0a7858d19020deca6795090f821dbc63b839d02e212d407282a9075531aeb218c6c94af16346408c3f14ae0332633c58d019a15ec29a807b0e7e5c74ace964318d6053c37e8c6715f22bcc0958af098cf1bf4a318fd1025a1e0a52bd71d0a8600a42c58c7106fe12d4a848c7687fb053437e938d10b64cc4a01853506fa31a452c972d0cca2dcc1ee83fc94a34cc4a01858d16f22dec06685430b16296425a8b7287e70c6c52b8543288603341f98a61144e294437d8c6714bd0fce2bd83f316d230fc635c07d186d0fce2a194432e3a00a406683f507e62dec5bc98410a6a0df493943f38a86510cb8e8029019a0fccaa18c4e87e715ec1f986fd057a4e3493b93b894af0c6c52b9845157d295e63580cd07ea14dc0388a5716f62da40a692d9297e1bf43ac98410e765c0c6cf937116e5295e70c8c6b019a295c4c59379187d295e0a494cf14ad31b68488fd094b30f7c246866b2c36530241dc0710c16129c9c6886310ca49ec97996388b770af4bc3431b863620ec57d831b0b7620ec2bd8c6c907715ec2dd831b1c320fcc066883b0e7e477403e807b26f229628eec83b0e7e00a465d85ba907703341fa85bb029215ecb21883b18fa31c487dc3c32a2a3fca70cc0cd07ea068c39d858d18d601c4a578e4e99774bfc627483b80fa528462245bb86364df40668abf0a6e16ec29d8b7510761634b818c6b16e62dc4447c0710fbb15cc3ee483ba6fa16ec29d8b7516f603341fa98410df60334a9b8b708b774df45bd86fb019a4e3ca2180290b762de218dd71d0a8600a49be80cd28860c6c5bd8b790df616ee9c6885b26625c6c5b5431b8a86510cb8e831b0b7603341fa92832eea0c5c316802902ae150c0c2888f00fe0bb441d91228b7703341fa854328864a0cb8e802906fe055c65d81810b7601ec29a883b24fd16ee06683f525065dd418b862d005232042dd92fa997703341fa92832eea0c5c316848102ae150c2ba8129027a04ec0bc929b1c3201ecc1a8cba9c331e0c01482ed10765974b0b4cbb98fa31c41e1802f1c3247741ee832b0a45223e06683f52506055c2a193e50306061409480692b0e01ec6408c7d2bb231c218dc54302ae0d2c0c28183026a07a478a97750aea503418d86f90276150ca2197752e3a01a4014837f090215d42bd94d10e261ccc43b8767111e042415e83f3990201f4637431b82ae0d2c0c18135030a0c6c1f94c6b8af6223c5134c698df65fec87d4c67a99e4da23a5c14d0dfa597c3a592d898bf053491d4c358de21bf4a884aef86925492554d7f52655296e2a187412639295e3b7939c92bf05342998585286e231640e88210f564d4418c82ff2b61222e0719270909f5474a2b46d9892a23120d4d331280619ac24a948c819b03340d4971d00525cd493c93ff109e257c44586d91901222e93c888a92bf))) (q (ReplayFast.packedGroup 6 0x121cbbf445f891a4e1a204c6ed0776276450683df0a6a5c6c37d887510ee21e440a87f713d610ec241846301924e24938898b028a5f943ec86e7099a5c2c4ff41ad8af604bc0d68923141a01f44f541ad811a1bb40d6836593c2268443b87f7273e27b20d6c6ed035a244c2469597122906b65c3857b081104be046812f035a163439d86ed08be0c5c1ef857b110a2384477848f08765c6c03e887711861fdc98e84630a1e0d9222fc6ed08be5ebc2a7c3df13da22fc493848318d5117e29b86ed26fa4c742c796430a1e120493880c908be27b445f89411401117e29b83df080e118c2a7843b0f0106b60d6808c881301f44e941adaf5e2782097c08d0dda04bc4f089d70a625c6c43c934b10c2274a097c12f035a1bb42978861103a500cb2b80c9266215c4046840908be50f44c8445faa9a524449344098a5e587c43041ad8dda04bc0d6808c876743d489b825523b10d8e0648552835b122cb1789ec825f27a450486ed07be02341dd8483025e22cc26181ad06c60ecc201840901f20b548a2440991661bb421d8a092a36101e3fb88772e350ece3768a090986120c4598011003253a4241843b07be101cbe583b3123d101e29a83bb0fea1f7c20483c32cda27ea1d9c153090610ec1ef846306cb03249384363890614d41ef8363081a5d3c3ed436391660eec03888e72cda27ec2b986f1080d06b64598a09002216942ce80190c52251404f861100e63ada097ca0900fa247c64d8a09028a057c3d989888243026c217408d86c60484451808d13a21bb40d689c9092604bc22f881d26624f5c1b9949a825f1bec38c85311146124c49e887f07760ecc00883bd0032236404d806f2c2a20744109331102a1f7c9a887310e161c3c9fb972302d219bc33685ff0c1226e427e814b028e10cc29e89bd138a203c374812f032616520d6c1211146023449e89d1077616942ce81ad27fe510c4dc86290e7614ec3088dcf23f10d8e09088a313a21bb49f1890e824327441b189c9024215d41b281530a865f5c26943658dda27441b189c9011a24f400885ab0b4a167400c88d90b1a2734b8386250d02183433589b9014201d475e436393a21bb41b2812118ce0d8a1b2c48513790d8e4e886fb0e3214c46fc838314cd048603d890e811b274437683631146023446c812113920d941dd8b051372122c03d890f08be2074998943d14cf5f5c4bd445f8776556cb3689c486cb1bb41b188a3011a23641b281210b5627444e689c90a62024c1dd85a50d02117c33586231d8626e21b2c743024327442ba85431e2a01ec487815309a502361b188a30dda02344e681210b1a2722090c9cd137a15c44e8853907762c144dc848b13a216ac00f80c3049a1bec090408d93a202344bd814d0dfa0d94341853902ca0d8c45186ed08be188c4dc83df16020d4c6fe408d86c6228c4e8937d121e05940464549ae3e5634b85445f8dda1a0cb8389c90922274438c866b298221e49a5963113790d9634183631146274437683bb077a17fc30589b92e0e025c4e48433092214f41b2436386c606b21b2d3a1138906b637689cd092a274438c866b298221e49a581ad2c2a27220d6c9cd0dda27443358719298221dc3fb8879260e125422f850106ca063c1c280cf03590d9637689d10022006448791d72c6a4df44bd83651379117ea0089bc86cb0e0c37d849510fe0eec1d995972dda26e4064959303621c7c0a9970b11b20d944e2436393a21bb41b18c6d137214d4247845f0cbe510c39d89bd0e5e14ec37389c51b9e54e222fc0f72ded0d8e4e886fb0e320eec2d5801f1392124c2988c6f06c6093422f89b907be04842a4856f29f62714332966d05aa2364b1097ab12f6243c1c78a6688bf14c424986fb0e325bbc46c89bd244a15c442a881d1bf225ec54b837303d2199416a829e86c714c424986fb0e3221fc1d985af0046093c32f89bd087615c44308df92f72207440f83730706243ca018a9712f658d40af871f036e0324231968d08be26e41b1835d0c420bec8bb917522e61bac4154c6f89261c642d78023137a10ec2b888611bf25ee440e881f06e60e0c4879403152e25ec0af81b70192118c22f836306ba0bec8bc41218e3237e40908373070620744bd933105aa07a4a24873098db0eec1de8541097232ba635c18f02925e72633c571137931162939262986f3f4c79c8fb49383033c38c849513812ace99f958b131127de24285711bf127c68ca8ab3154127560088023003e00644c588952e7e1254a714983871a52623c0c98513051df621d818f18a61df43c093130fee27fc9cf89d493df01c471849c18f0a21ec3c087f70cd60e14ad0846693430de44b24985829a54c4a1e49658e3219ac39a494180e230da376c6ed13822684bd789f6922f150c446c1532f651bb64d0894113de22344c283bb0dda27dc37d933f2f56245a4a0c0230b5e0bec4d089f7002216942ce801909b21bc486a89f1130a0bbc8b5812d128207f496090a920aa08040e59119059625924f8c0230b5e0bec4d084d921aa0044011859d13e204b41a492c102863c4a4f8c4d921aa27dc378933f188a245c39f96bf13e13116b7a872e846308c4af348e3b022605a446c3bb07062234376d66d11c519a62b1855d0a4518de9b9934d077616d22a8c81b0f411106116956a87cb10e4332847a86cb) (q (ReplayFast.packedGroup 6 0xfceab0873f13510e2e1b180a100f602344ca836301421bb444e838b2b9226a21c5c57b01af01f44ce409d813a0d8c050807b07e502761f980d7011a02744d486ed0716266425e892f13390e2e050808d013a26a41b186ed071623541dd8ff3133a0f0cb3689a4871726740a483df0a6221844108d9f0df6202a04ec0d727a2035c536836303460234376801f003203d4b8e8999113a033c008801911aa02744f740d7814202341c5808d136202843769593135214c41f9899d10c2207499882d7075e0dcc06b438b871626c21f9c36303460234376801f003203d444e80cf1db50e2e4cc862310490d8e050848b011a2354278899507160d8c4d496350e2614e437683bb077a13fc287814502be510c4bb96f313620df499781290cd64bdc43a8c690bfe4d441f9899889ff0e2c04683631352028424588d52c6a1c4c917837328f221d440a83bb0a721bec38586e72e16456c4d244f1871602341b18c3f1351122e1c58363011a245c4d4445f8fea21d452c436387160284298808d0dda0eec1de845f11aa0d8c27f80690a9e1604410848b0dce1ba44d2853d086613c42ff92188dd3023446a93550141122e0508531011a153c2c08821102a15e41de97e5246e25dc37c815f259e122a27fc4ff0a9f15c44ce44ff8a620eecbc6812925f2122e9aa89a486c723544cc848b2cfe20849a88815103a14c41dd84ff12ee057c917927106e60d8a27fd2d92cbe1d2c2018d9088bf02341c580a10dda054ca4d927106e6032422f85531331117e1c5854511190e2e046890681a7125406942bf890a15c427b84ff0afe4a14a0041af8ae210ecb3e8a970e62207427b857e820f01bc08340a1936a023604680a1035e283415f89270a9e28241c588bf0dd2117c47746e9a4522074998943d267e26421c5c6ed014206bc506854f1412124404682bf124e19ac37488ef0a66161440e93312c0650f4064838b13211ba6050808d057e59ec493454f8dda02840d78a0d011a19ac2d585a50d021cfc9c7854113c2590c50083bb1fe20f0c4f642bf814206bc04686ed057e2824496971d0e7e564c47787190efa27b215fc0a1031e1c641c2933d0ae227b20d7c0a10dda023415f854f11de06bc504853318a64a3c40e886113d9153e1dd971d141259b4b898a01117e15bc2938868857f028415f8926835f023405086ed0e8206bc9ca93ab0a9e27822cac71929b5134e1c18df8835b0a6c08d40a18dd2165426980a1011a1cf403e89e9002200640d69395013a274c470941d11551ba62ca84d3014202343768531031e4b2439e8d9f1fc216ac00f86e9049a232c7cc825305b23eba374d5f10e26203c47045958dd2134c05086ed0ef21654248974d2c291de696488ea8dd3134c046892d0046435439f87290ad6434a269d7130dd20eecb3680a103460234376801f003203d43bc971d09a6033c1a48ece8ef35c74aa181a3112a1de44ea89888ef3033c2d7802305f6377c1ac8ed08dd3023452d83bb2cda02840c786ed070a5c4c2698d7f070a1c6452d83bb2cda063c4fd89e9019e10ec24493130fe5134e4598121ad962872050c08d0dda0284269812114b6247c3bc873d0dd11de624289148dd30eecb36891b14b6247c2b7852b0e321bec4f98df88243134c46185390142023437687190df61ba4090858d0eee245448f837313ed048639e86fb118614e400885af0046007c2ce80191112048448f84930b0a20744109331102a50f4b9f887105f64b0484a870a8243222439e88c3077616942ce8121125a23942c7891312362454c09807111ee18a43088eb08dd30b6404644d3857e0282246d0ed219e097481642bf811a1cf447441af811a1d04b19931c814302340d78c3f124602340d7873f2b26188c050981323d5028639f95931226182cb8e88c30022006447b80a126ad06be37681af123e248c29887190cd6530443c934b10c224520d7c45f011a4cfc3748355011a4cfc2bc848d09a60afc1d481af30910afe04682bf267e15e424684d30b4a1ba400c801103fa16ac3408781035e1de23c0d84901191ba604686e9091a58d41dd934d0e3e0b44b1d46e980460654869448dac66023222fd75501190fcea72816e825f0af41ce408d825e5ebc04641ada4f204820d4c53d269904861dd8011077a00642a08c6d09720482097c1a914121bb4097848513d904be04681a914121bb409783f311de06b45009231103a4a3c05289272662500c2b785270e320de46fc932f09fe26440af838f036e0324231843b13d90fce0d68a01141215bc29383f3141a5bbc728894b117e0adc249857f1052117c408892688bf526c1b9952e87e70fcc50441a9811a04bc9ff9707117e1bb450682bd06f206a20d6c1ad14120eecb85853d27fe5c1c50688bf06d20af4204892706ee063c7344409a63a1c7cb1a41ad877659b447781ad02520da41b2c37912dd06b61dd92f8825f0234376812f035a117c2048a0913c214bc1b289468813023409781ad091a04bc31181ad1cde1022304c91f0b2b01f44f4448d8dda117c29884912c3e161222fc9d9141a2814245962e881316ac2d28a050dda1a043a1866b24250fce248955b06cb207499889a0835b04bc04681ad08120fcc1b286ec87e71024376845f26fa0de43358c6912fe0fcc453445f81860334159971b0cd621dc429845f13a6) (ReplayFast.packedGroup 6 0x12f425b9501075e0dcc4cd8403009a20da4cdd12d04ae433241bcc11181a2b6c6058be7087615c40a684550fca1eac9e9477785d63ac439e81ad00660b1c4b58749005643440f985bf156a196c34180f70da220dc0268e19052e1dda41bc3f5080a100ca809144809b01342f2883692d71cf475882eb21a207cc55a865b0d06045c08583af0da20a5c70c8f870b7e095c77686a125260fd41ff9501225907ce1758205042238640f987499d0e095c73a42c785d61e0c163874922ae081410890a703e63a3a3a4c2eb041e08341008ebf03e6430a163c2eb211e412410982091cca407c0f9c117075e0a5c368403385d61cf40d68eb1269e0e4c34180f703fe4f140968e6f05ee375409c81f31c1613a4019903520e6412482b82c706be1d22019c96b05fa44dc8ea8033238d25ae88d9185230200ce2df803283e74d3c39e93c5025a39bc17b87770e0e590c1758eb10d062ad4868865b03e608f475c8117012e042ca80896b2bc232841b6825713361232650c5bf0d42266c7168ca104a244b477683ff2d3d328686d90eb05de0ffc4be41f3838a3284a2381f328ed3ae617590d103fe0e4c34180f7047a39a408b8097021625acaf08eb920763b8475ec2c52d453ae61b6895d1337269c4cb84971335375639e980e9b7b142c28685fc99430ef41df808d096e571a4b5c3bf1b7906b639e82eb035a3ae41d849618cea0a7a0d6c1ad27952576246825320811a868768251225d06b61758eb10e7a06b4173d43505ce469489b42e7a312094c82441ad9baa06b435086570e7a4d3c17582e70f06210c1128ca085cf033423b873d2ad204b417386171cde16d40e4895c88ef0ef41df847701192576b27895d12d6258424b9182835b37549a782eb0e7a1b3c1aa8237035a1dda6eaceb105d61cf435b811707623ae475e8dd5156b2ad47618ecb04a609848184ecba08a096c8104ec3956a56bc1318ee89d7b0bac39e83b1021e1aac758822305413ae611792a29d6f4bb48d8872a9d63030c39e8d27a5da349c3954bdb815e0932583cbdb160d39be38d86f30e5139a6808901304a6405a70cce191c5b426412890a09c33097412b90969b7b0ef46de808c9bfb1c5caa446758cf6023433a4ddf8ace5a04a2a4dd599421e0a6e7c5a30e065e42421c8431f5d36f625b84789b4b53fc21b4d918a7e34a2035c15700d51f5e3eb83430246544a6bfc4990786114a694c8492b364d32693c0af236133b6a4f824c8f0310ec3c04caf9ef23f241028f60993f38d41028e36993701c45ad4c81895255749144c7d895253549144c7b8a1e4c7263bd643062e050a634cc6f18d231ac4238c6c98d331a4637cfc31f6242b417f83011e06529c7e74c6d9f863d841848f0298d73f0c7e7830b1ec129366358a4d093a2912635c4a9093e3072634cc372e8a4a7c006956a986f010c19c859b2581280661b8f4f14020d6c7c44ae5afc22b92633c6ff0efe1ebc62f4c51a246083482f4c45861a5f92620c54b2cdd30fe2409614811f0d34047817e970f1a1c3478fa8969b063c1bb934307312c060af838f2a152ac6b8592e729e92ab629b87df26a252c2536ca6d01fa03fc7164a6d9c7603ec7654a6788e6131252dc5bf0422485a52cc5972dbd0ca6194852294ab12447fe4807abae201c293852d169d281641e833910a528067a78fb293f346fc4fc917893f707140e3829e806700cc95e49f986c243d24f8c9f11cd527debfc882093e718ac8c8446982ae11a24f8d0b30422405a4f7c15f01c206e24f6c4d72e5502ce1c780b293d71c641bc839926463d0c3e4462d885218b24f4c2092d45141e11d84ff0f050f4e26885110a0e55041e9803b0869276611781da93af00ecaa049d58b7e08142f2861293a70fd405149c587ea132a4d8c179306d230e20188c292ff1aec265496f92de36f412d8da492df098c12b8dd492af141cb3544ab81f61134255494b8bce5ac4301c6030ce1251e25284a91a512516268856c92830ca41958668927b24f4250849d153124f654984a91a4d24d624d97e290a7214c550919490a72ac44f847fd8b961bda255c85308021f4c3fe84aa925f1c0496e491788063ae248ac4030799244e2dc85e11072531430948eb8d6657da474c37f26c123862909716918700b4b3248b387025c42453c37728752256298935a911b14dc64f45c78066171a444c5392b6122162b88c5090ff0214676486980663102429c5c12e79212e2b88c448f4b135c3d2482584aa5aea339c4430ce520462e292d4888300e4220480f84da4dba323c2712c8902de05b86468f735c643dc480b892a29523f9c5332b651f6e29f97b08f6714cc42547a58a2a50323c0c57324b51df62959032827f14cca0d4081810204fa3bcc37f13f11d2e117956a8b8f171cb0081ba8ddb001400196e1242d1ba602096e72c16255a311c5c3242d13fe31184ff2aa1188e84f901489ff0804102912289e31214556448bac7e287c5a684a116750fce2e19696871759c41c586890d1a3ffa1c5cfa90d0a3e9a1b1c2c10f4a078a0d2c1950086070cafe857903665264287814320365c9a050d00d1ffa1a1c805409d8b364fba046c0a1011a1bec1c5809d06c61bb42d585a507e625dc39f873d135226c43408531092219ac2c281a5103a2274998960307120b5ca6d80c90a960a940f4964b1269)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48cc5ff511996a633da87dd0fb22320de45c8904b145544665fe8ac4a1f70dfc5fe91f4a1eb43d45d48379173543d61bf8385199543561bf83851985433e59d8acf00fa2d3a866d6d11741165638c919b10e61652861c24f0e5a46c455a50c1a53a3f6a021d81b2536010c0bf50adab5a3f0a60cc66b18312ff65fe8a4100ea2a125fec07100de2ff2232c48708c942a6ae78cc4a14f0e9c7f04fff895e3ffc659509f87460e9488e509784320a8284ac24f04a2552c7b1509189a23d04bb9852293c719ac4f150738cb21984aa296f8a0bf1becab8860d0eb2219caed496183da25826a9cd530e153c565c08f1516b5415e37d853907560df4bfc95b110ea1d6439b88670d1a576a82ac37d2bbd2ac629d934d15624a942e6823ca09701c40398ad6835f12140d749138d0a244a824c5e70ce1079e10181e6a08f11dcb084adb8b2e566248ac73d15b512ae01684aa91d716f448a4113822623aa822c68b2d91238628a88e0a083082cb3945af925a46ba1dec3bd0b5d296e0158a5a93df0e3c4f7503380820f12339c4af0ce532fe26c8cbe8833151420c460787ea181a818c3f523dd40760bd98328b13146c2c4501b8b7e5a7a80ac1c72f25404e098978aa01b4b5c21a4fff8a3a1c04a64494b88ba252a7f8c60d2eed152642485489d63075ca0f97d0889715dc381844a89c7138c0ebc43b03ad16be2ce85af1d61279615e884e877f0ef41df89e49f6b0ddc96d4f8782924c020ebc48303ad20de1be88369e9f028c7544f43a66e2f7a798c4851e6257d279cd3230732140c27b93fa9e634a142c14f03838a071c14e4ee9811a581a765c56b2d4d3b0e1bc837f1739213e1bf884e9d730df41bc8c8c9d6319d41df9567011939d615495768beb17d493745eb8bd60a82739c15500fe0612728cb9107862e4a716cc65246137561ef8483280935261e18bb2805f0f7c241802e8cbb0b7c32e4d478ba610c226dcf051faa136c7ef48119faa3c144088fde9a8b3dd47d3820b1c7534fe0ed82729a4b1e4c1394d078252521a66ed44b2b61197632e861d0da51da63b48104994f123c6874ca19ce60402232c71908c9306624395f297a71834b9185032bb52f460aa8184976f11ec2634b39a6a260aa4cdc53113352bbea8e881d26c613e427b8bd287370e6cac14ae38df6592a56dc2e3075d2946186954893cb11fc04649e38922580a4aec37d0a660e64528932090db14cc9978837029a21d443c9351269605c407f8584816725740598bb713ca278c297d5cb071a2a2a059cadb10da329c1a48cdd016635142978a1d1a9214c4a8e881d26c62f446a3452f95b621b46538cdd0166351401984691a8e34942978ae31a912b6e66e83850166351459c91bd1a9129462a593c093374d8c4b5d335025d02ce6a480b3176e25ac59c81492942337222fc6fb107502ce6a4896b167214e437d845f1a8e163439d93ff143a3494038899b1a0e02cc65394bf06fa29442ff8b8b07be0aa4ab28d3e933725ac22f8d470b1a4cfc9c7850f21225fc4af5445f8df6266c22f8a1c93371bec4b58b39107634942a0938f1a0e02cc15e83ab194d25aeb8e895d92ba341a22fc95524f234fc692961908bd0e6e15e839a92cb0af49fa495d9a925ebc66e486daa863372059c0b3167235244368a1d16a65f5c5db486da7122edc43682bd1a8e4ffc0598d251a922ce48258cdc90db35246558b3901670e4c0598bb70a86510c6a38d4906fe257450e82bd0db234fcb9a8d250a6a182c93f40b393ca278c4368cdd1a0e0da4059834b1a9230642a1944327b6351a059c9e313ca02ca436c54315de21b401b968a92bb01ec6a44837a8b64cba2cac38512c911962ca843b08c9076e01f81da896f07240e18f12858f14ccbc642c58ae227aa0d6c373053900ce41b873d006612dc16393cb069a06b432d86290cbe59141628e0a906f00cc25b82c727960d340d6865b0c52168c1a482f6858b196c16247778dfa567a350cf11061a411a246c53f02f249b2175c48d0eee095c35042c7896e4bb439e82eb00664f2c25b865f069a591417382c68eef257483547498db61c1225bc0330e7a4f2c397834d0f260bac39e84b70d9600cc1d793cb05220d3455a95ed058d12de39e872f00664f2c1a681ad2ad218a4162d75b2b3107ce1a694ee835b00cc04a84bd0a8a11a4728873d018602fcb6a804d033a167c2d881ad224204f437b8e0a835b00cc39e8469018612f405f804d0a8a0254b6a975f027a3c820cec0bf012a1514a4a87f12f7900ce061873d006600fc026d12926d61cba019c033009a0bac7ae4033809a06b41758eb10e7a00cc16390d107261a0c07b8777033a045c08583af0da23b7414b8e6904123af20cec77705d63ac439e81ad00660b1c868804d07261a0c07b8e53058a06b41758eb10e7a4d3c01982c721a21ddc0268e5304262ad432d87491cd24b2c25b86d10dd20a5c218819d03e640a225bc64b269e0bac39e8481097e12f425b83af06e620da3bbc73d035a00cc163804d04a63d8a0f9c1f317cd0b1610982c5048d1d261fa95010e92094c83483ff080641ac08b8e588e9340ac1ff8403091a045c729404d835a3ac439e8033058e0134128980883e70e1c5ad404d835a0bac758873d269e00cc16390d10b7e2ad432d864b0d0603dc0f9896b0e9200ac3bb8481097e) (ReplayFast.packedGroup 6 0x4f6a9f1c85718394f6e2b8849f27454f4e42b8b3c98bb317441053d1841238da9c6d2dd041e0834724516fa71a4012181d067060645ba9e5ca2900fa29a29aecc4517c30534444935d17c13d060318f40a78b0be442953258a66052496293249a67184469953c38b0220749e1951d299e32429e1cb9d26f22e329e0d57315f54efe2548bbaa77303c491c509fa13e465a91cc3ef10fd461e8c39238a7431bdc78951d1895247429cfc73d2fd536961c68da4a62f00e498b44198c560274b2084188c1f5e9c307514d8d0a4532917cd2705cd320603782bb190147ae43a95a8a253128c305959ea14f429c7cf4ef1950650f45394af3890e2bca3b0c4890ec134be89492ae93d3081c7784417841227a2110c221082d0ba617491ea93ab09444ea486d86fa21b22c9c2030b25066e0cd8d2e927b03dc49e4e9f89ae3a7a8eec5b9245d2cc60b08b30a063042c8ee48e18a3623821dec5b3077906961d181a496870c445a1406b869601aa0ced6eb03393cc60b290309cd315c47984e199c3239a29ccc0f3011a53fa9cbc0d103d2191414e538d874e3e9a9c3d29d1fd1125e24b8a8491d30dfc4744319a6a21ebc18c83072c394de69cb943ca6e70e0c1c28b88a6e3124c682530985060a6c36648e98f8223a494793310a9a152c984536980e24a329b0c37507314d6e0f6823ca6af129424f8cf8a69f4a74805534390421f7c9a8928c8d371a6c1cf4dd59baa1f923eec5290fb91d8606794610ec24e62945c2b728511dc629b8770976b4bfc5da5241a4824a2a3b8c57302620f0c3b8948aa67b5ebc51553379a1a33342ca8d1aa66b14dc038849b2909460e8c18ac2a6670b541ab4779ad8a1de2620c66b18814cae5cf97471749061e0c38a82a627055c1a58182a027404c00c97d8a0275f648508009002e01549314c418a721bec80986f1188116560c78594952f330c8548a9719894c06586943d15fd4bee03e80b294cf299c1c552e582925eac037951d09ee51a296ece3b1f4e08447ae52db96b20e145f74a5d8232297289fd13f15214abe9578a2c8ef31de496d52d5a5aa2b4a3aac4a70c1601c43aa938c8f8f14d43e3528bae16090411c841d0be24a2a6d2d5fd1b494b6eb5e8b7ea5ab0e1458d512986fe44a295cd2b916a14afe142833aa57b4e244c5432986560ca295ccad100fa2cf234cc3790d313ffe1e78ffea55f0e1453a52939c763e8c2018fa6994b4e246524f879f0e155c79c528582525e52941d7f70b1549feb8d93bf246d45d68ba8ac4a4db52e42c55269a4d201bc0398b34a4d32a7403a8a22a2e745cc507524da9462b9a8e8c49d150d18a61fa86289d3b4bb41734a43893e290a696ce9d1a590cb6196924ca08b13c455b48eb9a12411424b848519f500b601688eaa387122424f8d10a38309ac5e74d2f9a5e34e46a584831aad3a7e0cb856c9a5b472474f84032381066eb418d2c82b305640cd5171832a0e42850c0132ad92f3e0578bcea08b33fc2418d1091873dec7ea88c31fb1410629990629e2f3c5c7b1469da3861a748504a41980a2904338c49f17fd15462a88670906b20d481d8e87042244c2309c61320823a1a779c5512089164e12c859297af14845eb4ee79de609547735041a2e244ba41cc8391f3d0fce1f995c52081164e2c9878707e5472e02b926893d34abc4f451c38d3a49b481d5059a1c2464c12c9058927b129c49e50ef948a302c0388adc9d3b43bc8e184051d3943be1ff84011d4141b683691d0a1db396475182591cf141ae83591caa16b43a48338259237527c687689f0a133426485a506da0da096487750eda1da08141058e58a4ef3b8412c8ee6a1db41b475082032165252e101894aa0d743b412c906aa133405c12c9098a4e725041c8526d84063a1a8b8c0fb1dd93d2e8b8906b06063d2a931d4bb24e1406e7b18ed11fb2406c7bd4e2fa97606e2309c6131d3e03f4717483990723b42371c6e305f1496607a9259257d223e296888ea4b70c5cac980a2a4b3017407a482781fe3f5a3cdc79b104d3bc6957950e907303e4720441780b200d408b8416906b20d472c821320d920d6107820d1d411a7634e820d040239aa419c459105b0fd426247d1905a20e22f0c5e10bce42ca1ebc3f507ad184e07f80f91de1180e2f386032d5107960bc94fc800300040f243cb8bca184c41988350f1e1f440f280010795044602a8110a42f10749524ebd8d2e3af24eac20f0b7e17944ea8833106a1e3c3c481e50002485a926c32f0a45105ec0c809f082e109cb4d523b889a171a8fcd1f9128f127c4a344f189e22a92919c5e50c2620643cb522f8d0a5aca90cc229256d481e97281ba8223044404f51f9a3f21274be151f9954a128c54951f58ba654028cad195158d47be1fa84c28bd314b4a4540538bd2014c0f251eb812e2c1431095d4a3bb00d4be342ed849e0bb28ebd6fd23a934b6b428d2d093235028d7c4991545469642b8d60a33729dc03a8a3ea32b555c59a5189942e2c740398ad89937326c56380731579461612794ae993701bc64d5183963601f45884dd19ba230b28c0cca900fa32f28bcc07d15453ed60c78fb49a932ef46a48bc69ca339445cb5177a49a342a8bacb1f00fa2ca28b9ca2300fa286a8b5d3df179544b666f807d19e93d367a6856c959b2b2456683c3158d44a61bc8a2aa237)) (q (ReplayFast.packedGroup 6 0x1ec40a390ce827f0524968813e800f001c17182dd2c76001c99f82f52b96069418d87251b810c6eae583a3036a0694096813905ba031418d42e3800e4cfc1718354863709cc0e3939885c75d54003414b8db6148a003c0072be21cf432f872f0e260b8c18d814b025a0d1ca1986f507ca113c5cc8bcb159e247448f8b890df64dcc8f59454889f1b9c227845f173a28ec5de8b8d244a1bfc1c18c5e88bf14cc373845e87cb001c0a59433068e0c6c1f2973b0916134c67a8c671979134e18d80070e7a197caf8872f0e36052c1a39433025a1bd41f2848b2e761c4c17186fb09a657bc629898713121e14a2a887b2af1134e4d389a909f9122e58b91b5169d0f96003873d0cbe1cbc0a5812d0dea0d1caf8871b07ca14cc24584d30c02314c831928f195a20749124601936626d427ed4550c2e1db2269c53314e6418c981448b800e24541b991bc87cb052c1a3831b07ca2c2c96a917f16350f96003814b28660d1c18d891506e60f94af78b070ae22c0a22fc7130df61c2cb3788650cca4d2c61f86ce889f2b4c5c28ac886bb15c4712414b800e0d740a54425a7862a0a1aec3891229077e2b8856f0165052e18d8354800f0c6c0ef812d068e24b41ae8007173a2b4cac58b8c800f109422f8007159e051eac59178800f14c438c86fb0916562c4c58901170623f425493632716410c2b8881d103e20845c086e70dd61bbcacf93310fce4d4495081a90c021cc409483c10cce1a14b0e82c7089e20c40a5814700da001a245cac90ae2134a22fcb9b17322e4c5618b7d118248944fb8b90884b28ac507958b14510d761ae842508be1ec48bc973b2c8e60a222fd24915de2d44820898a884b2a0caa18a7286bb0d7421287b12bde45e2212c4252ac2262a212c53126c620845779351102a14c41f288c127fa315409497ee87cb558457e435d947a5f2437d93030a6246f424593ed1435077e18d845f03be24b49c794410e7e1504212925b11fe1d5c1ae8c9b1d7d0d765128a3b14622874bb28a2e83bf117c18d860f06ba2e645e58bc9159e2ee45b187190df60aec306853900de128438792f710b6218c1b993310f321d9c16594c12aaa19940ef82a50192040a1aec45f0c1e0c6c1ae88f116ae29345b38b6516ba23d447988f70e321becb0a85310ae244a4821959f1bf2207442a8b5b0c021814b5782cb26622bcca608b5f0cca3594333868d0d0a0f9c27586eb10265d045b0879109a214f4abe81e3065a4bd4852435d872621745ce8bbd179a2b4c9168719093a15c49ed82bb0a66320440e84fd0a06429c064933115e637e41ae873117820f943df485d90ba284642b8bba90bb12a43069359159215c4bcf460f946e289451d8a3914621becb28445f8636183c42e892d271e510439f85250a82109492d845f14222b7c552941f15cd2b7e6138ae518392a9696496752365284647f93ef15be4dd459e8b49166601cc308982688bf284456b8bf917f6117c5f84a11954a304c6998a10954b2c646778ce119ae01bc3034a11857645ba42ec60f0636217450893eb0636183c42e8a11154a4b945a74aa58636183c42e942914230e4c5088aa515de30ba552c39314222bbc9f14a1194222bbc5a893e51a9d284657792c927a521761c987b114222b5c5fd8bf30df60524446885d0fe62fc4373812925424d546d64a11942233dc9628b1a94234e34a13460f86362b8c2bd892d271e510439f85250a82109492d88ff286a2844934860f00fa2a92307ca110c1e46ca508ca112592293a934cabb24d25032a1aca8300fa29e2571c31b07262b8a981ca832ac2298a571ca3d15c64f0c8c09303259228429e1d6e3154d4c0e2988ade947b28f455c518190ae2a92571ca83150228fc53f8ae30ae229e242ec531284e1c2c981936286370d3418d82e30e7a197caf889152cc61cbc692871b26520a4442e86f686370b2c062831a9c8b12749f6431b87260d341a4971d1c8a0bd418d917905de50d4094813d2302358455c8c2d05763e6a8c0d1790df657bc5dc95ab178545e68c08b88947b45e451b431b87260d341a4971d1c8a50ec094813d0636262c9e18531147a12a4b808be9271b1bec9c64a3d94522b7c51e431ba87e550c5de8bcd178e1c6437f8383093a15c418d543fa87e1bf461a95ef178a2d8405984a90c1a5a3aa1fcc3514394f0e5c68aef14e539163d8943b025204f49e19427287e2f8c7228c8aa78733c4293856f278550fe61a9561172d50ee17a9435834250d4ab58f00a86b51449618f12a7db15c4ac74c5fa7da317aa19c74130252b063a0964289a714c45648ac10df6127c2695429a6ea433aa02c13d2afa5012609ccf124d2304a3d8ccf50f622e62962c1490a6601bc9629228a6b348a49c688210a064d62a13c85719c1507ea518e4ea81b28745538a9d0c1e609a609ccd90c0e338a572cae50c0e304a6d6ca1d17ea36b46775405ab76499a17ad3471e6a0bd29dfc49f277d4fee7eb86971fb149265ce8b1b17ba3242633cc67249147ae30b8c5f0d961ebc8f549f78a7a27da9fbc34917d945fe37f82ef290134ce0ff8d32a1f343e48bf538d8a621834a1f93628ffb1ff4a1e537598a605249ba4b398df636b23fecb3910e9027604e87fca5bb4b749c68e3504263daa9fac57d16b53c2e77e82091e154fbe9348e4ea7d737445b153e58292) (q (ReplayFast.packedGroup 6 0x2349369263097e2972353c71906d24c82345c6a700521a2c62546ed86f21b26a8e93e08d4f1a9c57b8c4b0d924cfc5bb95032f551b2661e86a715ee562c62546a798961a9c5bb97cd267e038c61e943d10ea20543be8c7e8d4f31fc62586a7187a57ecbe980e28d4f57bc625468baf5e31fa1b3c54d0a960d9a2d2c4930a66580ca3344e3aafa4b5c96740db81b651da246c8cb118e4f22071c0e3019a31e2245d221007a031a071cc4909162dd4071812b1439038e0718af509162dd42468029267e562c61d448d86f2038c57a923f0f924d2c91280b281c7122c5ba875f293603241b9848d0052038c50e84e318e6124c2838399091a0da401445078f821f24a01934b2d41138e24597ad16e9038e2458b750ebe03244b489672736038c63180b303be138c639448d89165d545ba448b9892105e0ef954c80f30aa403c81be8687098412a90e0867f0ecc1298261221d0b760a6830d0602557cad84243956a09cc0144137aea204dc849825b206904de12b8263221d01964df866b13950016032832c8007055c0018349000a04dc1c4833e800b0d249ec400384860014bad83e90b4616942d085a7279e000c381859706860b74359886e86871c0c353886e85bb19d436442438b46000cbad83e9000a16942d085a7279e1c0c358886e800b0014001826f14b10016268853f02ae5d6c9c098150aba1caa001c7030b4616843c281570a7e13440018d91000a07dc1a08243270217bc291850707e233b42d385a50a7e134455a91f5304613b439181372705090e381815709a214fc0fb8343089615d46d782430f06141c11c86170c32024c63084c91c3e0e243a14243882e36fa002c1f706960d240018d910a7e001412182dd0916371c6f58179084613b2245c0031b220d241a5800504861e0c20bd2ed1b4d0b766c882dd0f0636ec8fa848a85bb12346e342438abe15742ba8dbf0e561e0c3a197211ac5000e2cb81570a7e13440018243275e608c396855d27024b9a121c003000e1c0c2d385a30b2e1e1400285170aba1cacc0a841705ba0c841218007302a14fc2d385a50b4616843c293cf108e52aa16ec34b1a4a157c0ab870303ee0d1416e85a7015e16940128517051e037c04385170b4e1694012848d01bd105e3818157082e07dc1a04417908e4f62121c6750bf9001629f84d102ae1e1400241e383c645248a9868722a9078e0f186910d1645620f1d14d229506fe8ff868f0d2a483a03cc68d0d2e4812001c2710cbe001c3c281570a7e1344135800330461e649e640038cbe1e140ab853f02ca13443928003000b4e0462c400384d6093c2ef83111c1a370c6fa8dd7048638ac31a84170be2373410081e3258e1e443ca8d750f121e743ae9693037606fc6b88e1b000600149e683f500f1105e28b870310dd090e6fa8dc30bbe5aac2fb8e271bd637342df81e70dda35c412196932dd235d470f83690d2e105a3ccd3810aba605439447858a7e58223bbd18711d51db62988d528ddf096c76e406b871201aa36dc00705a24e5a307d3c1157d1806300825d04c63ea2300cf5d04c23db227ecc6d1a0e31aa251cf9d042638fa19dc1570fae0cea245c7253045117e9e98b50800f030c003444f894613f220cc0e51dd10cf694895a28597183c8fc8a99235e2ada0d3d68726ee0bda0d2c9c12d9d056e137872e828f15c46a7408faac21db2003c15b000e023c0a381a708be2f2a0a3c08f000e4e7c0a381a7072618020a3c007034e056c0d2808f08be001cbf4814708be001cbf480c52e3a02f45c482cb16c60cf45e18a570f610b2eb8e891d123e001c9cf81ff0576183416591231bb6376431584192ea62862047c1a502b6001c9cf97e908be023c5e68927171a2e74632848a811f001c9cf815b034a0b2cbf4845f07524efc1b9857b07262844047844f0ae22e0c564958b1725113e37d85312b1e578c2278b7c811f0e4c2bd8007273e284437d8531277e02f436d86ef2b1e2df45ab808f067a04a461a8b96811f241c0d08197011d1bbe2b881df067a2d72047c905011e2d5a36dc60d09fb1bec298959f0a964bda245c4a9124a48a4aad8ad309fa2f1a227c44f0eed06960ad8007034a0b2c22f88e5146d06960ad8007273e0b2cbf4845f075228a451d8a3914560dcc51886fd0a6239120adc0072fd2001c0d3815b034a32f4aa18cf482b706940ad8007273e122c4c58aef1921122e0ad81a5299e550c40e8bdf19c5069600381a5034f0b2c47241a58346122c8bc8007273e122c4c5815b017a12a42988585103a4a3ca01933115de202c0d2897712ea322457e82cb0aee0ea41b9978329ae51e406486650aae11ec0d38569028a0684377931f24722f8a0d2c6fb034a5eea245d56100fa550c66f415b8916001c9cf83930db6056c55c8a73117622fc5ee8a231de221e4553934b093a5decaad8a9d09a628720adc1a30df628f4298956114c629a42b8815a89171cfc245476daa8633da377c1ff057618346c084191f4d1b6e8c08aba8c1f251c30746678a860b8c98f460f927a34e424d8d4a8c0b0314940460190ae352a0d2c373034913f699494051a25134ea0293288917001ca96445f800e0b2c51a444f8d1a3e721f2c69122610d56429934710790c6e04493ba85c702145e842dd826e049a0d2c0072c090616285851f0309001e0618006828f) (ReplayFast.packedGroup 6 0x26d44778533037a27441b492ff0256249c4c8963502be1c4c4458379264622fca1b86f9094a138c4f041bd81ae0eecb3688ef0a6626d438c838d13224cfc49383852a3a35cc40e88790b0a06f439a438d81ae0eecb36958b11dd06f6240866508ed06ae49680d7811a0efc06b84b30379035e0d583bf0af6154c06b940f13a1035e0d583bf0af60e3406b89b4871b06ac1df970f071a5ebc506836913c90e362bd88bf00fa22aa0d5c553071a249c487891b0356241a1fdc37f11d20e721dfc5532e1e0e3404683fb077e4db424084770cca19ec4e68923155227fa1dfc38d07f6151c0ef85532a9a26544d282dd1552207433283bf24ad151e2a9838d121e241c1bc85468aa75c3c0634547871a249c48d8907123e15bc3ce44eb8022008c00f8019018600a4b72934e818f004400f8007018d0e360ca8023071a434a22dc1950f5a023220cd327026d0fee3048a08859b0b3401443bf81920efa1d9d70912f50cfe19f83b321ae096c8ae438d8022008c2d993990ebd0d9e7d883159f860c047e742dd83be160a0e0c3910ef23e820dec67b08ed04fe94e8fdb1f1a42547cf412b86ea4d8417787c10f921ed49a583670b01038e1b48b4c819b0f0426f84dd02521b9c0d096e728a1020607c80ff1b3901460de81c1062901360a69488805304ac1c680e305ba04f40148afb029202045308129019a1fcc6384029871a038c16e813d02560334026802924025ebc575404d88320b741c9838d01c6050409e812902560334275830b00a2154c39e804d1ee5014637d853102924ff49648f4926a21d641b8854d0a8e2084433880d0f7a04fcb0a870f0bc6014422d83fb0ea1154e066812b0102284c57c8aef15d513ae37d80cd0a620e34071813d025204acbef954910b65474575441985ba0e34071813d1fc21cf47e190ad02560e140408dab14a62bac626834716721e0a16ec38d01c60b748d08f00863f23a498c42dd871a038c0d08197253e25b4a28412b82560e3407182dd157e4ec409e8d9116f61bcc5b597af005257ec7e042dd82560204513838d01c6033418f8b6f05ba2dea18fc12b16f60e34071853d2afa0334299812b0102289c47c88fb09a20c7cb0a881f10421f9c40a93512ff24ea4aa48b690dce4a840d4812916e20f04b0e814508322dcc2bb844b29a5123619c8dc0883315c4a9f431f8256020451380cd093e2dc216ec53300e21294a958821102a1f7c9a8928d2a910206040802905ba04ac5bd97af16d5020609582dd11f20e3407180810fe22afa040c12b05ba2dec066812b05ba02041c680e30df600cc5bc88c116e22dbcbe2904285bb0b7418f802900f632ea18fc0cd063e313cb718c70863f02040d08197017e033416e8bdd02924b248de895118620dcc20c855285bb04ac06682dd0c1e15c457842dd810206841c680e3276202040cb8d912c5102061c680e3027a04a409580cd0102051418f8533091a05b49a8882105ba1602246c38d01c604f4040831f028a04a4066848d09d651dc0b08dab0f6513ae06689532dc6258a246c951294225ca18fc12b071a038c0668abf1196231ca3b81610c89020618f8081071a038c09e80cd091a13ac3228afb019a01ec44a83470f0600cc3068af889d70e34071813d091a0c7c06684eb0c8b2ba4ab08afa89d70e34071813d091a0c7c57d97b500f5123618f808102521ecc066431f81020e34071813d025204ac0668abf0a6612342c0881d10424cc440a935109d61c4ca52816d029a2da43228c6b1b820c7c7b28fd306163faa322c12b0dce537c5bd44eb825651e45bd448d8256033416ec57116e1020609586a70c8a00a4275838d01c604f455f88fb06e60b742468129019a15eca3b81f5295a2dc45b78571058e01a403a96d700ce1e0c285851d05a602040688d2921221aac11e4645871a038c09586a711f604f455f837305ba12345b5958b16d20b5c383947703ea0a7432282a48d4f0dcc16e848d071a038c09e837f070a0e1c0148aeb186205242a9c953071a038c38394770db652b43c18c4f10a2310a16ec12b11f21a9c16e448d8256154c24688f90d4f0e144a84553871a038c09c814105ba1062246c38d01c6050409c841885bb0e34071813d0256033446388f9237a25ca095c12b091a00a416e838d01c61a9cbe685528d4f0b747a88aeb05ba3d4424680292f5e2bea2a9cae90d4e2baa246c2dd071a038cbe6848c85bb0b7499f838d01c61ec40ca87ad011a4f2216ec0cd0a660e3407180290f7e1bec16e837306f20df4529895312a230c40af9709036e311c07680e70926161441088150fbe4d4491b93690dce1f5a16ec7bf00521bec0668533071a038ca708717073248dc37397af12a6254416e8c3102be5c241c78c47036e032407680e70aa61f5e7a28c428f7f313c0148379019a29841b48f4318e11ec64a8958b12991e7629896fe8f33048c6e044eb86fe0df45b4446b8a4e15bc4b58580871b03341c6802909d611ac627468b8a4e554a2f4d3510bd10e3606684eb071a03342b7868a871b0e3499f879916f50e363ce87b1019a558c5b5819509b20e34baa95fd21a51ec63ce8e2d01991e7661880cd0ade55345b48195129e253426c8da52eaa003486947998df62b54066468baa9a313a066c0cd0d151e560a4837f07f91df6afe939903691d764aa80e10172)))) (q (q (ReplayFast.packedGroup 6 0x7c4e783610256007c4c981bd11ae05140e181c90dce0bbc007890b029201ec780889f02521fcc4dd400f8022007c09581bd028a14c42d885ad038e0084007801d038a167c37d87192a9259bc42d866526621ccc1b987b92e120a7c1ab82d500c90bbe373801f025606f446b81450a62071c0e4897906a65f9417790d910b61eacadb835b22c106f600f812b028a0e340de93b10de2270a1c6c5b10386167c0e483ae837b070c0e493b113860efc42c413f8a6659e2095c3a500520dbc0e3812b055204fa095c12b13661bec00f8145037a0ef41d2802906de05940e181c90eda1b9c5509333071904ae0a283bd0a660da4095840925fe07140e497af0e320de4492932302be1be41c7834488135ebc4c743a5837a071c0e1865f07490ef61de85b10386167c0e48409124a23b4be69584881305141de97af081111269d88a1c8813241446897cd0df62b544d143bd877a10240e181c911a204f47804409877a05142d881c30b3e072437b89a313661bc49c883bfa0e23efa1dec377028a06f447481c703860e641ce836b05520eceaf68028874b0b3c07241bd837a051400f857b165d0e8e3928fe0837b06f40a289ad120a23a41bf839d28de0af401480c3113106f61d189ad028a0e944ba81bd11a21d7cbe680c901e6268c4b8899e837b0df437f857b12ba257c1b780d703790e961d18195135a05141d28f5111a10e960af89ef071e5c2444c81b7133e032433585a487475ebc1b481450e320de4990839926461f043e484f71416263c998934b26c6057c4d088bb111627d2189c96526c508e615e93b2828b007c0a2823907460e94485831313750e9600f8993191e007c46b958b271225e20a2c23907460e940a282a907662494bc28904876708e415483b327662d4c4d943bb86d2213a1d9c3b311da01f446f43b38b62070c2cf81c91b820ebe780813d0ded0b261648028828b0ecc1d783bb05524a54be6853b0042003cae58c77032a15d400f81c30b3e07240a289450e3e214c9a683532eae250420892e6828b4a54be685ad003a1124256846f24e205140af8891119a0ff44be43bb803e16c4010800f0622572c0948c77076614ecbe692950d8e0d4c5a189ad11a2415c4d943b38042065464790d2875f043408c926c874b0e8c00f83a513260e0c1c289792712242a1d2c37f06fa0de4482938912e90e8e00f89c707460de44d343a3803e271c11c82a907460da44d343a3874a0e5c3e0933107450e9638c89a6874751e450342398472071c0e180e5003e271c0e181c5134e0da41d28725071a0e8c01482b105560acc457894314061a8c35a90c9021608f21d1c1c703860e8a1d2c1c703860b9c89b8029074757b40618a03057a22ba139c9570b1508e60e181c701ca09cc0cf823906c10e360e181c9222640ec182913486c3070c0e48dc0862701f44e7429d8b5a167c91e42738386071c07282730e4a12da139c1c303923c8211cc021001e06843928c7681cb09cc55a8028803f03940e381c304720aa41d283a1003d08e60038029038e070c55a82e7038607241d183ae837b22644d384a91359039607281c7000e00a40e181bd05b22ad20dec033001e0074ae140e5800e00a411c80e5037a096c12b8dcb000e00a40e381c3156a04dc1d39060837b001c01481c7038607240de902304ba072c1b090c4837b26b40e381c3038a169c2cf82fd204a40a4808831312ea0d1c49889b30c4a183481740e5838e26b40038029038607140de9725053a27ec072847311320baca2084a9134d06f60de80070052070c00781c5002e0b5c16888991262072c8339017062625d4b8c834911a2026c0378e58837b071c0e480070052070c86d904d037a072c1b0c2d1126108e60038029038e070c0e4836d04720e341b0904d04b243c44fc83a7075f1c944294361871a001c014836d06c2462c1d391be871b001c014836d038e072487083a713f108e6003802906da071c0e181c9156a08e486d9027060a43cc39283ae8473071c0e181bd06c2596c1289066837b070c0e495fe817b02f401441ab802214ba0d4c7c526a21f04998928f28be24a4a0d40d7818600a2063c84725620ce2046c01124f2150c2c5858d2e3a5bcc05f8117023250440c0977d0b11008e11f94cb0471007e003802920ca427c12b90e68033001c01480190312260a00cc36d0f6d004604680110066031a008c59d0022023400392a90032008c00f96e5005216ac33188e2811b02340d581a901ae0eecb3681bd11b2243c03d8149114622344dc92f902521fcc4de408d8352035c1dd966d011a116c4ca88d92b160eca0d5c1a901ae0eecb3681ab077a239c4d48ab3139106ae06b83bb2cda06f40d588e713524b2448f41ab835206f40d5962a835306f40d4838d13520ef44ce807d120d0ef606b83bb0a761024b85438daf5e06f20d4c1bd2f5e06a42bd8393037a16ac2ce889d00f6241c06183bd0e86198c27541a9837a035c1dd81a90dce0e341df847713324be4094854f2c2511de0de81a90dce14c4a9a43bf837a54ac62e888c871b035c1dd966d071a06f20d4c0d7077659b40de81a9071b5ebc46a41a981ae0eec2798129035206f41c697af13310e36a958071289d06f606b83bb037a282429d970b03562744b368409136a23bc97f8926837b035c04685770776008c2d9801f2cda) (q (ReplayFast.packedGroup 6 0x9c61388028839f073c0144483849e4aa2134c269005109b6136802884df09bc014426b84d600a2062c0c50051099e13380288497092c0144249849200a221cc24f25750b7e16f8028859f0b3c014424d849e09320e8c1d10051102e921802883a7074c01440bb817600a2060c0c10051030e0618ba887ef10e42b3875a81bb1bec0b340d981b2411a046c0330b42023454788b515762a04b8d8875102a037432f915b143903765478a812e3621e498388750f5e0de451080a5147256dc95e40c3828a50c2046c5a10066037469080c300520fdc5e6837f1a9e49e469e8a0b06de02346af865f201e2d440948f86811b15cc1e1877116a25dd40468481096a04a46ac95a31866497a1fbcd4f24f234f450580c312aa036c01482e51ab2357ca8a836f2ab103761fb80dd017e1d7206ec07b028a49e44908ba908162f141d4929501ba030c08c8117005215241b7848303d6490411e8ab106a6549c598448386ae1d5c4f9440b8df62eec93c840b1761059e24183c30ae613343ee925f0fca1fa49de880302ce568a1fbc07b24f2590c52f83f72a2a2ec436a8bba87ef590c5e289fd05ca163a0dec477030500ce2d08033000e00a4b8e873f2b260fdc55d8b511a7a01c47988e4f302642844728eb7045206f21fbc5a100664e3c28786a707ee2e6c355c07d19c10fde2d08033271e143c353971d07ee4ae2353c0072bd50fde2d092c9288212049c785250e7e564c496971d0066003c0d58a3915a22f345e28bb10df61bc4098807107ee05344c588710eae60922d0cd4b0b420e4c8d246a185a216ca333d3990af9168668e8cf32f5e3582070c0e102b216822a5c36b1f6905160a28f510c8a0514baa8d2113161bf4a4d83732f9a34649da86f110b64cc4ae581290e66152ca0341458c8a2ea40a2873f17910516322857b0289198eae5813b026a4e62322c6450cc31d7cae580e701da003c0e546459242197c3228bc48cbf4ec4b3684d32de119165e6915b10b64cc4b8d8b9a8c4f0dac42742519afa189c12982511b61189e6ee82571b51183e86180af01c91836392860c8c0b00a42a185750342572cb7985650c0a055c0c0808d006a5342306c0e526162f6a302c3910c0a1826ae58778868f42bc74d91b723725a748dd402d845e08b410c812d068e093c4248fd91c8213647ea802d0f9e1e3c1238f7a868f089c0968347049e4a5c12791a10c12094c130958d07f2487c5ed90dd06024432304c24f0c120fe490f8bdb3001182612791a08c0b5964976965a8c034fac5b381df2a9a2fea2f1ca1515ae01cc58745b584b6432a2d9c007256916c689290c704b644722d7c78f0f3516ae3008fdb1ec6097c7cf40118022199a2d0c0112ffd036e00880da89a70044269459d802218122c4c0111e5d03ae00880ea8b0b0044b13458380223ffa2bec01124c5154e0088e2e8a9f004483945478022377a297c011160113fe008892e89fb0044bd440d980220362279c0112f4113c600894ba89d7004480a44b780223d1206ac01101a911de008858888df004497e446980224f3a22dc01128e1113e0088d50886f0044714440980222a2a1dfc01115d90ef6008978e875f004492543a9802251da1c4c011086d0e1e008954485cb0044a5e42d7802253f20f9c01128d5079600894548397004498f41338022499a08ec01110d5024e0088660811700442da402580220092019c0070e7e16bca208029017e046494d922e804700cc1a6809305ca07cc00380232d1207ac021c01126fd00ce00380bf25365c7400787f10066010c6148c2d09fa00cc021800700520d249fb8bfb05ea57a2019c0110116003c3f880432e3a00cc23497dd17d24e945f540338116003c3f8803300865c345f4898b17ce5c74021811d03464fac378856f0af90476045800f0fe200cc021811d02662d845b28b6316aa15bc378846927e904ce008933a823b0044045800f0fe200cc021927912563c545b08b652e8e2d72045d71d00220474021800f01164cec5b1411d8086022cb8e8dd0811700cc021857b01160e4c9f1408b8dfa2b5402180070052003c3f897cf16c20474459808a823b2d846078ce7070e113a045c011001e1fc402197dd025230d45fa407f84a64392021c2d70085013e027908b04ae4422027c26304b640ba021c1ff0066010c8d1800717b6013a021c1ff000e010c05f929a80870044021800f25ba01fc04581e4809f010c1a4803303fe001c01492b51b4e0394bbc804f259604cc41a811d08ae296447081fd039600546d4870505f2148c81b817b05fe3c42099c349006607fc0038a592d9904768688213041e20d41298e52809f001c01481ff256a00cc072977921a2386410481ff0086001c95a80291c323794072834902ca43443e682052cc202540bc95bd204247d478883bd1dbe40fc17f80310ba2013c05483b5206e4b8c36f811d0dee1364099404383fe001c02183a9006607fc003838901ca02bc12685990b4218941d7438987520ec4392838906a90ef6350903a875f0a2427f43a5800e238c014438d87ea189a1b0c9ed1e990bbe0038029037b3f847b982571f3105165088bcc80cb051403281bd0912124c6a541bda08a0516555814509221254551414595562a7c095c4a91a8101966ab84f1093e350a010c9592731007e94e8ff6803b197c014400f8256) (ReplayFast.packedGroup 6 0x15ec1678463036613365af8c2300fa305a231caaf14661dec523440d99363d3a203c56522e2055c9898181030600d404f832b23990f1e259867b2af506ce15b806f1d1d059e39d802e820713ac2be402f881a040cae581292c864c742c78df7062e143c2409271019200bc0b38a1d03660f1c0388ca0878f02cc5a081d7080e2c520d9d64302ce00bcae5803d263a143c938885d27fe14942068103003a1cbc37d8cd30dce50ba0b3d3ff02ce103408195cb007a4c74287927110ba00bc2318a93032a06cc1b9852502520f1a231c195263a143c0d983730a4a4ffc231801d0eda1cbc66787130dce5e1c97b900b2cde0adc48944638ae64a14ae543c7803a1db439787130dce2004a3c4167805e4c7428795cb007a49c442e93ff062e404cb2183d502ce1b540ca931d0a1e06cc1b98525062e507400e876d0e5e1c4c373947910ea4e2440a97e51605059e01795cb007a4c74287927110ba1494206810302ce00743978a790dce54d20b3d31d0a1e49c406495cb0252568c3ff94032662075c0178df7081a040cb8d8a7a805f572c01e931d0a1e49c442e80c927fe0c5c809858f090214946fb96430252118c1e38739154e288c55788b9117a0f0c0b3802f0f0253aca9c86d710550f1e9ff8df72c860c5c98e850f24e2032423184cd2b9600f442e858f0902149409486831a562a744ed89df1a6215cc21d801d0eda1cbc1e38cd88e731ce4a0e8b3e8e73568c3ff940303ae2d14038860688c728745a58d3701663ac46aa440d800e1d0463d87b682074ffc06e81031a06343439d94312e06590c5948d15111e346a121c00f0811040e12186fb01ba572c01e93ff032a1ceca2194312e06590c287852511d62c8c0598d0f19fa49c40d9807107be10ec064885d06e6118c00e876d0fea1fec3fb87130fbe1dac43b840d02061ce42ff8e74878f1c4c37395dd2a7257343ff83c9078e500ca8c8d5b2be606440c983e30cda1d3c422865284871cecae5803d263a143c938885d032a4c7428781b324e21364ae5803d003a13ac1419327048503769ff8a8715222a1429a873b28625c0cb218a171512037450e42539afa23c4129825b1bd923c66ee82551c0d23be1028e6c91db168c2cb82d512c1222e4458e8891d7329c67e48e780ce0092472c3ff080a39ec12b8e5c91bf0dbc46a48d99d2e096c73b48d597fa4622466d059119a409413190e4919b095c12d9060919725bc6be8e0704b236c2463ca6d1f4a3b5407c8e468c8b12cc33d86450e7655ea45fd1a906a6090245ac0fb1ddd22be502835505e6214a451c8af116a228c72a48b584be098472c48af9d1a398412e8ea29157326c877807d2499228e1318e86913b097483f488b84ba3972367c25d20f91b261f681f18c2e07c2355ce371c76080471a464584f219ec97684b30e761b3a2dac0ab00be009228dcd691ace15b224bc50d27e511d6236864288bf287454283c3150d11260ba817b0bf50eb61a8835302f208f2183c30707590e9662883a5042240e21d8c5090a36060201bc0372146599a183c3b120f20c1c82743b1861e45f21d6cf331e320c147a943a5842631421d0c1390ccd0d366e9849f092d078e0f1834986922a3425085a08693127c24e8a8e83c734248e88d0a837f16845388d0a836b09e413b81b4834f112450a41a399ee3364a3a8cea828f14cca364145824e0092061c0c3028a44f412990f6828b09842da40c3a37643a412a912a80f313c40d8406b83c601e434981be80672c640358007163200cc4c5838306da42b2047d5cb02be49c409c8141015649d40308024806700cc2d0938900464ae2019c023011e00cc568408f80462c64011933f00d500ce0118b19006601ae59397af16a100ce1c980230af6117c0a480332a9a52840a34033a84e33da011c0c30066008c0a2806b011e262a035c0c3069201ac6344023818611d4061803303460eb401183b08347069c4c58007069a16cc7908129027a3f841b68cf7186a33ba011c1a70046001c1d082d104ee16cc1d28f211c1637fc09e85d10e461bdc26a848a8187222c0d1857b22ee030a0d1c6450346222c87a86c90af61aac67b489183ca024c396488b8e86222a021ce730085222e18b8fe10b42215c445836919ed222e445836919c1222e2b8888b2f9a572c09483692f2a33ba445c88b06d22e6a445d0f50ae214c427d8581103a207c99887e706de0da44d589af15024d7c44a97f528f2127c37593e890af342c42b8d2090f71d7cae580ed039521c637d8531126518361c7877c849f093c3064605849e1812245c24f091521ae1278eb682b7093c5ed402982b600a22cec59d005116262c48028800f001c014485d849e2f6242cc24f245d21561278e0890a3093c5e742e9849e0ba2424cecb0051153e2a78028902734fc014480d9a4a00a232ec65d0051202e1278d268fe7093c52c42af849e0aba3ebc24f22c51efe1278d228f7b093c977416b849e05aa3dcc24f28a51ede12795ea8f6b56d401447b3849e4dba3d8c24f254d1ebe12791b08f5b093cb34479b849e52923c1c24f26d51db6a2e802887f3093c1fc4457849e115a3aec24f1b951d6e127950c886f10dc0144757849e5e023a8c24f25451cd6adc80288e0f093cb2246db849e48720ecc24f03b11a9e12792988127024c01446598cb200a22a4c24f243d))) (q (ReplayFast.packedGroup 6 0x1cfe0d58a0f0772285439f8a1f005e00cc15986268e7f0ee450a836b03560c7c5074505a2e606ae0d58a14899f2b5450e41ab9102133c0d58a16899f5ebc51143b99446001c9048a16876f0154012418f8aca053e8e58132803322f400c8505099e0ee40a78a1d0ade226c0c787191aee328a0a7c6fb0a0a14c443e88a10e7e006426783b72bf6224c0a787d910f250f444d487d80321414474837f247e226a39fc50511061cfc44180190a0a052429984cf076e207440486fb11791cfebdf88a8803322f444d80192f5e228200cc8870e7e220c99f88930032226a39fc5050a664cfc44984cf076e21f2282c8bd0a0a228445883b707721cfc449802f06fa22dc47888832eea120444d87192e721f1c45684ad114923c639f8893099e0edc29c887d930a226a39fc505114221f439f88830cbe2874295942310b64cc4b8d889a8e7f22c428288a116a64e24443450591620ed426783b711e2224c99f88bd110e04b445b873f2e3a51044969593110612040e688a502921bec305850491e322c445e88f1110e01f445448f1917a24b450e852b099e0edcbaa889b130a220a476d2ab04d923ae26884d52ba51e862688a9a8ea702f401246538f421d4c32948e78e4625122d9c73d2bf100b601685b2875310c4b7386e907d60ea246cce5f04ae39fa45cc3212d9922ae976884925da56fc177488f89f208fa424c2d12f36001a39cc7391fb1211603288048eeb236474943a79d763a8412d8e7e85a3001c16881d5000e0e9c3f582d1074e16cc3ba4841949a168460d84a1149520167c88fd704ae3da2400cf691fee098c7eb45158a2a144426b88e68fd73d847e582631f851f768c791a704c641723e4c7612f2d1dc63b890b48ddf3b9493b82630ddd1ede83587b704b6098c81647b7a206095c84347819ca6096c73046ef8dde3b923bac72518d51d0603296368e733e4c12b86471ed5102620495ca825b1d0409695f8809f013c836412d95821d0416c812d000e075442c401b948a01f4512400d80360034b2642e78e720b9a3b8c77104b6095c83b4771a052098c87b4761806a00f40bf474f9c72095c71a4739ab7e0cfa399d3b903951c061be839d0f821f24998934b2bca4cba370cfe12016098c7b946d7851a0392339c0b72c1a0392070c00f01c1094e12895bf04a5160e0d0803d0eb511a631f9732889719cc268853d1966112c380858308d231d236ac57114f91b269fc839c8cef21543b9455782920dfc1ce93dd0f821f142ab933126a25f6c399464584123af22dac5a711d900b60168006809b14b4026454b8d4a5ae22a3c0072d8514d600781e489f307142da44f7864a1b820e4c1c90dbe022a27ac1330ad9118e1049232881b001c42443c789120f0c3ee80f91baa497a1c9c39522a101d640287eb078615cca9f40738cee1b22017c0730e764eac18b9395005e01d45638bd5175a2e441bc871902620da479c42abaf5e2e4203ac73b2c8601cc39d8317272a00bc9d5807511fe2b348e38369158501d639d93ab00ea01c4b2188ff00e64e540178317055600741c98ea91d6a0dac7284393a30a0072155c8ff0e5e1b9c7f98d491ca21bec93f41b383ca1caa039c2ab00e606cc03a837f0e764eac1c982b1195633ac3b08ce28727007439786e71e0e33ac67191fb19b10aae97f81b280e706cc0a4807500e61cec9d5857b0966191458488ff07260ac42a582aa872712cc3b682df0cba0ecc0e1854685570aac66c807d199d0aae03882ab19c624d467842ab82920dfc88f930c836701d439d93ab272a00bc18b857b055606cc2598b0911fe0e4c59f86fb1622210406483c6872701f424d97e316950aae2bd919483671cecb21873b27560c5c2bd88ff03664bec5a541b38e760c5c03a837f03661b541bf8b3f166e033cbc1885b284506ce9d583170a4a13e427a859109660aac0d985350a520c5cb218b4a85574eac29c85370a5a590c69b41b396564d0459640758e764eac9ca802f0af601d45178a9300fa2a7203ac73b272a01d4b218a1c80eb1cec9ca807503662d4c3b88aa683671cec03a9395005e28c4bd28a3a80eb4e5401783170af645ca039c73b272a00bc18b857b00ea45cc0d980750e760c5c2bd807315ba01f4573407380ea1cec9d59395005e0c5c2bd82ab00e64652155c2b703660dfc03a873b062e4eac9ca80a31d523abc74782831c62033c1e382cf06d62c4a0d9c0750e760c5c9d59395014600bc5078abd158e10349458393158501d639d831727564e5401782ab00ea10340d9836916ad06ce39d9395005e0c5c9d582ab00ea028c0d9840d07fb0dbc167439386d60b3a03ac31727564e54051802f072628bc512807506ae3a62155d70307fa1cec9ca857b08c60aac522807d149d0aae0a4837f0e764eac9ca877b09ee0294155839d0f8a4d44a268a7685571cec9ca93ab06fe1dec27b943902920aa41558a9d0a6e01d4a26876f0eea5fd493d866508ba50842ff801d0d9513de0a4877f26a2513454e446386fe5c0c1fe80cf28724a3c3e085592e060ff439d93ab272a00bc18b857b019e0dfc455924f182a47ec60f43fd8e764eac9ca802f062e118c36b837f029213dc5238c0d05620ff227bc14906fe0aac1ce93dd0f821f142ab933126a21ccca2684f7282a2a5236bca3306de1032231c73b062e4eac9ca80a3005e) (q (ReplayFast.packedGroup 6 0x1d7c008800f043a08cc2a1976b0026010e05e80c503e5004e008800f0cbe089c1a588792616056c3bc83828023150ca219775001e197c0a78485027604d402180110026009405e80ab05da1d7c10f872d018e1c6c38e818501321314171925c81330264abf838708662a6c43c41858a3a06146dc8f2310f10b8e0078485029e004410f872d0e3a04d409d8013004a02f4055875f050a0a0419d8886843f003c009814f026a04ec01280ab0ebe12142a19443008602f417680b10f920c5cbba85750e4256fc245847708de14446be9265043e131492e82850f4a04463bc8db504ae3802009c5432886003c242814f0086004409d977500260554171975304ca13f417684c527260444137872d018e159c38d866908fe4afca0b4011801e121463483170e3e1c94007814f0aea004405e80af244223b446542538eb6094c78e42b985720aec06e4485829e31a400880bd015e5e6a0a7c5430aea0684bb7951302fe1d840a7445f8386071c072444988921dd2225c73d0bc50ff6888830122390e0e1c88770831f150c2ba8179006a063c0d04265802a0fbc96b84c482434ee40908264856b1bec03e95ab17490996bba84b3004615ec0d08135027612d406e800f2e6a5d6c01280bd056a09945d08cc311663252090c543001e5cd4bad8317033e0bd4a908133007e0314789930b0e4a056c090426584ca01f499542658ca2340c68d953d078614a46bf85730fd21fbc40187a309be0c3c186826482430e44304877081bb037450e889f0cbe048206ec12101ba2a34293856f0a5e29d218cd32d1bdd03762bd80dd06310d36004814107a50d2607593110049048618c802d02422994ac58a7481bb03745464319913e0c641a485350cbe287218cca87151e2a4444f83190af615d489f95cb081200f41b9834d150a5cd4ac98a8907065bb429a80c9143a15f426893a9017a488405786db07f90d3644f8a8715220c642bd913f08120dccae58129151e1bec1fa8499069a287422f833d8ae60cf21a6c3f5113e2a4418c857b227e10241b995cb007a15d454784d1252a04e426285850f8e15f4389922086932a1c1c18a910df62a341a48f510ae214c43174121950e16cc9a48f51151a048454484850cb5048654885b326922a342988a870ae23d4451681570df6227c53a97b9069a112c09045b395224df42d9465b952214c437d85710c5f28b4bdc8a7481bb037489f43838af64e2489f4319951a00b453a831926fa28b495791bc86331bec532814d287a0e0cac8831910e916ce0168a2d0df65eac53a45359522299452b8a748a5f2a34aa69379145a3d4453243fd86a61c8446643d38342582409942db849a0b3216ac73b0e5d0b3e24f895a815b0b5416781d501590b660759046836b06542974137807e2172056c2cf07a616cc09b81b5015a0b6c1678855001a003c1fe82d9253e3c846fd81cb027a414c91043fd9c16600c39441378cb60f4c09b42d98dba0b6429a43d3859e02bc05687af25da1cb416d80af02b64c2c3c2964c85b3000c37b40ad859e02b437092ed05aa0b3c16d86c5015a1ae435f83fd1fc21eb433b874f05b210c41e986e90a2e0fa40f287b885b30b6c16782d905aa237a1fec8050e723f842e986770e9e10c420293f107f902b616d80ad2f2e0b3c2d9c6bd11c502b601e80ac87fb30445218c0a815b068405683fd00d21b0c35e86c70d620b6c16782d905aa1a0c0ca819f11c6071c13b827904ea056c31781b50b6643ec43e8fd28b6710c402082d7075e5bea1fec2cf0d7a1b141fe86c30d8e200447185b304ea32bc16a82d906ad0ff636186bd05b60b3c16a868311c609e413a878101460fd41fe901a8f0338d472082631c951b1639d86c48ee7059c2bd88928d8b0b5416d82cf113621543b982d92756163c35f86c5114a1dde876878104c6095c74046c58b1e1b1435f82cf05b64eacb21951505aa226c42a877305b209d43bb88a1114b00bc46a48a19d52098c760486f8a1a142c437489baeea1b1c18b4893805e44fa441c3511105221e3bc815b270d220e45793c491034b8c170455188ba154243ecf6504c647b485d8ef71d5a252c8f048798e5a1de41c8871d02b61dc2105c20b20211f668ec91d5238e42dcb4e8ea88eef423c841901f1cca5a7484941b585b20b541a881b48eeb0fc4bb5473f8e7e426c1018e7e8e7f08441028e668e7b1cf485c82031d551cf610888ee8e4708441028e70826f04dc16745e38bc641d231bc20b1eb1178e80c820b1cb516ce16d82d905aa29020dac00f036a1af42d982cf06de465a0dac5b3059e0b540ea82cf119a09dc2f181b52d89178e8c5919d04c6416a2d9c73d05b61cfc0b385b30cb61afc35c86bd0af20b6c16782d905aa19dc2f1843107a61ba4b7387b90a160fa473787230c6d16ce16d82cf05aa19dc3ec85b30e5e5edc40588cc8b670b6c16782d905aa1ac436386c3086216cc46a87770eea09dcb0747d983b201043ad88cc8e7f0b643bc83911f891cf616d82cf05b2323c3bc839123161cf48ce86bd233d1cf6131825b20b649f48714671893e04243b3882317bd178e46a8e988b67028c46a8e468a0b4d5c70243b98ce230121c2c5e32336412cac041aba5fe00b639f8a17077206ac39e85b3005a0b6442c41ab942a00cc28281ab141e0e14511853127ae21e49a5962d1435) (ReplayFast.packedGroup 6 0x18f432c86390c7e195c2cc80d92a461ec40cd88448087010c7a5419b8cb216643d8863f2caa0b4c32b80d90b5a066c0cb84f3065d066e32b865901b216643d885ad033a60e431f92b30676369a06cd5bf0b5a195c31c863b0c7a166432c863f06863a7c40280d9017e0b2a06cc19b01b20b2a1a1c5750aee13040cd87b11b450cee16980d70eba045408c832fa3460ea218bcee71dd9061601f81852f350c1ec018f1285f3079439642f389a2545c89083b10a7e0efc29140df874a037a176c4a1093e1682171c2991f090b4601a80ab076d0b0e77992ea85730b0c41242b585260a440db429d853a484c908868922ad0a7690a915d0d0a1a4c8af42658a1a54a2127c24f0009094e05e83bd07a5093e003824f0f62063c45586e0849f22ac2cc8007031e590c0ad8418846738847118de90d0a37c210fc6f30dea022a10ec599087107ee0fd869507c907ee8e48693225d01fe2d8834300fe464a0f3c3011f59063e168800710924bb42d58187807e0616057875682eb1c842b640c3a276030c349868923d1030e06191e6829f509473186850e463db20a5c53326c9048631984628223470c68440df9d2a5a6472b40d58bea0a82061c68d23d902761bc8b56812714c4982952a80c316142be404380863cdc184905080870bfc17e8f1a80370664223894480270ebc1a24011815a0bb2002c00501ae150c00280b928860c5cbba84b5002215d408b810f017e046400981f3077e06040cf801b0086158c38f87af089249bc30790970f7d010e2ba879b0ce615b4288887f01be0d4200dc7212c1a15b428a81f503d60d42009c29d08bd001600287ad000a004c18b85750036068409d804300c2160c07240618e42094a021c011003606840ba81350cbe26c409d80050026150c2a483f90f7e1e6c241815b06961c6c2cb87050cd201843af87790722030a00dc19f032a006c3bc9171032e066432f8005002600442a1831706a20bd4a908025007e093c183401b800a004c008854328860d2c15781d5033e1812002d7750a86510c04e800f027602f409a802504ca004418b80430e4a4ec44d88005003603542628391064e061200dc09d033e010c13897750a86510c007813b002602f409a802504ca0c5c39293b12fce00440ba89b10e42008c2ba857b2e6a10ccb06856d09aa024c2a785df0be20d4418881112712006a088c5130a36378c6d48df31b8a17140f3401b8572006c5f784cd2236300c2ca8b58813b001405e85430aea068420380c5032e56ec00780248087001400985430aea117c06280430342101cadd81328087004400980c508be001405e854328865dd409a81cb04ca0274021887b0721010ebba845f0396099409a865f0085027622f80110a861cb43339272800b0044a4d81110ef20d2c0ab800f017a150ca2197750aea001421b818f282204ec09a81cb04ca148c26a809303f6373a002d49b02221de4002809d0342065cb149450813b5dd42a19443001e001406280bd0396099400881350cbe031c6e08043869626c4007809d203a131407580de800b044400780bd0026150ca219775007e010c0e5826504e25dd42a19443002204d4007865f136200fc4ec8a9b086605d4a4d8013004615d4090872d0ef2158c0028a672ed504862ba814a822302f400980110a86510cbba85750222070c01f865f008605d40e5812104ca053c0a5d5d311d6052a0a7c1c30396004409a865f136200fc4ec854328865dd454d8265086613149dc803f2936004c2a19443004615ec961814f018e44ac88a83012281048608881c3017a004c0088043039604d432f89b1007e2764a4d854328865dd42ba95bf1536099421984c502420d44ab5872d0ac600140c2c0f12ed50486008834b0241010e0e18543034256fc93e8043101a51420a7c2b90035044605e80110a86510cbba800f018a04441a880430342072c1328011034205d4094800f0cbe526c00985432886008c2ba857b029e06146f0912b207a148c17e84f72229061615e8a1d030a08740c38a72843b4f2c03e8fed14f106165188a292b4a28ea0a7c1a1025200441a8800f0cbe526c2a19443004615ec090814f17560ad45d0414f829e4cdc68a414f80fa1a7a088c00f2936004c00885432886008c2bd834b02220ae400d8c09223601f45ac401b857a006c527411182ae5dd42a185751bc244ac81e830905fa3cac88a81cb064a09942914043818a067ca9081328027004c13780110a86510c176834b002656fc18b8725001a115c17c8f13002600442a1944305da0d2c64795bf062e1c842ba813b09165e5c6be83910221004e0a785432886004c17680bd2eea004400783510cbe055c021821d0e5a0614b79421d80225dd4009854328860bb400783510086055c32f814f017a087410f81a1253e0bcc94340438a8607d4197818f0085087e007865f0a86510c009977505da00441a88157029e02f410e826d1e0108760078185827604d44d881cb04ca019a0a7c00f0a86510c00982ed029e004409a865f13620184bba813b01d6031c13684c51b82027480e414f801e150c0d09411018a0154099401380220d2c1138013191e0b2414182790ef21dc204cce111c2a1a147094061aeea44840308471027604d49cc96a48027004411382330696004c16491210a221d7c09d83170aea21e438f8f1c8027))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8231dc007180118de0038cc48c5f001c5d1460d800e325a302c0071a2117d60038cc68bc7001c59145cb800e345a2e2c0071a3516f600389c28b77001c60345b3800e2d622d8c007180516b60038c088b53001c58f4599800e2ca22c6c0071649160e0038afe8acb001c56c4561800e33322abc00717dd154e0038c828a9f001c6614549800e2c322a1c007199114d6003899286af001c1ab452f800e1d0a295c007175514a60038ba68a37001c5d44513800e2dfa283c007174913f60038b8e89e7001c5624391800e0e42266c007193913260038d20898b001c68f44c1800e346225ac007199512ce0038c9886a7001c1a94485a84a084431b43e583423c040cb929e86cb0f941b28f71061a3bea1b2c30b06123c321a6c1850b55025604a800485cb10c400242aba00a3ff41ff8ff2839b475c35d8d2c833b16340b34147817a031463e80c908dd036e9db922680f70ddc0a34005800e073407b819d0966163404680050556265c66c8b0f00f62e444aa80db090a310466942ab85ca067425981cd01ee163404682ab0d32035a172c19d096607344ee834d05ca2eca1a6c007033a0d3425941cd800e06742598365039a2a7425a834d800a132459a41cd800e0d94341819d09660aac00281cd099a2c3c27983ab09890736003834d033a12cc00281cd06ca0aac2609547143913062dd82aa86cb0d341558365098214acaa3819d09660aac0178cd68983067425982ab005e34d21b2c19d09660aac0178d3c869b067425982ab0a76510c1a68d3d2f5e335a1a6c007033a12cc29d94430556003c1b28cd9099a00141a684f3161e0eac3068c8486cb0aac1b282bd2f5e0da442784b5833a12cc25a8bb286cb0aacbd78a9c833b0aac2bd819d19b213f42648bb306d213041b244fd855615ec0ce8b35055615ec0ce84fd19b22774b5f865f1a6d13f633082ab0af606745d944cd8556133466b44fb80de155a279c2ab172232ac5874387800e00bc1c344cd857a29da264c2ab25fe3362177c5110ac2383c1778de6896b336415582bd0e3220dc65242ab800e26dc15584b3096a132467e97cd01b62c745428533099a34049b18821102a13cc37395491a0513ce0038d03000e0aac26684b3096a26dc2648cfd01b62a14be68b1d0a6634049b1881d26621d0c394871328f20dcc20444cd800e0aac25989b7099233f425a97cd163a036c54284cd244e207499884f3198250f4b848c9289e7001c15584b319f215c425a84c919fa5f3458e8533136e340c37d80db150a13349138821102a1c3c2ff95490dce207c3f3881d26621214261843b015a569c26fc72d0d9a1c4ca8244cd800e4d5a264c0071a060aac2599231103e49846f784b5098304a4ae544b5800e2e7c15584b3198255342b88cf88557001c67c82ab173e001458e840f1a050aae0038005163a3304ac5937d19250676259819d055613ecbe789110fe22eb42b7975917210aae25a82ab033a1bec25988e92ac2292456a8c8519a6055c3ed44b5833a1304003875f0d061d0c0798683096612142648a54833b5ebc259819d099a5ebc259819509822c3c53b82bd24520eac40e8c85291e5c2406484b489ab0af438044cd800e01ecbd78b910982035c3418c2a8983065437d84b30a62003c33084c11b92036cbd78cd7161e29dc266837d190a5c24a4780ad090a03242d284930cca585428388212f32205400e84c329861c3a266cb0f0df614c4a708717073229445f084c5a6fa3212260c6fb15aa12ca25ac9e3090903a63af94f72b9603a40e544b399aa001c67f97af1a751236062875287270e4c8f242e585ca4a0a245c6630ebd12160038cfb19a25ebc69844718d6a1adc238448386424b4c0fe4471a38e3aa420091ce88df06542a941458266051211dc6d7047504460038111093e4dc222dcbe3000e2fb4bd78be4889302f407980c50af90d3e003834e80ef01dc8ee444782924e7205ac195034202d401e857c85df0a0c23c413b827604d405e80eb2622072a173c84b061a1fe20c7c6473009001e003818f1016063c17786a1031e001c173818f1016001a10ec21d02b510668e4910104ae4212203c40721fe095c840440784c6096c815409da5b60dfc04e43f9ae161d0a1f8c48d03410f967ef8f05061e3d8a1c4d5fd038a13e41c4430387ca0c0c7a343e587ca3c6417f904e87cb0c24a99406387e2148c03185fc82b3056414195fc800317943c5874d000252da1e5c0fd0c8904b60968772876f072cbb843b19a0a2a1c5d08cf9296a2c7a1d4c29301c90e969708a5a870f00140194361844e0d821c1c5bd07950d86008826c868b0a2c07243438082217219dc75104d10cbe2e581c884e74a9454d8265259d0946087973283d7003c045419d972233649008b0e821f16a408792870aca157c31d865903363c74020803f033e036432b81eb099655f40ce41eb8b524a1cb8f819da6163c4a0cdc63f0cb2036408c96550b5a043c0cb845b0c7245ec323410f81b2196431f85990336046408792b30f62369a087c0d90b5a066c0878117023202e40d0803d0cb218fc26b851504a2116c0f586468337068401e863b0c7a036445586590c72195c0068d6f10ba25145db800521a5036631e863b01b20674adf819a833b067c139419b833603642d48599252a4e820cdc63b0c7a03642ba836081b3) (ReplayFast.packedGroup 6 0x1aec7ed86af0d0649f442e831f07ea04847bd8fd905d23f721c2c25508c504867438e6b1d4239e42dc825502410c7e00292a509860c7c1c284590c6217843018e871cf2412440d82550f2d0ba631885b90e8e091a093c0ad024e0b3c05f823d254a0ba406b44638b72118a093c0ad059e0064309804101561384adf81c30bb61b349528a9b0a7a10d4806851f07d6065c09c8127096e1b7c33a44e1815a0064309823d01460ea436644cf899e390226dcecd06023b62267ce3d0602393224cc35710a511c60bc8356878b17941028cb8842b128424a8c1681b31aec29740a3817e11c432380191f3e3d8c051883901b23904413802b0d760abc1358f8d042a3f642df94b70f0e1e343c788171032091c7bd82991fba1a34b5a8833248d085605f84711f3e00640518e41104e1aec157826b1f1a031406c86471ec60f147ea81bb0f0e5924b6e8fdd0b5e3dea051c0bf08e23e7c6c6801901461ad410a8ed101fa2b2c7eb42158d6a00d410a97c68147133c05f8499000a028c1cc824f12fd133e05f84991faa191c7b18fd90b7e11c47cf83fd07ea133c05e886903761e3440c96b51fba138439284da89c31a8c6c78d8d017e138423a8721066d13867eb94f31081133e23891c1031d12667ec80350c8e3d8c2388f9f003247d44eb91c107ea107c7c68fd727f6275407e8f7b1da2071432f97c6831f063cb2a40bf80ee035c05f96550c8e430205fc07701ae02fc976981f0b56035a234c5c908d10366323869d2dba20d203bc1191fae043476881151c82035c0568077101e3d8c06c8fdb218209ec13a8fdd1ef618c4343894a80ef035c08a8e41021a3b4402581191fae03dc1678fd903b2109420288e31ec63f6c13d8211005601dc7ee447781ae066cb9940d981b21ef210ad5bd0a8a5a4c01a96d9042a1c8423b85ee88e3004413744258ba6035c06c973287fb3d8c1078fd887333f5c7ea83ff1fb1073623881cc870b3a948e2840323a50c7e73590b1080642ca167c4311a5a0012126d295153504fe09f95cb0722182412783531f8905d6072867302e904fe0cf803d2b265cd405e824f0aea003c9a38353307204fc333813901ba0d9a0dac3fd224d037638f80dc834f18dc2b084b52dda153a09fc3910ef23f12096c403000903769859132811b1f5c126930b0e5900b61648356803304fc0968899011a1bec0d380190566133a00cc0dd025a023429886fb005a0064b988a6329c21c5c9ae8398803304b404680dd005a48045158195036a225c29886fb0032523cb8480c914f629e42b88861059e10ec734881f2b3e38943f386eb105611520dac12d011a03741b7831f145606d4016895d26fa298a0dac12d011a03741b7831f14562264245408d811a138406e41a7811a037409f84e1084a28741c2957d27524b0429e813f01ba069cbe6802d2f5e0d5c00785390df629e42b8858110422054bfc870b14c61b9c45781b4870b04fc06e81a7084a2874be6802d2f5e28fc1ab800501460e1446086111d323a4c54088951d2a0e543618e84884b04fc37d808d01ba5ebc56a8a7e834f04fc04680dd0f6210945158a7f147e1dec2988dfd0e2e1b9c8ad81a6884b04fc096d7af01b9023606e824f005a02345a9813e811b04fc0469389267a0372046c0dd027e4cf406e9731027e1bec127802d0a7215ec096808d2b9604a424c842514c51266ae58129049e00b409f85392e361c64bc3887510ee1f1c97b868d0d2e4d443fb80052c3a2224b9a850114d25004535442597c233721cbc08900090cf61f38004856704f429f952107a50776007865e8357150400241a9ae2a001209fc13f025a2aec32c81ab067a06a453981dd150506a609f9389027e04b455d833d03522abc335865903560accba58a3a867b22ec32c837306fe102451d41a9867a524432c813f025a2aec0d582b3084a0dbc127802d072e04a40d48a3a867b22ec19e8425027205040754425827e04b455d865903560accae58a3b0c4e2a0a19ec0c9027e093c0168a1d067a572c212433d807a0cf2212ca3b287217a43bf433d90ba06ae0d58a3b067a1bfc9be8a72867b06ac51d813f018a22ec05e857d01922a9cae5812908120dcc0968abb1e762abc2c297350272001450e83c309320cf20d5ca830cb204fc12781aa827f2ae409f8425147504fe32c87e9027d1fbe0a688c4827f22ec09f848b005904fe541865906f22ae45538571027d1fa61b48a828fb712444f1881d244d1f2605682c90b751efe08a80e486c302b49354007800e0d82282c0070a090ec600383b087f3001c1fc47b9800e220a1dcc00707711ec60038d2e81bb001c06e47a5800e4d9a3d1c007117d0eb600383ac837f001c0df4609800e18223cdc00710ad078e00381e2855f001c15741c1800e07023bcc0070ef10276003809c8f17001c9804785800e45d23c0c007152d1dd600390f48ee7001c86a4761800e43323abc00721511d3e0038bf68e87001cc05440f800e103a39ec0072d8d1ce6003893a8e53001c49b4351800e0d42391c00712191c0600389088def001c60246e1800e24e236ec007139d1b6e00389c68023001c00846c5800e235a35ec00717fd1ac60038d048d43001c5d0469f800e343234cc007192919de0038d0a8cc7001c684465b800e26ea32cc0071521195e0038d148c8b001c687463d800e)) (q (ReplayFast.packedGroup 6 0x6428281110862502cb73400b88620014003800b00ca02442008e8b04ba397a048c89d228d002e2188005000e024405184050d9e002a051c88b000d02461ff84031c8d007e006801f06990196842825d2291013e7b4825d1f49007eadf800d2caa02e43eb400d80ca046400680af0f5e007c39680a3009e2002032c00d003e013c93e8801001a02bcb26803d00821ebc00f872d10d620bc35383b12e3e4c2a00fd2ed001b013c006801f015a0454032810f0f7a11dc21285d50219019600f8115001a013c3db806501620242086c007083210c408640b183c6001495280b0821b391c00284031cfa095c83e40b1842e001a00fc00d009e1eb442a810d2c9a04cc058801f1ffa1c84b1b410d801a013c01f8804801b0464008810d0d7e0c5c00682510336067c2e885d3037e093cb8590d2837f00f42e984cb098e4ea41f38e330285066e08686bf04a217442ea8364830b0bec789410d821a6074471410d821a238a090c0ad0a5d043695580ad269e0fe4a2881190a5e093c00690d2812344048fe825b2391019640787b6809f01940278091015a0b2a048c065000a013c00c849b094e0aa40b386771a9e5e1c670404f809e024431f80b905b50246048804f00ca001408685c90ba604540038121030a100483f825721f9061646c800682432394003410d809e02b423b409185a61c1c027c065000a024402792a50f660454086404f800a1efc0038777080210140279821080d04360038121074e0614200825b21f9024604880b90f5e1cb42ec82d30871028e16997b6812301940028115021a02bc13d80070f5e1cb4b7881cd015a097a032c48100ca006405681150122066c0df40918902019400c811503c6001c0869279015a0244051925283c7203cc0e8430837f5ccc3de8d46812302441b781bf0922121c331409186de06fc358849d0c09019607b8481015a0244a798064812303dc240809103c6120411580f704520f9c05683c7050603cc3ba8770812302b4048801083c7120411580f7015a00440f180918eba0f9c00682510b92174c218809105a21114b2641e38952128424080f704520f9c00687ad078e0d0c168800728fa078c1b58cde878f232c2bb80f7090211e4377856701f63c7401a8776845709e413d925284530f9c2bb8011078e08a411582730a1e4c6a1e3c011045208ac21843b18d8e131c13c827b08f504b6218812c874b14e47f84381895a001217cc6170c3a007417c43758496098a1a3d351155a53b40b44167805e0e049ff94430a761cec47f800502ce093cb81834706ea18f432b87150c890dd600c94b506ea178a1a3c0050032141c3b083470c5d0e069ff8167049e5c0c01783b086eb00641e183478ae60f1c0568fa2868b15ec0178784863f1634ac584b2860b3d7471a80f91d890ad62a28004855f0fbc8b642779f5e3ff434b900484c7043c07241a58aae159431d81a50b6509667fb8ff90d123e9211ac4f10569085e73e825b122e47ca0e6c1cd080a0ffc72e82631d6507360c2826320fe423472f84ab1dc5061675d840123ed048620283ff1d66096c73d40a384f6238a03bc375070216ca005d14508064522003c1cd030a002c03b880f059e04640038011042e028c0908fda839b002c03b8185101e0b3c08c80071d25028e03b85d5014505ae0588474824346448c6969d215501de00580770502002c03b827b02421ab486085c902d5048600580770cca061415482cf09020464359828700320a14090864b0fe618e40b5875d001a115c2e8868108da1d3c928857b049e102400281cd00e239647538305055d0736019869b0f0904860c2800b00ee09ec7ed8777009e4264b4e906904b243aa03bc077001609d4090407780ee048472092ed039a002c0c28277068e3f6c0e384090eea061432888c2839b002c0c282cf023200440ff81cd017e1f6203bc00b00ee004411a8e93001601dc09080ad002208d413c831f062e1faa18fc019063e11a47ed431f8c9622d43ee42af85f63a42090c2af0242061416785c9014504867b182af001604640e682510ba2115c006812105f65ca2090c317030a0c7c0c281cd00160464782800d10aa1d7418b803d004a21740588bb70a82564c219851102410abe7b18db31fb5097e169862a839b061400586bf0d720b3a0c2c04100ee1d6c0c290c080ef002c1698076830b174c051c00b015a0942005c34d0016174c12891f52dce14f4268800f2b7e3a7435a80a30d761c8439286e90636145c91084b6824f10cc002400b869a002c09384770baa4bb4b2a412780160d340e68005097a1c9c1578b05059e5b6442c400b8016006472088271f3d002e00c834d030a0c5c12f8127069a40ec08797330ba244d4005964d007a0c3c794400b869a37740058121226d0c5e2e486b704a1049e35d8126855f0b3c582875084bf0abc07b82cf04be35ac6b68ea90d763f6c4518255007e39e405787af1e39097e15680f7059e03e47f080bf0d763f6c12f8317026e0d1218bc31724fa3b82157c0f7055e03dc41c81372c465e6a174c24f0065049e00c91371d52216407c81371de904866b787211e3902fe09381210d8e12f405f82e90479048609386c702421aec2d58f631ef639041d28fd88243049c09084b905d3001495282e8863f0014174ce411fb2100c7ea4121824e1b1c00c8839007e) (q (ReplayFast.packedGroup 6 0x3240118033067e001c2d083232062594c6a18c1d092601bc7234367821a001c297838f021a065419f83430552001c7f0836919c20ba4176832307250d361be86ff0a66257443687ef2bc90ba6079948e83630014bae8250800f0ba419f810d000e0654ae5931d0b1e04a428781ab090206c403880c902021d949a8906f2579001e003810d2b9606541a6816521a6048c1b3810d27120d4a003c10d2b9604a40ca834d06860cfc0b28579001e60e41218373000e112406e436ba69a006c6e0434d801e043429d95cb067e0d0c20483730252001c05e81392c12199a003c2b106de001c03486c886871e6c086824f006612d49c4958b13150cfe070810c81ef03dcc06409f81ee027a19ac0f710590cb607b91ee865703dc4e2409b81ee026a192c0f72c990c8e07b84c681eb03dc07a411b81ee274a008c0f70021006608d8018844f089c00c40838106006204ac09500310b361668018863712fc00c4117822e0062085c10b003102ee05d80188183030400c40e181c20062179c13d05e5013e0278fd6846b071c11a43078d260e12175c06909090b860cb83b6842308441f942b984aa0ae2111c22306a10b6e440883c800308140004029801600a216bc00b0b110b56005840c843b087413442d380160eca165c01d05a9099600580bc803b002c00e409f87ea027a12fc3f507b109761fa83d484b70fd43154005886a001212bc42d000909462178004849b0f44002423f895e0012115c41d000908a620f8004844f12c40024217882600120fdc4110009079e310800483c7186400241d58c2a00120e6c3cf000906fe30d8004835b187c002419b885600120c2c423000905c6214800482cf106c002415b884e001209fc4210009020e0418004810f021c00241378a7a0012092c3eb0009047e1f4800482331bf45f040cd89b20332087c2371595043606a810f021a093c3cd410d821e047c086800b0066052426497230f9216ec37d8539024a207408c885b2c3a111c0b881290262001403484c125425c7c373801b0e1a17fc3d1412580664a3c62984b4823f4d44410810f023e093c2d08bdf0ced047e9a888210066043c08c857b0f4904662d097bf0ced04561f69506821f0434011803325fe4462086c51b179a5ebc5cd40d790ca4bcc42d87ab0df614e4ad8814d06fa476c82a40d58016023205fc1ff1fc23f0c1168219045e02fa05cc00509760062058c4b90009028e005876c811b035c00c4047865a0d3a01dc00b1121006e00582710036002c01d83531536011c95b89d9254a14f40e180a30162023418d825281632a6c952853d0bb61e840e1800b0b1216749c0408d811a14bc95284110036002c01d83531536176c95b81c30d5e07c40f2872d09d2087c13486490ad20682051c55d0abe025e396809189d20682047c1fb1fb502360068a9b254a011c01d801b13b24adc10c8227011a002c13497a327fe15d41a9853d0f42070c2ce80d7017a138c047852324b2065c06a408d801609a4bd193ff06a614f40e185210a3a0994192832b11ba120400c840904a65bec064857b140202440468cf719d61b642b0409189fa2e6c5ca82bd2d824eb2046c07d19c2153c36c8cda8037070c952801b256e188430c800b1536176c2c49217049a14ba00dc5db1536070c005801b0b12023400694a9256d006e006808d01224adc11f8a9b09d2070c02392a50036070c29e83d31b163d0200dc23f0bf2087c28c85210e3e006c3a481ef066a0512048c1c30bb6011c046800d012256fc39681e50bf208fc96040919536176c95287a1001a002c138954f038614f4005872d0aba07941f492df259e047c048852f0d5e018c2464091aa9e070c00580bd089e04fa046c0470bb64b0400582c88113244c7e6407f82a2123201dca9b254a070c269401f9f36079c7cf400d801a00ec0059445010e007c09a800f0ea5007e006803b288a021c00782d6801b007c01d807f07b6175c0068089018e3702044c01f007601fc1ed85d707aa1054210800f001a002c05e808d01120094005872d0aba158c2cd8f13024a0bdc3348065066a0b24205408d807601fc1ed85d7011a166c0069493002a061203fc00d0076023403f84e9285a1394048949306ae005494f82e08123002c007808904a501fe046801f001a1cb404892a100fe539a048c01f018e00346e0408d8016035a03fc015060d01961928322803f601c20a841f0076275c00680650e4a13a479387250016003c00e835706a6025c21b801f259e3dcca4e8f0e80cb31ac032809706ad0196007800b06a610dc00e801f259e02f41d7400d801609c4006401f8aea156c2ae855f0aee1d02006d2a5001a4adc04484e9153614f40e183d2801b486495285db2d2a2a6c3d081c32cee002c397872d0aba0794126800d0be61b34297400d8a7a070c8e5825280170194005801f10a1002e006979b25da01fc00680e5015e0244307871f0016007c3ad8041007a5c7c046409180fe003442c400b80fe003442c800b0a5d01fe0c38065801a5e6a005c00d00160194395871d02b60cfa032c065007e1cec0058007003e0064006927d026e07543c1836d06de1cb42a185610a9e1c4c37d85310ae201fc24f8df9043206b2032c00b001a16aa005c00b003e059a005c00706de56fc00f800d10b21ad435d806505d61d6c020800a80cb) (ReplayFast.packedGroup 6 0x1bec41d80da81cf095c006800481b7001c5c984a1120a06ac0428539001615d42c58381172a1c441d285ff16ae31045cb8253072e04940328126812700cc026808501aa00bc00386fb107606ac15e83ab00160654ae582650b160314094838120be4e244ba845b1912102403c82c90cd62322040c079025e128406487688067002c0468085012602046788ce300661a2c5ce4033832a127c0429231103a500c2bd80331922036cb84948f19d6032427785010295036e09880848103024c2bd8033192202040ca89b3010a5c24a478ceb0192039c0768493077a489c40e881f19c6500c3f3857103ae497c09b83c109d9020604980850a662e74761814919c6127c2b893250102036a049c00b0af600cc04292010df6024c5be80fb17be127c2b8835d1042567c37393510bfe0b540d081292ae205a45ab806900e20b248d4827115aa031c5cb813706d5024e0058093057a266c1b98085001e051a049c00700161bec042857b0066059456a810706a6322c084952b094a01c49a1809282132b546458137190e127c1ae86e7269a006c1aa4107815a0654b84948f0192041c249849f19b5041e00e86fb010a14cc2bd9227103a20844149331102a1dacaa495db020e1b9c2ff872d09be1c4c38d94790e620424196891282133f6c1ca830d06023cb419c911681f72e4c9be8c8680cb0b2400d8375039a13448d48baf042e078c27f8065043e00ec0f286e4819b20549a88bd2810f016404f4085844e0214127804c810b089c04280fa802304d40e5848d015e0044bcd408582320214181800d2cd90216007826505ee15ec91888290ed601a406680d5034200d40998087010a129408482b717e605cc42541198af603340198c910232322c91888210fbe09949d2897501aa068401a8197004a321c043808510be116a07dc2270af60334019818112ea035408c8c8b246203ec245882908b61f2c3bc855881f715ec066803303023244005897501aa48c4245881d103e208407d928f24c2205413282f527221bc418c8129196e06240cb817f1e02315c062848d043232241df82ae83470be4003418185e6068c0c081292722338a0c0c1a305e6055c06a817f03020d2c15a8bf319c6129438441a386860bcc0ab80cd01aa0cfc918881d06fe57042359257000e0324056883905ce068a1a1c2f302ae0cfc7a88b9c867f4e4448c8129056a0602179c265001e0bcc181c0b306063d445cb42f38a7e58241794303801e0994066857b01aa2f7c32f882919e21f2c9af86e706fe0b54ae48559034233943998bf485bf127c37d835c819b14d432f85f50a9e033400583030252031405e83bf03020b7c2b0430381aa153c5ef881f24c214d432f85f51bde1582066c5350cbe17d413280cd05ef072c0bc808518d10336293856f2462207c93080cd0a6a068401a81330a9e021c1e182e71fa9089e588854905ee00cc57e804d044e001c46988cf11a2002c00e8b1b0a621bec481881d10424cc440a915b162a552438786e70dd60b54396871328f21cc41bf882b158602b4a4780ed01ce3f6c1de839514a23cb217bc227000e15ec0ce9182844f0bdc02682271626152418180e115862c4436a91e310390c0e1138b130a920c0c36c8ac28607089c5898b11009a15c42a49583103a500c0198afd032a523c0648c18844f089c1818ac2844f2c4402685490daa207419f833d24ae5fd4064866508fa089c15e83fa867f0134588849d0ae22c6c305979e86071524019970915f90bde5888b1b05ee15ec00588d10df601f456195cb018a02f4094857d01925bb458980ef077a56ac58a42f791a215241b9837f08122b0a16fc91905690ace33d8006831b0cf446d40fb89fa2df4019c0d50066003c07d82b309160632159c04d0566558c67842b3aac201320c6c04d173a51945cb40fb8066013418897cd276204f4b3686e72d0e03ec5ce85312fca21949a58bdf172503ee188837b00360632019c0fb009a00cc003804d06fa266c58d40fb809a0d341888353001e0074005804d01f6233c4698b1b06fa21c4a7088950dce0c0437585590e5a0d5456b871b03a20bdc33a9167105645a20dec2b5012a06020b9c6e705a903ee07d81732f9a01340de8b1b06fa29ba0dec95d009905ce02681bd02e625745614173837a0134a3f8173163506f618880fb27625a1c09e966d0036062c0c6c3910605062e18887788233003c09e853f05664ca4b0483510ad606f207dc311009a03ec08c8779267104665cb817319e103ee02680fb0232257458a4119809a0df499c40fb81c2526c1b993391e8602ca06bc0ad000d032e11f833d04ad01b615b84fa80a30b7c003404d809a2c5c2a1805117322d4c67a4051809a2c5c67a85390a864df46468eb920aa035c6228118809b44b45cc89a7091500c61bd82bd073a1f04947943901961eac02887c526a21f0c3f38f57268a06340c585550a9a2e2c018941b0d9214b403680fb19c6115422885c1076a1f52018cce30942115422885c1076a00c43a287cf009a0f32086c33d08f900ce06a80070a661352011c00b028d001e086898b004600cc00385a106860d3419f4367867a0012086c36f06da0d9c0058007021a0e3c164852f22850dbe1b68367001604340ca80070b420d0c19f837905d20b24674852f09260c8c8a8436d86ce04340ca948f05d2)))) (q (q (ReplayFast.packedGroup 6 0x20410182071eb90206029983b1ee901b6029801103fe002c040819b00da02147bc406d802202040cd806d001607fc054808582fa046c046408180da014c78b81ff010202a40428f5d06120d5c0bc8efe810b07fc008808500da0204316800b04023da405d80070d6a1aa47b68f6f0c62162cb3b8f670b82113432a883f102e412422c845d1d8a042c15b811081771a3c34a8f6f2c923db2054d4191ec1021603680531085020603680531ef23d6478b81ff06ae05e41848efc80db00440ff833a80a7004400f81ff03b500e61188010803f007c01c8f9c809b00d40ab83af013602ea01cc01f1f3e00442f881ff11c200e414582891f4206dc0268321038100e600885f103fe03942e4803911720c84a0480190d6e189201cc01101260c9c111401f8022007c01c806d003208940298321064e024a029c0110be2007c0ff826300a60202036c011003e07fc2f882952812024c131832100a70cbc63540398022007c07281ff0be21adc9664019918e006200fc01f03fe31a200fc1ff00220a2c2f8801f00720c840fe801525c61b8c029826b0e59014e00885ab055a0c5c00c4039803e0a240ff828b25da16ac0468305107208340268e42803f07fc05780110be2071402c88b9006a00941708356802307fc008801f00724b741fe806d307a071402c808501ca16ac01a8289015e014c01284d701520c8439e80a6815301340724085803e00e4036983d25ba00440ff92ed031e02141078d7b1af2029e01a8059038a02342468133013605e4bb8817d02ee0c845704085807207fc0c792dd003e01b4c1e83fd0022366c6cc8f9304423fd40428053013f0d6c0184085864e0a5cb669001052a177c31a868f1dae1544975406d841208047b5404d80620d640364039810a00e402681ff04d20202042c1ff030e063a01cc011003e01340428441014e00e404f83011f71027e10483011eed013600f801103fe027c0428441009a029e7c182092005027e190809f1e7901360ff8011003e00fc9608597009a027c042c08504264f4204fc59b0b2e120a042cf81040e3922026c01f002207fc23888b91e160c3401ccf7b04123f6200fc01103fe3e9c01c8d451eea08147ae8441003e3eb47cf8c37061a3bfa00fc0111f4e00e46a28f75040a3d74220801e807300440ff803906420d4201cc0391dfe3e7c17f8f9a807300440ff803925ba05e41a781ff002200e47ae8f9f064260ba01ccf9f00720c841938f9b009a3e8201ccb470b2e4adc96596cd069e4a4c0bd812680233e740ff92ad0c8e3f2c7e482090d26128c7bc8011010a0a6414b828d1d9e1f8415c8f8a80234ab40ff8fc9094600e41048f7900b236246c58fcb0d2616e47e182610136027c15a80110b2e168c2fb85fb1f9a055c0a886312eda1cd40538f8b0ca65ada008c1ff1f924ab425182091ef2016401c809b013e0ad40fe81570306117c0084085822e01ae03580d28103024c040832718dd02060498295010a00c40408ed106be3b22040c08501260a5c0c78547006255bc06d8c3901f2084c10680c1003202a47c98f5b01023e2a054c35f01523f0c7ec8fdd1ec65adc2f890330b9e2d1c3a5879f0c521f4c40840db8062089406d89491fb1036e018820f01b63e2c1af8fc281b7089414b818f0062036c1af8d8d1fba08841618fd681b73d6c6be8f970c8e088434680d38d9a001a042c093031e00c4ab78f89052a02147664093940200c2042cd871b0a021471e8059044a5b6c7dc8fbd05863edc1108fb0810b03e4109820d1f623ee47af80818be2173c5a388e1069e18a40de406d851607140368059006a087497680af004a16ac170809b011901b67668f9b1c7a03e410e92ed0b560232029cfe71eca083c7d0404d86b200c2011c99b06e6008a018c08500da013402980e1032a00c400585610df614e404081ff0126154cb84948f0c6e032424993550b4a489c2fa881f10421f9c40a87df26a25524387854f26d215c421d891308a9024e04280e101264d542fa4093810a588409b854f2ff220845ef4081810a01b4026805301c200c42ab80810aa622142a74081a6fa014e029800700da0134018800b0ac2021427e8149237a1dccbdf8571104220549a880810aae5c8c0464081810a052437d853927fa3d24aa4830f017e3d8a029c06d009a00c400585610df6021429c86830a5e020427e8149237a1d3c6cf87790ee60dc4bdf85710f762074b25874d1012155c02981e91f09020603686830a5e00c42b0854f010a01340709229103a12a40ca85790d0602043ab83230f02387490587130c8244ca040c535010a03842549229103e1f9c2b8800b018a02f41fb84f101020dccb824081810a0384914881d266212a42bc86fb0a7214d4af194790cca1c4c74f834880db00c400585610df614d4036808109fa572c2048265018a04a41b9854f0afa03240d380ef077a56ac2fa40818af601f42a7406d810a0674b81873b006613f431b94b50636163a019c0b1035100c6019804d005e001c06a82bd0016024c4d98031032a102413280c506e6020467140319366013404280d5005e001c5ce8ec301a601b40188ceb17f6324467184a1005e001c15e879500160b2405e857503560e0419e82ef2272039cae381ad088613fc29180c5075d024e0428033009a00bc00380d5057a32ac04983ab16fa) (q (ReplayFast.packedGroup 6 0xe404280bd009a001c17684a9092a198c6a082bd067a02841728fa70dd21a447d440a1826600441178f5d0b8e06847d183bd2eb902160268015024a0e5c00c805f00ba079c00384a9092a0bb40758d4080bb0014172823d026e2a6a01cc08300da0314008804d014200e460d8493182e017400a808501d60062042c06d1836124c60b84a9014e001a02ec33d018a017201cc04d002201b40508083018a127c2448c21067a00e402ec13300ba094c0d897210135017615a8356807301b4008804d093e122461082ed014200e4062804f010a0174053c0550319021600a86a927d603bc8234083810601b4026808503ce001c17684a926f6198a050c943093e24fa041c083010b00e47ce405d824a00547d38d83009a00641728e3b09f201743748f7504e63ea41088f5c810703140418015072e223c00c4083810a4e9c0418a9b026e094a041c08504e2020c8d6800681070214172821b274e123426b80c504e201ac13481d1017a013c05080cb04ae094c321851f0a2e047c041930b0392051438f83368143135c284850d0a1e04dc0508083ae8a0c5404140a1a5122b6c1a0809303ca02d41c84085a74e01341208397091a02147b58f5d0d2e001c457809500260b4a04ac13f04a65d9a042c0c5274e09041cb8133091a3f0c0d082fd0107048c7d8404f809a02147d7800b0072035407f80fd1c9e3b6c01a8095200a09dc027800704d609c432e86d11f323dcc04189d505c502567d780ff1c9e08dc7e8408f893612943314085811e02540568007010a023204ac0d700160aa42c7804d095212844f38663011e028433280bd018a0a1c2be97f31771023e005826e810b028413d934e81070f5c155404d9ffa020c0538011009a3da47eb83091e121d0c7e34083814e07fc04a804d1ed2023c7eb8e470106080c7bf85f125e20212053c0271f223f5c04f80a71f4a3f9405482851ff102a60268f69011e3fbc013880503761e1c7c885af04fa3dfa053c04d004e0aa40728f691fae1c940424095809a009c05682d2811f01347b48fd706160c247fd84e91e1102161858ffa809b002c136804c81073fd4723812d1fdd013600582711f4a00e47fb804d045a3f1a026c0271f2218cc0268fa5001600e40e78fd70032391c14d82991fca3dfc1ad82450f3e1d347e3824713b23fd2026cfa5001600e40e7827100d627647e34027811e3e94005801104d63fdc1348f69010a009c31187890f4e0254149804d010502160478fa5001609ac008809505260a2c14784eb1ff201347bf8fe50bce02140c58362812b023c05781c71b2a3f5c6cb8019001600d41348f6906160bf41848ffb1f6e3c247e3812309ee00944d884e72395023e00582668107002c00880850581004e005826b00d600d405781c700720e5c11d828d052204cc01281a102460eb424b80130a3a095a040cf631fb63f5c91d8fd4809f09dc3698006807f079c0034039801600440468039007e013c15e8007010200bc60d40818022023401c803f009e126c042404f8dee1af494a8cbf0b6100fe008808d007200fc37086bd197e16c432f811b270a159201fc08d0072129404240398072004403680d5007e02f4062804f08be03940408007010600c404280ff0206023c9f58493093e305c2e38b5d031a0ddc1478f64811f01b408193eb0926127c60b8b5d06c206341bb81d5051e390c78f8fe2810b00c41b48fd68107004403686f70072035401f86bd17be20a43b583b90102001c02780e508be031405e80831daa04041498ff9051627a47bf4083819215f42d980cf031a18ea040c039009e0394008803f018a02f406a806d057a01341dc8291046a02747f2404f802200fc01c80d500da192c135804f000e0af437b86bd07721b542b88f691f22207c3f387b508a610f421f9206809f00fc135803905a500fe01c80d5002201b402782b1077100e632380391f9600e4008803f010202343a881d904c20e62040cfc70d2a126c252848f000e306cb818c16807f00e401f81db1f9101b60d5858a807f004432385ff0d2601ac01f806d011a063c0ec828d04c23f547eb8f7b089a0e0a036c6470bfe01ac01c806d031e0a34130829305623f5c7bd83cb1da101b61348f8a807f191c2ff806b007209540408f79017a023401f82990032016498b809b0f2604d4ba24039807e00e4960859b00d90206319830680db4a1c029c339034100e601f956b0c8e00e47ed900906023eea01cc03f2ad6014c01c8ffb06023eda01cc261017a02340e180ff01fa133c01c84da80a7076c0088647007e070c6c78d8d1fb2023c7eb92b7303e0e641678fd5011a02f4053844d01fa00e41c18ec680730b44818805505c1004600881ff00da063c4098039010207fc323404d84b22e1c7d58695200d00e6008806d007203941188084807300e400881ff04b600e402680850022001c15d8095022e07fcb248357015101360ff8085006a00442e4803900da063c6c18d811f3a043c7d28053033618942f685ef009a472c0bb809a809b0254041819b0b4e17bc026834e80a700442e480850072001c0ff806d00a6129c1c6810b0bd502a6a8f8fcc810b38ec01c8007057607fc036818f011900e60ff8053002200e40ed8084807300e4008806d03fe063c35a88128073014c01c884280db014c00881ff00da0cec042c6ab0103) (ReplayFast.packedGroup 6 0x1761428084808f00ac07f822b0452006c023803100ee1f34142805c80ef0a0436b405d8f9a27c4225827b06b6042a023c0ff003202c4003802b045608a400d814f03fe0064015801f01fe02c40038575045607ec114816700360174119804701bd017600c802b01fe02c4003822b04fa09d402e80991afa00c41ad8d8c80bb006413e81ff003e03fc2ba81fb02ce01740238fc480bb006c02081ff0032017400f80ff070215d40fd8167008e09f41c481c50aea1de40fa813304a6123406e88ae80bb03fc0b3931d0031012e0609196805703fc00c83810aea059c00d96e704d609bc05e964300561c9408b402b89a205d2012cfd901fa3f6a00fc24f003300ac13580192ece1cb400c801b00960ccc2cd8597008203fc115802b004a0a4c114828b047a0a3c12481c7003e02340fd81670efa1c4c2ae8563090201742ce85230df2027430093eb0a62077c6fc405d8aba158c018845b00ee030c003823f01ea1c14974402581fe08a400d804b04560244bea802b0492071c020802509ae00ac00d804b01fe08a41158091047a0a249ad97d52352006412481c703f6059c1ed813308de175c3bc81030b361c14291805d02c60682048c02b0036006407f804107b6175caa08249038e07ec114816701220a2428a809f0156157439640ab86520cc4429409f8afa0e42048c0ff045200ac025801f011a010412481c708de017e04e8fa11c8603e4769404b84ce00aa00cc02b04ce03fc115816704520234015824b04920734025826b003214bc07f824d039a00ac046822b03f608a40b3801b047e092c124804b016e02b412581c704d6024402f828b047a025c26885fd0a321c0ca9d833706a20b6a02fc09104d602dc268824b038e027c045805f0bfa14645eb84f480bf071c02f409f838e168c04bc21f0e590246056826b0032092c0e3809f01220a2404b409f815a092c0e3828b012f08f404b85a303c9025e04585fd0e061c7c3dc4091815a092c0e382a50e36022c02fc1f904a5012e0e3827b052611d402586af2c49012e191867f023100ae02f801b011a012c191867f0cfa11b42bb80ff02ce00ac26881cd001e079410f833726a5012e05680908057006c046805f012e012c07f822b0452027c0568281050a02ac29790bd005647c477c8eaf0b2641ea055c01b04de027eb7380e4812f03ec08980918d4a039202fc04b003e023424083c100be0aa416480ad012203240838097020a1d8c3b387e710460b7460d8b63184a48ac2b994d8812f023402f80ad0646024407880ff02ce003c1294091801e03fc0fd801b011a017c056832308fe15a4ba082c90452059c04b809f066602449a993b1077a019c0b0834f18d5027e07f81fb011a017c0568323013e11fa04bc0ff03f6023402f80ad064611fc04b809f8ba6175c62d409781fe017c13e81670666024c12981f505e9017e02f801b01ca023407f822901b2589202fc00f01fe006c0b380e52dce023412980f106461aec00d808d01fe059c07296e70456012c02f829504a603c419186831f323e148028f7313aa3eba02fc0ab01ca0a7c4fd805f077a4d4c3928f548097006c07f816706e6027c025809701ca0a8c14f89fb017a5b9c02f83bd07464d4a04bc0ad0592007c0468097020e027204bc04b011a02b419180ff03f611fc2b3856904de025a025c09f06e6006c00f808d01fe08a402580e50a9620e204fc3730036023407f8167013e043c1ba80e50ba61a942a596e702d60c8c7818115023315dc0f2821f128a045e0cf9352821f027c1b9801f00970b24143800f013a49140db815d091900ae81a8e8322163bac84e802b00960f1204fc09f06e6043c056800701fe08ac1378f931f2a1a147cb410f803603fc0b380e505460a7c4fd80bd2dce017c1de93530e4a40d41848f2482171cfc729820b205d041e0798322803f042c083801b015a007a085c0ff045608a400d852f200a4fc4727410781fe08ac00d8229284a0bac64f41039c2e36dc1858e0281ff023407f832d020e006c08180bd0202166c2cf80410cf60fc4084c569032e0d22083c32b01ff03fc2e9810081ff03fc081c5d7020301041eb40ff81fe010412e40ff8a764d4c02283d70b3603fc09c801b049e0bec164849881ff006c020825d07ae175c819853b26a6093c00680c70f46126207ec6851fb903ee239832281df08fc00340ed8c8217cc04540e18162001a02cc0590135032e065803081b712542548cb0819f001c17684a906d2198a065d0f906b60d6486f40c1a33e0d6c87340bb800e0bb424a812a816b06ac29d825e815f047c0f1812680671cec01940a9869e1de41c89198814f5c0c00340a1a87a183204ac58b009a129c0d5408585220392041c3dd024d020609b84ec80ff00bc358405d82aa01fa01cc11f0009006614e86cb000d005e00383231a8212540264013809a004424d84a5091e35042538007018a005433d82d88023031403680390022004c00b8084802300e4041806d0022013400382ed0952279c3318019057a08b47ae85c7001a3e8a009c00f0072079c04180c5002200642468133045a0174169801d0342004c040812330610176116848d012a1e641b24019818a01b40418039010a02f400c80a103ce0b9402e850b067a094c07a96e726121df202ec2e500ba1ba410c83a900d50286062806d0106))) (q (ReplayFast.packedGroup 6 0xef403a4051802600440b2802f01aa00ac02e808f009301c408d8e4680430074396871d0e36002c01780d500a2117c0d18021009207ac03b807301a60244196811e8093002c0e885dd001a46a2010c00b003a014422f80470e5a1c6c0088165004200ec0e8835310a50086005804700420e4404c82691b810086005804b003e0074028845f034607b46de934d01a607fc62d8031005e00440b280d500420124079832d06a601fa024c1290016012c00f802f002600440b280d5022a0cb4057806900660c7a010c04b03da0074005805108be03140238f13004209a41504047803a5144396871b00a5004e008816500260d4c03e8fc28027004c018404586ae31ba009c0131e6a00741b48fdb0026065c26b80110016059409c81231f663f0c7f08d8f05e20d5c02281ff1b823d8c27480dd0b863f5415981e9076a06ec7ee8f7b0f1a18c44c6401380220594009835718d1011603e80a280270074005805103fe0c4400780d5005e123402481ef00620da47ed8fe11ef6004c02c81e1008a3f743c887d11fb10116005800f00a2123400e80d5005e011402381b300ba004a03fcfcb01123f22019c01103be0b1a008c0110cc200cc03f85a90ae2166429880d5093e15fc40e933100224df43c5407f810a00cc59f857100620da44f5407581aa4f5416e4033806200bc0198b4f2f5e1632019c66100230044019807500fa01fc0198031010e0b145de408780624f7c0194085af5e00c203fc00f005e002c03f966d276204f429f914f0de601dc000407f8066077c071803080eb004401980750dda00c203ac03300ea01f61b4803080eb00c4019802f22d500ce01780b1001601d4019966d0a0e0354350849f2ab614ac92a882080670354350849f0ae200bc01980010c5e199421d82bf2cfa1cc438c803080eb00c4b71865b0cbe105a008c02f0022163427985a900bf15c4aa68030802300bc00890ce806700bc15980008023035406b800b006612042528010806700cc5648ad30ae25d640184033914e00c2017c57b010e093c01783870f0900be06a802f00fa52d4019402f810a021c017852b0a7201d402f859080eb01f404381ab0a7601d203ec087014e01f4017862e80fb029c03e802f0cad01f6053857b00fa01fa042c02f01c2093c04380a701aa021435086b1296a16a2042c0a7010a15ec043862f00fa195a042c0e1049e021c06a809d29f213cc29b807100ea021429d88670fc6504c1e080b4810b021c06a80e1013a53e43ac808501ae093c27980710a6e48d433281d70192120429580750a764b64a3985130b6603441b99479068e21d204ec7f50fbe205407083df049e021c06a809d09e614dc03893352826141c1e0853b016b4d34373809faa9214aa04ec7fb049e021c04f876b01aa01c49f340858e26021203ac6a101aa141c2b983c300ea1374373809c816314a4331807d098902b608d809b024a095a055c683065502a63418334814b1a0c19140178d06005a003c1bf000d028e05f800680ff01fc00340338066001a04fc345000d02761658006805f00bc00340998b6a001a048c1f1000d01ce0398006810f06740034037806e001a00ec01d000d0216051800680ef19d4003406ba98e001a02fc73b000d0176360800680b31abc003404b8cf2001a023c617000d011630e800680731a0c2974025a39603da00fc0010082006400f929504b9007e00c806d0003007c00080ad059a0094090801e804b00c40678fe08003007c056852f003e00e413c8283004a02b416480190036387470f9089239e42fc90591e50196441c90d879f0002480c8d597370616483201cc0450072007c0568007059a006425384a1092a12a40868d40807300e4022c019009900e6012801f015a001c16482cd05520064253810d049e00e4153837324da00c4003849509421ac424a84a1042a2cdc1ce87c10f8a4a3c06680a5178100e6133801e804b009400f827f003202b400382cd0072129c086824f017500960128031003e09fc00c80ad000e0b3401c84a7021a09f402082c9008a011c05d80070c4a129c24a84a103ea071402c81ab0032001428f811d0d622ed459b40478062007c13f8019015a001c1668039094e043424a84a10ba6173465a83690d61011602c8007094e006496580bb008a06ac2e68004808b006405d8007094e02d43128004804b00c400f827f003202b400382cd0072129c086827504fa071402082c9055207e40fb804500b200940d5852f069e012a022c04502a60472022c007095212541278605177e5d0c06d4039803e09d413e8041015a001c16482cd003209bc01c8087030a01140184039803e09bc13a827d015a001c1648019006201142e685f1071a006400f80ad000e09f413a826f0062011413f8041059200e43124045996a477c1ad910322021a148824039838a07e40fb80250a1e0ad408e80a88057075400340258be200e200fc019003e0404008808c803f174c2e6806a803303fc11580190162001c015805d07160b2402e8019008e02f4015801f01fe02c400380b9070208ac022809d00490116ae58159008a003c3334025806200941b481a480bb011c01580ff0456006c03b805d00be0b24143827b063a02747c78fe91fce3df4bb08ed280bf006c015805d00ee006402380ff017208ac114845f01ca08f4204829300bd) (q (ReplayFast.packedGroup 6 0x1e7401a4013802215c4aa6852b26aa141a006c00f04ca002c062800d032a0e840d0400d8062002c06280d5001e134438c800d002615d429d929504a64ba400c808101e21be437397ab0a5618bc29c80392cdd004e00880c9004602c402c8075009a18bc03f813901d5003600680d500160594009801f2c4a09b4137802905920f9406380448027003406a800f09a2002c2ba853b252a590c129801901025c7c392871f033e211c2b6816b00260e442ce81f5055e01cc0334013802a002c062800f04ca024c12582672856025a006c00f001a0354268800b02ca004c2ba853b252a590cb85971f04a6472c37a87250e3e1bcc0cf805700aa016c076801700fa213404b87030bde0d4c017401782ca05c41cb8357005d004e008800f0026003403480230016007c0588571244a19c440f804d1b420aa43f3800100fe05c404083f7033e239c015401384ca002c0ca81a1018a04e41688078802303540098011002e00849c4869880430044009801704ca196c0ca800b018a01e4064869f0df600842d4853908120dccae58129029a01940d5806d090200641c086b100d600e442d876f0e6e597c0b7808310ed005e00980210b52198c01f881d2662021c00b8698810f004c01085a90cc600440ca82e9291e1ac406480748023004c010801100610086009865b0042197c05940218026093c33180212ab6207c93080870d42004c33180590061021e009824f0cc6572c0948def0d3d021615a81b081071fdc03485ff0106119a009c01301a900d6b84943d0999009601a802481034d34b858001026d01fe0008019010100ae8058faf00564012020c01900820c92039c07d024900be7e48fcb005e3f32009c01300760df41ce87c12662005ea1e80308027004c039807f002e2cec04293891591021601d83bb0061005e018824f001e005c5dc803b0775005e12780e9002d01fe654824f160501ce00980731606001c0188981114e122c5c14073802601fc039803080ff00c4003962f167d01ce2bd800301660de40394003801e4ec400186f5003e0b5a000c0ab000101f6054800080f702940004077812a000200bc017000101d63ed800080e711ac000406f95e60002035d6c1000101963aa800080c71654000405f88ca000202ec39b00010166577800080a75ce40004051adda0002027cf3b0001012e98a80008093118400040478fda000201fd229000100ee15e8000807319ac00040378c9e0002019c64d000100be342800080571a4c0004027893a0002011c4a1000100862548000803f00e40004013803e004c656803127122ef411c8000803f00740108ca9195a007c0158b828043000405280210a72008c013807d062500aeae88030804f000415e8bb9276600c2011c0012e120292010c0071a9a0084b848bbc804301ec018401f80020af44c08ca9004632b200ec0070099004e00082bd2f0e00c2008c5a90d424b2434f40078002120402784a700da00e2000c01101aa001c000801f17be208440a8533003a1b9c009809f0002017c00fc0070022004c35081490d3e528401840078002004400e86e7261e0074009802f01aa003c010801f0902023c0888137067a01ac379800701cd007e00880010a6600743738013244e208440a801f2a921a7a00fc0010ae20354008922710424d440108013004e007cb8484cd029a60b4a3d888d0b5a01a401f813701de0d9a00fc0010ae2003c01080270056004c00e86f50de6002c06a8011244e2074a0185330cae10ec01880772b16563c00f84cd06e6524412180c909da4f1c09b402b8026008406a80110002003c2bc85030dfe4e8c26685ad001603540088001244e20849a8853302da22349118129026e01a403284ec804f000400892271042205429997ed00390086000801d0dce004c06a80b305be1712000c013005e00842e580b1032a004426285390db6007437380d500161bcc37a954910b6218c9988767004e057c0158373048606e4064970900ee181400097d1010100ae9eb8030804f00bc009801102ca0c7c0184021805e004c26280112f4a198a003c0070056022a00ec021003a1cb438d872f002600bc06a80d708be00cc01d8027000e01740478048804f035c010801d0e5e004c01780d5006e0acc02c81110092011c172801b004e0392023c021003a1cbc01b8059002600bc06a82b302220124023801102ca003401a809b015a005409b814306ae3cfc8b282ff231d012600881650092035201bc01d01ae117c396871b006600ec010800b0022059406a801f01a617741ab803700e2046c71f4037804200440b2800b003a035c22f872d0e3600cc01d8357008e06d40e984810b6e1c4c06a80ef009601bc71f80370135012e009802f0b5a1bdc35e87390e5218ec16086fb06ba06bc337866d0f521bac418403381ae008400e8c5b0e5e00c4a28800b0026004401780d50096007c02880d300a6047c019806900de049c37b8525026e21bc0ef937908b500ce00e945118b6008406b804b0e5e014406980530016007c023872d0aba158c018801102ca0354039815b006a4d34019809b1e2600de10e96d2806700bc0088165100e012c00980d5025200dc0318703006612cc3fe86f680e7047c093886f069e38fa029c481003a035c22f802f0016004c00880d500e20cb405e8115019203cc07881a10162) (ReplayFast.packedGroup 5 0xb011a00c401080270002002c016803100263f0a000c00d001602340058011049e001c010800f003e008c00480150062000415a8125000a17fc001801900f659b40748bc300262f2c6ae88670f960072001c2b5000500061278001002d000e0428251276204f4001801b25c6010a011c24f002e000400582b5003e0314007826503e5007e007801f0ebe572c13280550395007e127801100422f2c0128030802300c406a80110026007c0114003849e000a006c00b001a0084046400d801a00c2013c0131f3d00361dd800c804b5e1c006402380ba0032008c5710021008601d800c803f0de4006401d873e003200bc01d01a9004e1b4800d802200c400680d50046007c00b85e30026163402c955b09e620740ca933129e21e2a009c011003e003400b85e30d8a004cae5824302520dcc01e937d0f1621cc93095a30042099431e857d0b3203240284013803e00340094017801a007c00b858d0052004a00bc027004a04e40a0800d003e1b1406a803100b2005c279863d02be2db40304027801a007c2c180270053003400f80250272050436282650ccd009e00f8031001a550c2794025803e0354018800d034206640ca84f300b2163494a80412e3d007e0ee80110062035401180250052556c40e9331001e207c3f3801700b209940058573049e1c6400f80270c5e14aca60866500560314084402b8022002c0d083f70275009e008803101aa008c01280292ab620749988017004d00a6127802926fa02c2014c24f0db600c4259848b2a8614a2013c031032a1d7ca7880f30141009612780310b96016400b85072f5a191200bc0110ae210ec02440138af61e12002c0050032049a006c01100260034005808d0046005c0138573004a14b40108029081e1bec39187010c5e10ec018871900be014c03780470312064c0c883e307c21f943ff8033006e0684a9f812907925f04aee4029802214ac32b806300610096008800d0026005c013800b011a03142ba816500e209741e180290a5601dc7f986071b26161c01286f92f5600c2014d7630021009e00885c5081e141a00bc01100160234009800d2b9604a400b802100e2009c02585bd0891009e00586dd089100861c0806c802f0044ae5824306e60654005808d0046031413280170dba195c03c8039019257cc3fb88772ed200c200bc0112b96090c1b981950016031400682650df6005c2de864500f203240274017af4a0042009c011001a004c26297a50b95004e0088165001a201c0058571004e58c440e9331011a013403d8031002606540d0824306e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38137 : (runProg 6 (evenMask 217) (s38137,get4 s38137 0) p38137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h63 h64 h70 h78 h80 h87 h90 h93 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s38137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R (R Z7389 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z990,(R Z4684 u124 124),Z7835,Z990⟩,⟨Z1850,Z5375,Z1850,Z1850⟩,⟨Z2633,(R Z6570 u94 94),Z2633,Z2633⟩⟩,⟨⟨Z173,Z3974,Z7470,Z173⟩,⟨(R u87 Z1181 87),(R Z4855 u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2049,(R Z5503 u124 124),Z2049,Z2049⟩,⟨(R Z2834 u127 127),Z6814,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4207,Z7618,(R (R Z375 u6 6) u16 16)⟩,⟨(R u26 Z1314 26),Z4993,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2223 43),Z5757,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),(R (R Z7177 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4482 u102 102),(R Z7717 u64 64),(R Z613 u80 80)⟩,⟨Z1584,Z5249,Z1584,Z1584⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6246 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3464,(R (R Z7315 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,Z7411,(R u65 Z31 65)⟩,⟨Z1023,Z4747,Z1023,Z1023⟩,⟨Z1878,Z5398,Z1878,Z1878⟩,⟨Z2673,Z6674,Z2673,Z2673⟩⟩,⟨⟨Z191,Z4011,(R Z7503 u94 94),Z191⟩,⟨(R u87 Z1197 87),(R Z4877 u102 102),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2065,Z5674,Z2065,Z2065⟩,⟨Z2867,(R Z6851 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z437 65),Z4238,(R Z7646 u28 28),(R u65 Z437 65)⟩,⟨Z1388,Z5014,Z1388,Z1388⟩,⟨(R u107 Z2240 107),(R Z5783 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3186 126),(R Z7201 u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4528 u93 93),(R Z7749 u28 28),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1656,(R Z5269 u102 102),Z1656,Z1656⟩,⟨(R u113 Z2511 113),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3525,(R (R Z7335 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3811,Z7428,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1041,Z4789,Z1041,Z1041⟩,⟨(R u45 Z1904 45),(R Z5454 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2718 113),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u70 Z285 70),Z4054,Z7558,(R u70 Z285 70)⟩,⟨(R Z1223 u23 23),Z4925,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R Z2096 u102 102),(R Z5708 u93 93),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2883,(R Z6880 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z503 78),Z4288,Z7665,(R u78 Z503 78)⟩,⟨Z1410,Z5036,Z1410,Z1410⟩,⟨(R u107 Z2273 107),(R Z5818 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3310,(R Z7253 u28 28),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4564,(R Z7776 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,(R Z5295 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z6344,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3614,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R Z7449 u28 28),(R u65 Z127 65)⟩,⟨Z1110,(R Z4810 u124 124),Z1110,Z1110⟩,⟨(R Z2017 u47 47),Z5474,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u126 Z2778 126),Z6789,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4092 u102 102),(R (R Z7588 u28 28) u94 94),(R u87 Z334 87)⟩,⟨Z1241,Z4946,Z1241,Z1241⟩,⟨Z2178,(R (R Z5728 u93 93) u102 102),Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z7073 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4338 u102 102),(R (R Z7688 u28 28) u94 94),(R u107 Z558 107)⟩,⟨Z1477,Z5202,Z1477,Z1477⟩,⟨(R u109 Z2322 109),(R Z5863 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3392,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R Z957 u23 23),(R Z4612 u124 124),Z7804,(R Z957 u23 23)⟩,⟨(R u43 Z1801 43),(R Z5324 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2576 49),Z6462,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3656,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R (R Z7393 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z996,(R Z4700 u124 124),Z7840,Z996⟩,⟨Z1859,(R Z5379 u124 124),Z1859,Z1859⟩,⟨Z2643,(R Z6588 u94 94),Z2643,Z2643⟩⟩,⟨⟨Z177,Z3984,(R Z7478 u64 64),Z177⟩,⟨(R u87 Z1185 87),Z4861,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2053,(R Z5656 u93 93),Z2053,Z2053⟩,⟨Z2844,Z6822,Z2844,Z2844⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4213,Z7623,(R (R Z379 u6 6) u16 16)⟩,⟨(R u26 Z1324 26),Z4998,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2227 107),(R Z5763 u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7182 u16 16) u80 80),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z618,Z4496,(R Z7732 u64 64),Z618⟩,⟨(R u87 Z1603 87),Z5253,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2482 u110 110),(R (R (R Z6254 u16 16) u28 28) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3489,(R (R Z7321 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,Z7415,(R u1 Z37 1)⟩,⟨Z1027,Z4772,Z1027,Z1027⟩,⟨Z1882,(R Z5405 u124 124),Z1882,Z1882⟩,⟨(R Z2678 u124 124),Z6690,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4019 u102 102),Z7520,(R u1 Z206 1)⟩,⟨Z1201,Z4883,Z1201,Z1201⟩,⟨Z2069,(R Z5682 u102 102),Z2069,Z2069⟩,⟨Z2871,(R (R Z6855 u64 64) u94 94),Z2871,Z2871⟩⟩,⟨⟨Z459,Z4254,(R (R Z7651 u28 28) u64 64),Z459⟩,⟨Z1392,(R Z5018 u124 124),Z1392,Z1392⟩,⟨(R u43 Z2244 43),(R Z5792 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7229 u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4536 u93 93),(R Z7757 u28 28),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5273,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2515 113),Z6302,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3551,(R (R Z7339 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R Z7433 u64 64),Z88⟩,⟨(R u87 Z1071 87),Z4793,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1939 u102 102),(R Z5458 u93 93),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2731,(R (R Z6774 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z300,Z4063,(R Z7569 u94 94),Z300⟩,⟨(R u87 Z1228 87),(R Z4929 u102 102),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2100,(R Z5712 u93 93),Z2100,Z2100⟩,⟨Z2887,(R (R Z7055 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u43 Z519 43),Z4300,Z7673,(R u43 Z519 43)⟩,⟨Z1445,Z5043,Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R (R Z5825 u102 102) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,(R Z7258 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R Z7782 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z5303,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z6364 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3618,(R (R (R Z7357 u16 16) u28 28) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R Z7454 u94 94),Z141⟩,⟨(R u70 Z1127 70),(R Z4841 u102 102),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2022 u47 47),(R Z5478 u124 124),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2790,Z6794,Z2790,Z2790⟩⟩,⟨⟨Z341,Z4106,(R Z7597 u94 94),Z341⟩,⟨Z1246,Z4954,Z1246,Z1246⟩,⟨Z2201,(R Z5734 u93 93),Z2201,Z2201⟩,⟨Z2949,Z7103,Z2949,Z2949⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4348,(R Z7694 u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u26 Z1520 26),Z5210,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2326 109),Z5984,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3397,(R (R Z7301 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R u87 Z967 87),(R Z4632 u102 102),Z7809,(R u87 Z967 87)⟩,⟨(R u107 Z1818 107),Z5357,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),Z6474,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3674,(R (R Z7373 u16 16) u80 80),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7398,(R u65 Z23 65)⟩,⟨Z1005,Z4735,(R Z7845 u64 64),Z1005⟩,⟨Z1864,Z5385,Z1864,Z1864⟩,⟨Z2648,Z6610,Z2648,Z2648⟩⟩,⟨⟨Z183,Z4002,Z7484,Z183⟩,⟨(R u87 Z1189 87),(R Z4865 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2057,(R (R Z5660 u93 93) u124 124),Z2057,Z2057⟩,⟨Z2852,(R Z6830 u94 94),Z2852,Z2852⟩⟩,⟨⟨Z386,Z4218,(R Z7633 u28 28),Z386⟩,⟨Z1360,(R (R Z5004 u93 93) u102 102),Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z5769,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7190,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4504 u124 124),(R (R Z7736 u28 28) u94 94),(R u45 Z637 45)⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z5259 u93 93),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R Z2486 u80 80),(R (R Z6265 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3500,(R (R Z7326 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,Z7419,(R u1 Z44 1)⟩,⟨Z1031,(R Z4776 u102 102),Z1031,Z1031⟩,⟨Z1886,(R Z5443 u93 93),Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R Z6747 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4031,(R Z7532 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1215,Z4889,Z1215,Z1215⟩,⟨Z2082,Z5688,Z2082,Z2082⟩,⟨Z2875,Z6864,Z2875,Z2875⟩⟩,⟨⟨(R u26 Z475 26),(R Z4270 u93 93),(R Z7655 u94 94),(R u26 Z475 26)⟩,⟨Z1398,Z5024,Z1398,Z1398⟩,⟨(R u43 Z2248 43),(R Z5799 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7239 u94 94),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4540 u93 93),(R Z7764 u28 28),(R Z772 u80 80)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5281,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2519 113),(R Z6314 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3578,(R (R (R Z7343 u16 16) u28 28) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3828,Z7438,(R u1 Z101 1)⟩,⟨Z1096,Z4801,Z1096,Z1096⟩,⟨(R Z1965 u6 6),Z5464,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2750,Z6779,Z2750,Z2750⟩⟩,⟨⟨Z315,(R Z4078 u93 93),Z7573,Z315⟩,⟨(R u87 Z1232 87),Z4933,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5718 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2891,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z542 107),(R Z4326 u93 93),(R Z7677 u64 64),(R u107 Z542 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5051 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2307 45),Z5838,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3327,(R (R Z7264 u64 64) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z922,(R Z4580 u124 124),(R Z7787 u94 94),Z922⟩,⟨Z1772,(R Z5316 u93 93),Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R Z6416 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z159,Z3881,(R Z7459 u94 94),Z159⟩,⟨(R u70 Z1140 70),Z4845,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2029,(R (R Z5485 u102 102) u124 124),Z2029,Z2029⟩,⟨(R Z2810 u23 23),Z6802,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),Z4189,(R Z7601 u94 94),(R u87 Z345 87)⟩,⟨(R u26 Z1261 26),(R Z4958 u102 102),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2205,(R (R Z5740 u93 93) u124 124),Z2205,Z2205⟩,⟨(R u26 Z2962 26),(R Z7139 u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4356,(R Z7699 u94 94),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5214 u102 102),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2331 45),(R Z6028 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R (R Z7305 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z971,Z4656,(R Z7814 u64 64),Z971⟩,⟨(R u107 Z1830 107),(R Z5364 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z6482,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3680,(R (R Z7380 u16 16) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,Z7403,(R u65 Z27 65)⟩,⟨Z1017,Z4742,Z1017,Z1017⟩,⟨Z1873,(R Z5391 u102 102),Z1873,Z1873⟩,⟨Z2664,Z6634,Z2664,Z2664⟩⟩,⟨⟨Z187,(R Z4006 u93 93),(R Z7492 u94 94),Z187⟩,⟨(R u87 Z1193 87),Z4871,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2061,Z5667,Z2061,Z2061⟩,⟨(R Z2861 u64 64),(R (R Z6847 u28 28) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u70 Z395 70),Z4230,Z7641,(R u70 Z395 70)⟩,⟨(R Z1383 u28 28),(R Z5008 u93 93),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2236 107),Z5775,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7194,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4520 u93 93),(R Z7742 u28 28),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5263 u93 93),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6274 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3512,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R Z7424 u28 28),(R u65 Z64 65)⟩,⟨Z1036,Z4780,Z1036,Z1036⟩,⟨Z1890,Z5447,Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4037 u124 124),Z7541,(R u78 (R u70 Z275 70) 78)⟩,⟨Z1219,(R Z4895 u124 124),Z1219,Z1219⟩,⟨Z2092,(R Z5695 u124 124),Z2092,Z2092⟩,⟨Z2879,Z6870,Z2879,Z2879⟩⟩,⟨⟨(R u78 Z492 78),Z4274,Z7661,(R u78 Z492 78)⟩,⟨Z1404,(R Z5030 u102 102),Z1404,Z1404⟩,⟨(R u43 Z2252 43),Z5807,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7246,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z776,Z4556,(R Z7771 u94 94),Z776⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5287 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),Z6328,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3599,(R (R Z7348 u16 16) u80 80),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R (R Z7444 u28 28) u94 94),(R u65 Z117 65)⟩,⟨Z1102,(R Z4805 u102 102),Z1102,Z1102⟩,⟨Z1996,Z5468,Z1996,Z1996⟩,⟨(R u126 Z2769 126),(R Z6784 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z330,Z4084,(R Z7578 u28 28),Z330⟩,⟨(R u87 Z1236 87),Z4942,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2155,(R (R Z5722 u93 93) u124 124),Z2155,Z2155⟩,⟨(R u49 Z2902 49),(R (R Z7066 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4331,Z7682,(R u107 Z551 107)⟩,⟨Z1467,Z5198,Z1467,Z1467⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z5847 u124 124),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3339,(R (R Z7293 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z932,Z4608,(R (R Z7793 u64 64) u94 94),Z932⟩,⟨Z1781,Z5320,Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z6454 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,(R (R (R Z7365 u16 16) u80 80) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z165,Z3885,Z7466,Z165⟩,⟨(R u87 Z1177 87),(R (R Z4851 u93 93) u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2044,Z5494,Z2044,Z2044⟩,⟨(R u87 Z2820 87),(R Z6809 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z359,Z4194,(R Z7611 u64 64),Z359⟩,⟨(R Z1304 u90 90),Z4962,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),(R Z5753 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R Z7151 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z605,Z4474,(R (R Z7704 u64 64) u94 94),Z605⟩,⟨(R u63 Z1576 63),Z5218,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3439,(R (R (R Z7310 u16 16) u28 28) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u87 Z981 87),Z4674,(R Z7826 u64 64),(R u87 Z981 87)⟩,⟨Z1841,(R Z5369 u93 93),Z1841,Z1841⟩,⟨(R u113 Z2616 113),Z6528,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3686,(R (R Z7385 u16 16) u80 80),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R (R Z7390 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z992,Z4694,(R Z7836 u64 64),Z992⟩,⟨Z1853,Z5376,Z1853,Z1853⟩,⟨Z2636,(R Z6572 u94 94),Z2636,Z2636⟩⟩,⟨⟨Z174,Z3975,(R Z7473 u64 64),Z174⟩,⟨(R u87 Z1182 87),(R (R Z4856 u93 93) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2050,(R Z5653 u93 93),Z2050,Z2050⟩,⟨Z2840,(R Z6817 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z376 u6 6),Z4208,Z7619,(R Z376 u6 6)⟩,⟨(R u26 Z1315 26),(R Z4994 u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2224 43),(R Z5758 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4484 u102 102),(R Z7722 u64 64),(R Z614 u80 80)⟩,⟨(R u63 Z1585 63),(R Z5250 u102 102),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6248 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3465,(R (R Z7318 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7412,(R u65 Z32 65)⟩,⟨Z1024,(R Z4748 u124 124),Z1024,Z1024⟩,⟨Z1879,(R Z5400 u124 124),Z1879,Z1879⟩,⟨(R Z2675 u124 124),Z6678,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z192,Z4012,Z7507,Z192⟩,⟨(R u87 Z1198 87),(R Z4878 u102 102),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2066,Z5676,Z2066,Z2066⟩,⟨Z2868,(R Z6852 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z440 65),Z4240,(R Z7647 u28 28),(R u65 Z440 65)⟩,⟨Z1389,Z5015,Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R Z5789 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3189 126),Z7220,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z724,(R Z4530 u93 93),(R (R Z7753 u28 28) u64 64),Z724⟩,⟨Z1658,Z5270,Z1658,Z1658⟩,⟨(R u113 Z2512 113),Z6296,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3534,(R (R Z7336 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,Z7429,(R u65 Z69 65)⟩,⟨(R Z1063 u23 23),Z4790,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1930 109),(R Z5455 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4056,(R Z7560 u64 64),(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1225 u23 23),(R Z4926 u93 93),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R Z2097 u102 102),(R (R Z5709 u93 93) u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2884,(R Z6882 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R Z509 u90 90),Z4294,(R Z7666 u64 64),(R Z509 u90 90)⟩,⟨Z1411,Z5038,Z1411,Z1411⟩,⟨(R u107 Z2275 107),(R Z5819 u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7255 u28 28),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4566,(R Z7777 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,Z5298,Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R Z6348 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3615,(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R Z7451 u28 28),(R u65 Z128 65)⟩,⟨Z1113,(R Z4838 u93 93),Z1113,Z1113⟩,⟨(R Z2018 u47 47),Z5475,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2783 u102 102),Z6790,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z335,Z4096,(R Z7589 u28 28),Z335⟩,⟨Z1242,Z4947,Z1242,Z1242⟩,⟨Z2179,(R (R (R Z5729 u93 93) u102 102) u124 124),Z2179,Z2179⟩,⟨(R u113 Z2937 113),Z7077,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z559,(R Z4340 u102 102),(R Z7689 u28 28),Z559⟩,⟨Z1478,Z5203,Z1478,Z1478⟩,⟨(R u109 Z2323 109),Z5972,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3393,(R (R (R Z7298 u16 16) u80 80) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R Z958 u23 23),(R Z4626 u102 102),Z7805,(R Z958 u23 23)⟩,⟨(R u43 Z1802 43),(R Z5352 u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2578 49),Z6466,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3660,(R (R Z7370 u16 16) u80 80),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z999,(R Z4710 u124 124),(R Z7841 u64 64),Z999⟩,⟨Z1861,(R Z5382 u102 102),Z1861,Z1861⟩,⟨Z2645,(R Z6596 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z178,Z3989,Z7479,Z178⟩,⟨(R u87 Z1186 87),Z4862,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2054,(R Z5657 u93 93),Z2054,Z2054⟩,⟨Z2846,Z6824,Z2846,Z2846⟩⟩,⟨⟨(R u70 Z380 70),Z4214,(R Z7626 u64 64),(R u70 Z380 70)⟩,⟨(R u26 Z1325 26),(R Z4999 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2228 107),(R Z5764 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7183 u16 16) u80 80),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4498,(R (R Z7733 u28 28) u94 94),(R u45 Z631 45)⟩,⟨Z1604,Z5254,Z1604,Z1604⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R (R Z6256 u16 16) u28 28) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3491,(R (R (R Z7322 u16 16) u28 28) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,Z7416,(R u1 Z38 1)⟩,⟨Z1028,(R Z4773 u93 93),Z1028,Z1028⟩,⟨Z1883,Z5408,Z1883,Z1883⟩,⟨(R Z2679 u124 124),(R Z6708 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4020 u102 102),(R (R Z7522 u28 28) u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1212,Z4884,Z1212,Z1212⟩,⟨Z2072,(R Z5683 u102 102),Z2072,Z2072⟩,⟨Z2872,Z6858,Z2872,Z2872⟩⟩,⟨⟨(R u26 Z462 26),Z4256,(R Z7652 u94 94),(R u26 Z462 26)⟩,⟨Z1393,(R Z5021 u102 102),Z1393,Z1393⟩,⟨(R u43 Z2245 43),(R (R Z5793 u102 102) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7230,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4537 u93 93),(R (R Z7758 u28 28) u64 64),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1673 u94 94),(R Z5274 u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2516 113),Z6304,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,(R (R Z7340 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R Z7434 u28 28),(R u1 Z89 1)⟩,⟨(R u87 Z1072 87),Z4794,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1944,(R Z5459 u93 93),Z1944,Z1944⟩,⟨Z2734,(R (R Z6775 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z305,Z4064,Z7570,Z305⟩,⟨(R u87 Z1229 87),Z4930,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2101 u102 102),(R Z5713 u93 93),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2888,(R (R Z7056 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u43 Z521 43),(R Z4304 u124 124),Z7674,(R u43 Z521 43)⟩,⟨Z1447,(R Z5044 u124 124),Z1447,Z1447⟩,⟨(R u45 Z2300 45),(R Z5828 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3321,(R Z7259 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z894 26),Z4574,(R Z7783 u94 94),(R u26 Z894 26)⟩,⟨Z1754,(R Z5304 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,(R (R (R Z7358 u16 16) u28 28) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z150,Z3868,(R Z7455 u94 94),Z150⟩,⟨(R u70 Z1131 70),Z4842,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2023,(R Z5481 u102 102),Z2023,Z2023⟩,⟨(R u63 Z2795 63),(R Z6797 u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u87 Z342 87),Z4108,(R Z7598 u94 94),(R u87 Z342 87)⟩,⟨Z1247,(R Z4955 u93 93),Z1247,Z1247⟩,⟨(R Z2202 u110 110),(R (R Z5735 u93 93) u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u26 Z2950 26),(R Z7106 u64 64),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z587 u16 16),Z4350,(R Z7695 u28 28),(R Z587 u16 16)⟩,⟨Z1521,(R Z5211 u93 93),Z1521,Z1521⟩,⟨(R u109 Z2327 109),(R Z5994 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3399,(R (R Z7302 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u87 Z968 87),(R Z4636 u102 102),Z7810,(R u87 Z968 87)⟩,⟨(R u107 Z1819 107),Z5358,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z6476,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,(R (R Z7375 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,Z7399,(R u65 Z24 65)⟩,⟨Z1008,Z4736,(R Z7847 u64 64),Z1008⟩,⟨Z1866,Z5386,Z1866,Z1866⟩,⟨Z2651,Z6614,Z2651,Z2651⟩⟩,⟨⟨Z184,Z4003,(R Z7485 u64 64),Z184⟩,⟨(R u87 Z1190 87),(R Z4868 u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2058,Z5663,Z2058,Z2058⟩,⟨Z2853,(R (R Z6839 u28 28) u94 94),Z2853,Z2853⟩⟩,⟨⟨Z389,Z4220,(R Z7634 u94 94),Z389⟩,⟨Z1371,(R Z5005 u93 93),Z1371,Z1371⟩,⟨(R u107 Z2233 107),Z5770,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,Z7191,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z638 45),(R Z4514 u93 93),(R (R Z7737 u28 28) u94 94),(R u45 Z638 45)⟩,⟨Z1625,(R (R Z5260 u93 93) u102 102),Z1625,Z1625⟩,⟨(R u49 Z2495 49),(R (R Z6266 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3501,(R (R Z7327 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z7421,(R u1 Z45 1)⟩,⟨Z1032,Z4777,Z1032,Z1032⟩,⟨Z1887,Z5444,Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R Z6755 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4032,(R Z7534 u94 94),(R u65 Z231 65)⟩,⟨Z1216,Z4890,Z1216,Z1216⟩,⟨Z2083,Z5689,Z2083,Z2083⟩,⟨Z2876,Z6865,Z2876,Z2876⟩⟩,⟨⟨(R Z481 u14 14),(R Z4271 u93 93),(R Z7656 u94 94),(R Z481 u14 14)⟩,⟨Z1399,Z5025,Z1399,Z1399⟩,⟨(R u43 Z2249 43),Z5802,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7240,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4542 u93 93) u124 124),(R (R Z7765 u28 28) u64 64),(R Z773 u80 80)⟩,⟨Z1678,(R Z5282 u124 124),Z1678,Z1678⟩,⟨(R u113 Z2520 113),(R Z6316 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3579,(R (R (R Z7344 u16 16) u80 80) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,Z7440,(R u1 Z104 1)⟩,⟨Z1097,(R Z4802 u93 93),Z1097,Z1097⟩,⟨(R Z1966 u6 6),(R Z5465 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2756 u62 62),Z6780,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4079 u93 93),Z7574,(R Z321 u23 23)⟩,⟨(R u87 Z1233 87),(R Z4934 u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5719 u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2892,(R (R Z7060 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u107 Z545 107),(R Z4328 u93 93),Z7678,(R u107 Z545 107)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5193,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2309 45),Z5839,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3328,Z7270,Z3328,Z3328⟩⟩,⟨⟨Z928,(R Z4592 u102 102),(R Z7788 u94 94),Z928⟩,⟨(R Z1778 u102 102),Z5317,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,(R (R (R Z7362 u16 16) u80 80) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z160,Z3882,(R (R Z7460 u64 64) u94 94),Z160⟩,⟨(R Z1143 u94 94),(R Z4846 u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2032,Z5488,Z2032,Z2032⟩,⟨Z2816,Z6803,Z2816,Z2816⟩⟩,⟨⟨(R u87 Z346 87),Z4190,(R Z7603 u94 94),(R u87 Z346 87)⟩,⟨Z1296,Z4959,Z1296,Z1296⟩,⟨(R Z2206 u110 110),(R Z5743 u93 93),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 Z2978 126),(R Z7141 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4358 u124 124),(R Z7700 u94 94),(R (R Z591 u16 16) u28 28)⟩,⟨Z1572,Z5215,Z1572,Z1572⟩,⟨(R u45 Z2334 45),(R (R Z6108 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3434,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z972,Z4658,Z7819,Z972⟩,⟨Z1833,(R (R Z5365 u93 93) u102 102),Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z6486,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3682,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,Z7406,(R u65 Z28 65)⟩,⟨Z1018,(R Z4743 u102 102),Z1018,Z1018⟩,⟨Z1874,(R Z5392 u102 102),Z1874,Z1874⟩,⟨Z2666,(R Z6652 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z188,(R Z4007 u93 93),Z7496,Z188⟩,⟨(R u87 Z1194 87),Z4872,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2062,Z5668,Z2062,Z2062⟩,⟨(R Z2864 u64 64),(R Z6848 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z404 u80 80),Z4232,(R Z7642 u64 64),(R Z404 u80 80)⟩,⟨(R Z1384 u28 28),(R (R Z5009 u93 93) u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2237 107),(R Z5776 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7196,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4522 u93 93) u102 102),(R Z7743 u28 28),(R u109 Z657 109)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5264 u93 93),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6276 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3517,(R (R Z7332 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,(R Z7425 u94 94),(R u65 Z65 65)⟩,⟨Z1037,(R Z4781 u124 124),Z1037,Z1037⟩,⟨(R u45 Z1892 45),Z5448,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 Z276 70),(R Z4038 u124 124),Z7542,(R u70 Z276 70)⟩,⟨Z1220,(R Z4898 u124 124),Z1220,Z1220⟩,⟨Z2093,Z5698,Z2093,Z2093⟩,⟨Z2880,Z6874,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z496 78),Z4275,Z7662,(R u78 Z496 78)⟩,⟨Z1407,(R Z5031 u102 102),Z1407,Z1407⟩,⟨(R u107 Z2269 107),(R Z5808 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3304 126),(R Z7247 u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4558 u102 102),(R Z7772 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5288 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),Z6332,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3601,(R (R Z7349 u16 16) u80 80),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R Z7445 u28 28),(R u65 Z118 65)⟩,⟨Z1104,Z4806,Z1104,Z1104⟩,⟨Z2003,Z5469,Z2003,Z2003⟩,⟨(R u126 Z2771 126),Z6785,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z331,Z4085,(R Z7579 u94 94),Z331⟩,⟨(R u87 Z1237 87),Z4943,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2175,(R (R Z5725 u93 93) u102 102),Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4332,Z7683,(R u107 Z554 107)⟩,⟨Z1468,Z5199,Z1468,Z1468⟩,⟨(R u109 Z2319 109),Z5853,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R (R Z7294 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z933 u90 90),(R Z4609 u124 124),(R (R Z7796 u64 64) u94 94),(R Z933 u90 90)⟩,⟨(R Z1782 u102 102),Z5321,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2558 113),(R Z6456 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3652,(R (R (R Z7366 u16 16) u80 80) u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z166,Z3886,(R Z7467 u64 64),Z166⟩,⟨(R u87 Z1178 87),(R Z4852 u93 93),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2046,Z5495,Z2046,Z2046⟩,⟨(R u87 Z2823 87),Z6811,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z360,Z4196,Z7612,Z360⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z4963 u124 124),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2216 43),Z5754,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7173 u16 16) u80 80),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z607,Z4476,Z7708,Z607⟩,⟨Z1578,(R Z5219 u124 124),Z1578,Z1578⟩,⟨Z2435,(R (R Z6236 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3460,(R (R (R Z7311 u16 16) u80 80) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z982,Z4676,(R Z7831 u64 64),Z982⟩,⟨Z1843,(R (R Z5370 u93 93) u124 124),Z1843,Z1843⟩,⟨(R u113 Z2617 113),(R Z6532 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3688,(R (R Z7386 u16 16) u80 80),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3712,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u1 Z8 1)⟩,⟨Z993,Z4696,Z7837,Z993⟩,⟨Z1856,Z5377,Z1856,Z1856⟩,⟨Z2639,(R Z6580 u94 94),Z2639,Z2639⟩⟩,⟨⟨Z175,Z3976,Z7474,Z175⟩,⟨(R u87 Z1183 87),Z4859,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2051,(R Z5654 u93 93),Z2051,Z2051⟩,⟨Z2841,(R Z6819 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R Z4210 u93 93),Z7620,(R (R Z377 u6 6) u16 16)⟩,⟨(R u26 Z1316 26),Z4996,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5761 u102 102),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7179 u16 16) u80 80) u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z616 u80 80),Z4488,(R Z7726 u64 64),(R Z616 u80 80)⟩,⟨(R u63 Z1588 63),Z5251,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6250 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3467,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7413 u28 28),(R u65 Z34 65)⟩,⟨Z1025,Z4768,Z1025,Z1025⟩,⟨Z1880,Z5403,Z1880,Z1880⟩,⟨(R Z2676 u124 124),(R Z6685 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z193,Z4015,Z7508,Z193⟩,⟨(R u87 Z1199 87),(R Z4879 u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2067,(R Z5677 u124 124),Z2067,Z2067⟩,⟨Z2869,(R Z6853 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z446 65),(R Z4242 u124 124),(R Z7648 u28 28),(R u65 Z446 65)⟩,⟨Z1390,Z5016,Z1390,Z1390⟩,⟨Z2242,(R Z5790 u102 102),Z2242,Z2242⟩,⟨(R u126 Z3195 126),(R Z7226 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4532 u93 93),(R Z7754 u28 28),(R (R Z746 u16 16) u47 47)⟩,⟨Z1660,Z5271,Z1660,Z1660⟩,⟨(R u113 Z2513 113),Z6298,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,(R (R Z7337 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,Z7430,(R u65 Z70 65)⟩,⟨(R Z1064 u23 23),(R Z4791 u102 102),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5456 u93 93) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4061,Z7567,(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1226 u23 23),Z4927,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R Z2098 u102 102),(R Z5710 u93 93),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2885,(R (R Z7053 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z512,Z4296,Z7667,Z512⟩,⟨Z1412,(R Z5039 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2277 107),(R Z5823 u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3317,(R (R Z7256 u28 28) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R Z7779 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1743,Z5299,Z1743,Z1743⟩,⟨(R u49 Z2530 49),Z6354,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3616,(R (R (R Z7354 u16 16) u28 28) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R (R Z7452 u28 28) u64 64),(R u65 Z130 65)⟩,⟨(R Z1121 u6 6),Z4839,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z2020 u47 47),Z5476,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2787,(R Z6792 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z336 87),Z4102,(R Z7593 u28 28),(R u87 Z336 87)⟩,⟨Z1244,Z4948,Z1244,Z1244⟩,⟨Z2195,(R Z5732 u93 93),Z2195,Z2195⟩,⟨Z2942,Z7078,Z2942,Z2942⟩⟩,⟨⟨Z565,Z4344,(R Z7691 u28 28),Z565⟩,⟨Z1483,Z5204,Z1483,Z1483⟩,⟨(R u109 Z2324 109),Z5976,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3394,(R (R Z7299 u16 16) u80 80),Z3394,Z3394⟩⟩,⟨⟨(R Z959 u23 23),(R Z4628 u102 102),(R Z7807 u64 64),(R Z959 u23 23)⟩,⟨Z1807,Z5353,Z1807,Z1807⟩,⟨(R u49 Z2579 49),Z6468,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3671,(R (R Z7371 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z1001,(R Z4712 u124 124),(R Z7842 u64 64),Z1001⟩,⟨Z1862,Z5383,Z1862,Z1862⟩,⟨Z2646,(R (R Z6600 u64 64) u94 94),Z2646,Z2646⟩⟩,⟨⟨Z179,Z3990,Z7480,Z179⟩,⟨(R u87 Z1187 87),Z4863,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2055,(R Z5658 u93 93),Z2055,Z2055⟩,⟨Z2847,Z6825,Z2847,Z2847⟩⟩,⟨⟨(R u70 Z382 70),Z4215,Z7628,(R u70 Z382 70)⟩,⟨(R u26 Z1326 26),(R Z5002 u93 93),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2229 107),(R (R Z5765 u102 102) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3076 u28 28),(R (R Z7186 u16 16) u80 80),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u45 Z633 45),Z4500,(R (R Z7734 u28 28) u94 94),(R u45 Z633 45)⟩,⟨(R u87 Z1606 87),(R Z5255 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R (R Z6258 u16 16) u80 80) u94 94),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3496,(R (R (R Z7323 u16 16) u80 80) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,Z7417,(R u1 Z39 1)⟩,⟨Z1029,Z4774,Z1029,Z1029⟩,⟨Z1884,(R Z5409 u124 124),Z1884,Z1884⟩,⟨(R Z2680 u124 124),(R (R Z6732 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4023,(R Z7526 u28 28),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1213,Z4885,Z1213,Z1213⟩,⟨Z2080,(R (R Z5684 u102 102) u124 124),Z2080,Z2080⟩,⟨Z2873,Z6859,Z2873,Z2873⟩⟩,⟨⟨(R u26 Z469 26),Z4268,(R Z7653 u94 94),(R u26 Z469 26)⟩,⟨Z1394,Z5022,Z1394,Z1394⟩,⟨(R u43 Z2246 43),Z5797,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7234,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4538 u93 93),(R Z7759 u28 28),(R Z750 u47 47)⟩,⟨(R (R Z1674 u80 80) u94 94),Z5279,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2517 113),Z6308,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,(R (R Z7341 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R Z7435 u94 94),(R u1 Z91 1)⟩,⟨(R Z1093 u93 93),Z4795,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1955,(R Z5460 u93 93),Z1955,Z1955⟩,⟨Z2737,(R (R Z6777 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z307,Z4074,Z7571,Z307⟩,⟨(R u87 Z1230 87),Z4931,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5714 u93 93) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,(R (R Z7057 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u43 Z522 43),Z4322,Z7675,(R u43 Z522 43)⟩,⟨Z1456,Z5047,Z1456,Z1456⟩,⟨(R u45 Z2301 45),(R (R Z5829 u102 102) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3322,(R Z7260 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z906,Z4576,(R Z7784 u94 94),Z906⟩,⟨Z1755,(R Z5307 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6400 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,(R (R (R Z7359 u16 16) u28 28) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z152,Z3875,(R Z7456 u94 94),Z152⟩,⟨(R u70 Z1133 70),Z4843,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2025,(R Z5483 u102 102),Z2025,Z2025⟩,⟨(R u63 Z2801 63),Z6798,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4110 u124 124),(R Z7599 u94 94),(R u87 Z343 87)⟩,⟨Z1253,Z4956,Z1253,Z1253⟩,⟨(R Z2203 u110 110),(R Z5738 u93 93),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2960,(R Z7109 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4352,(R (R Z7696 u28 28) u64 64),(R (R Z588 u16 16) u28 28)⟩,⟨(R u26 Z1524 26),Z5212,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5996 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3412,(R (R Z7303 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4640 u102 102) u124 124),Z7812,(R u87 Z969 87)⟩,⟨(R u107 Z1827 107),(R Z5360 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z6478,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3677,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7401 u28 28),(R u65 Z25 65)⟩,⟨(R Z1014 u28 28),(R Z4740 u93 93),(R Z7850 u64 64),(R Z1014 u28 28)⟩,⟨Z1867,(R Z5387 u124 124),Z1867,Z1867⟩,⟨Z2660,Z6618,Z2660,Z2660⟩⟩,⟨⟨Z185,Z4004,(R Z7488 u64 64),Z185⟩,⟨(R u87 Z1191 87),Z4869,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2059,(R Z5664 u102 102),Z2059,Z2059⟩,⟨Z2856,(R Z6843 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u70 Z391 70),(R Z4224 u102 102),Z7635,(R u70 Z391 70)⟩,⟨(R Z1381 u28 28),(R Z5006 u93 93),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2234 107),(R Z5771 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7192 u28 28),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4516 u93 93),(R (R Z7739 u28 28) u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1627,(R Z5261 u93 93),Z1627,Z1627⟩,⟨(R u49 Z2505 49),(R (R Z6270 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,(R (R Z7328 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3794,(R Z7422 u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1033,Z4778,Z1033,Z1033⟩,⟨Z1888,Z5445,Z1888,Z1888⟩,⟨(R u49 Z2694 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4034,(R Z7535 u94 94),(R u65 Z233 65)⟩,⟨Z1217,(R Z4891 u124 124),Z1217,Z1217⟩,⟨Z2084,Z5693,Z2084,Z2084⟩,⟨Z2877,(R Z6868 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z486 78),(R Z4272 u93 93),(R Z7658 u94 94),(R u78 Z486 78)⟩,⟨Z1401,(R Z5026 u124 124),Z1401,Z1401⟩,⟨(R u43 Z2250 43),Z5803,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7241,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4544 u93 93) u124 124),(R (R Z7767 u28 28) u64 64),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5285 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z6318,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,(R (R Z7345 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,Z7442,(R u65 Z115 65)⟩,⟨Z1099,Z4803,Z1099,Z1099⟩,⟨(R Z1967 u6 6),Z5466,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2757,Z6781,Z2757,Z2757⟩⟩,⟨⟨Z328,(R Z4080 u93 93),Z7576,Z328⟩,⟨(R u87 Z1234 87),Z4937,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5720 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,(R (R Z7062 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z547 107),Z4329,Z7679,(R u107 Z547 107)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5196,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2310 45),(R Z5840 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3335,(R Z7271 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z930 u90 90),Z4600,(R (R Z7790 u64 64) u94 94),(R Z930 u90 90)⟩,⟨(R Z1779 u102 102),Z5318,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2555 113),Z6434,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,(R (R (R Z7363 u16 16) u80 80) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z161,Z3883,Z7463,Z161⟩,⟨(R u87 Z1175 87),(R Z4849 u93 93),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2038,Z5489,Z2038,Z2038⟩,⟨(R u87 Z2817 87),Z6806,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z348,Z4191,(R (R Z7604 u64 64) u94 94),Z348⟩,⟨(R (R Z1301 u90 90) u93 93),Z4960,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2212 43),(R (R Z5744 u93 93) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2989 126),(R (R Z7144 u64 64) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z594,(R Z4470 u93 93),(R Z7701 u94 94),Z594⟩,⟨Z1573,Z5216,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6168 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3436,(R (R Z7308 u16 16) u80 80),Z3436,Z3436⟩⟩,⟨⟨(R u87 Z979 87),(R Z4662 u124 124),(R Z7822 u64 64),(R u87 Z979 87)⟩,⟨Z1837,(R Z5367 u93 93),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z6492 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3683,(R (R Z7383 u16 16) u80 80),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,Z7408,(R u65 Z29 65)⟩,⟨Z1020,Z4745,Z1020,Z1020⟩,⟨Z1875,(R Z5393 u102 102),Z1875,Z1875⟩,⟨Z2667,(R Z6670 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z189,(R Z4008 u93 93),(R Z7500 u64 64),Z189⟩,⟨(R u87 Z1195 87),(R Z4873 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2063,(R Z5669 u124 124),Z2063,Z2063⟩,⟨(R Z2865 u64 64),(R Z6849 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z406,Z4234,(R (R Z7643 u28 28) u94 94),Z406⟩,⟨(R Z1385 u28 28),Z5012,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2238 107),Z5779,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7197,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4524 u93 93) u102 102),(R Z7744 u28 28),(R u109 Z659 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5265 u93 93) u124 124),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z6284 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3519,(R (R (R Z7333 u16 16) u28 28) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3806,Z7426,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1038,Z4787,Z1038,Z1038⟩,⟨(R u45 Z1898 45),Z5449,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2713 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4039 u124 124),(R Z7545 u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1221,Z4921,Z1221,Z1221⟩,⟨Z2094,(R Z5699 u124 124),Z2094,Z2094⟩,⟨Z2881,Z6875,Z2881,Z2881⟩⟩,⟨⟨(R u78 Z498 78),Z4276,Z7663,(R u78 Z498 78)⟩,⟨Z1408,(R Z5032 u102 102),Z1408,Z1408⟩,⟨(R u107 Z2270 107),(R Z5811 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3305 126),(R (R Z7248 u28 28) u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4560 u102 102),(R Z7774 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5289 u102 102) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z6334,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3604,(R (R Z7350 u16 16) u80 80),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R Z7447 u28 28),(R u65 Z125 65)⟩,⟨Z1106,Z4808,Z1106,Z1106⟩,⟨Z2006,(R Z5470 u124 124),Z2006,Z2006⟩,⟨Z2773,Z6786,Z2773,Z2773⟩⟩,⟨⟨(R u87 Z332 87),Z4087,Z7584,(R u87 Z332 87)⟩,⟨Z1238,(R Z4944 u102 102),Z1238,Z1238⟩,⟨Z2176,(R (R Z5726 u93 93) u102 102),Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z7069,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4334,(R Z7684 u64 64),(R u107 Z556 107)⟩,⟨Z1469,(R Z5200 u102 102),Z1469,Z1469⟩,⟨(R u109 Z2320 109),(R Z5854 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R (R Z7295 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z934 u90 90),(R Z4610 u124 124),Z7798,(R Z934 u90 90)⟩,⟨Z1784,Z5322,Z1784,Z1784⟩,⟨Z2574,(R Z6458 u94 94),Z2574,Z2574⟩,⟨Z3653,(R (R (R Z7367 u16 16) u80 80) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z167,Z3895,Z7468,Z167⟩,⟨(R u87 Z1179 87),(R Z4853 u93 93),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2047,(R Z5496 u124 124),Z2047,Z2047⟩,⟨(R u87 Z2829 87),Z6812,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z363,Z4205,Z7613,Z363⟩,⟨(R u26 Z1312 26),(R Z4991 u93 93),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2218 43),Z5755,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3009 43),(R (R Z7174 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z611,Z4478,Z7710,Z611⟩,⟨(R u63 Z1579 63),(R Z5247 u93 93),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6242 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3462,(R (R Z7312 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z986,Z4678,Z7833,Z986⟩,⟨Z1847,Z5373,Z1847,Z1847⟩,⟨Z2626,(R Z6549 u28 28),Z2626,Z2626⟩,⟨Z3691,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R (R Z7392 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z995,(R Z4698 u124 124),Z7838,Z995⟩,⟨Z1858,Z5378,Z1858,Z1858⟩,⟨Z2642,(R Z6586 u94 94),Z2642,Z2642⟩⟩,⟨⟨Z176,Z3983,Z7475,Z176⟩,⟨(R u87 Z1184 87),(R Z4860 u102 102),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2052,(R (R Z5655 u93 93) u102 102),Z2052,Z2052⟩,⟨Z2843,(R Z6820 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R Z378 u16 16),(R Z4212 u93 93),(R Z7622 u64 64),(R Z378 u16 16)⟩,⟨(R u26 Z1317 26),Z4997,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2226 107),(R Z5762 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3073 u64 64),(R (R Z7180 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4494,(R Z7729 u64 64),(R Z617 u80 80)⟩,⟨(R u63 Z1591 63),Z5252,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2478,(R (R Z6252 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3488,(R (R Z7320 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7414 u94 94),Z35⟩,⟨Z1026,Z4769,Z1026,Z1026⟩,⟨Z1881,Z5404,Z1881,Z1881⟩,⟨Z2677,(R Z6688 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z194,Z4016,(R Z7511 u64 64),Z194⟩,⟨(R u87 Z1200 87),(R (R Z4880 u102 102) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2068,(R Z5681 u102 102),Z2068,Z2068⟩,⟨Z2870,(R Z6854 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z455,(R Z4244 u124 124),(R Z7650 u28 28),Z455⟩,⟨Z1391,Z5017,Z1391,Z1391⟩,⟨(R u43 Z2243 43),(R Z5791 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7228 u28 28),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4534 u93 93),(R Z7755 u28 28),(R (R Z747 u16 16) u47 47)⟩,⟨Z1669,Z5272,Z1669,Z1669⟩,⟨(R u113 Z2514 113),Z6300,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3546,(R (R Z7338 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,Z7432,(R u65 Z71 65)⟩,⟨(R Z1065 u23 23),Z4792,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1936 109),(R Z5457 u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4062,(R Z7568 u28 28),(R (R u70 Z296 70) u102 102)⟩,⟨Z1227,Z4928,Z1227,Z1227⟩,⟨(R Z2099 u102 102),(R Z5711 u93 93),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2886,(R (R Z7054 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u43 Z516 43),Z4298,Z7668,(R u43 Z516 43)⟩,⟨Z1444,Z5042,Z1444,Z1444⟩,⟨(R u45 Z2298 45),(R Z5824 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3318,(R Z7257 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4570,(R (R Z7781 u64 64) u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1748,(R Z5300 u124 124),Z1748,Z1748⟩,⟨(R u49 Z2532 49),Z6356,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3617,(R (R (R Z7356 u16 16) u28 28) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R Z7453 u94 94),Z139⟩,⟨(R u70 Z1124 70),Z4840,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z2021 u47 47),Z5477,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 Z2789 63),Z6793,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u87 Z340 87),Z4104,(R (R Z7596 u28 28) u64 64),(R u87 Z340 87)⟩,⟨Z1245,(R Z4949 u124 124),Z1245,Z1245⟩,⟨Z2197,(R Z5733 u93 93),Z2197,Z2197⟩,⟨Z2946,(R Z7098 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z567,Z4346,(R Z7693 u28 28),Z567⟩,⟨Z1489,(R Z5205 u124 124),Z1489,Z1489⟩,⟨(R u109 Z2325 109),Z5982,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,(R (R Z7300 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z960,(R Z4630 u102 102),Z7808,Z960⟩,⟨(R u107 Z1815 107),Z5354,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),Z6470,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3672,(R (R Z7372 u16 16) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z1002,Z4734,Z7843,Z1002⟩,⟨Z1863,Z5384,Z1863,Z1863⟩,⟨Z2647,Z6606,Z2647,Z2647⟩⟩,⟨⟨Z181,Z3991,(R Z7482 u64 64),Z181⟩,⟨(R u87 Z1188 87),Z4864,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2056,(R Z5659 u93 93),Z2056,Z2056⟩,⟨Z2850,(R Z6828 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u70 Z383 70),Z4216,(R Z7629 u64 64),(R u70 Z383 70)⟩,⟨(R u26 Z1327 26),(R Z5003 u93 93),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2230 107),Z5768,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7187 u16 16) u64 64) u80 80),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4502 u124 124),(R (R Z7735 u28 28) u94 94),(R u45 Z634 45)⟩,⟨(R u87 Z1615 87),(R Z5258 u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R (R Z6260 u16 16) u80 80) u94 94),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3498,(R (R Z7324 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,Z7418,(R u1 Z43 1)⟩,⟨Z1030,Z4775,Z1030,Z1030⟩,⟨Z1885,(R Z5412 u124 124),Z1885,Z1885⟩,⟨Z2681,(R Z6739 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4030,(R Z7531 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1214,(R Z4886 u124 124),Z1214,Z1214⟩,⟨Z2081,Z5687,Z2081,Z2081⟩,⟨Z2874,(R Z6862 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z474,(R Z4269 u93 93),(R Z7654 u94 94),Z474⟩,⟨Z1395,Z5023,Z1395,Z1395⟩,⟨(R u43 Z2247 43),Z5798,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7238 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z767,(R Z4539 u93 93),(R (R Z7762 u28 28) u64 64),Z767⟩,⟨(R (R Z1675 u80 80) u94 94),Z5280,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2518 113),(R Z6312 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,Z7436,(R u1 Z100 1)⟩,⟨Z1095,(R Z4796 u124 124),Z1095,Z1095⟩,⟨Z1964,(R (R Z5461 u93 93) u124 124),Z1964,Z1964⟩,⟨Z2746,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z309,(R Z4077 u93 93),Z7572,Z309⟩,⟨(R u87 Z1231 87),Z4932,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5717 u93 93) u102 102),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2890,(R (R (R Z7058 u16 16) u28 28) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u43 Z531 43),Z4324,Z7676,(R u43 Z531 43)⟩,⟨(R Z1460 u90 90),(R Z5048 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2306 45),(R (R Z5832 u102 102) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z7263 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z921,(R Z4578 u124 124),(R (R Z7786 u64 64) u94 94),Z921⟩,⟨Z1771,Z5315,Z1771,Z1771⟩,⟨(R u113 Z2552 113),Z6404,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,(R (R (R Z7360 u16 16) u28 28) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,Z3880,(R Z7457 u94 94),Z158⟩,⟨(R u70 Z1137 70),Z4844,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2026,(R Z5484 u102 102),Z2026,Z2026⟩,⟨(R u63 Z2804 63),Z6801,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z344,(R Z4112 u124 124),(R Z7600 u94 94),Z344⟩,⟨(R u26 Z1255 26),Z4957,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2204 u110 110),(R Z5739 u93 93),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u26 Z2961 26),(R (R Z7128 u28 28) u94 94),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R Z589 u28 28),Z4354,(R Z7697 u94 94),(R Z589 u28 28)⟩,⟨(R u26 Z1530 26),Z5213,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2330 45),Z6012,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3432,(R (R Z7304 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z970,Z4652,Z7813,Z970⟩,⟨(R u107 Z1828 107),(R Z5363 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6480,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3679,(R (R Z7377 u16 16) u80 80),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7402 u94 94),(R u65 Z26 65)⟩,⟨Z1016,Z4741,Z1016,Z1016⟩,⟨Z1870,(R Z5390 u102 102),Z1870,Z1870⟩,⟨Z2661,Z6624,Z2661,Z2661⟩⟩,⟨⟨Z186,(R Z4005 u93 93),Z7489,Z186⟩,⟨(R u87 Z1192 87),Z4870,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2060,Z5665,Z2060,Z2060⟩,⟨Z2859,(R Z6844 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u70 Z392 70),Z4228,Z7639,(R u70 Z392 70)⟩,⟨(R Z1382 u28 28),(R Z5007 u93 93),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2235 107),Z5774,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7193 u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4518 u93 93),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5262 u93 93),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6272 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R (R Z7329 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,Z7423,(R u65 Z63 65)⟩,⟨Z1035,Z4779,Z1035,Z1035⟩,⟨Z1889,(R Z5446 u102 102),Z1889,Z1889⟩,⟨Z2705,(R (R Z6765 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z239 65),Z4035,(R (R Z7538 u64 64) u94 94),(R u65 Z239 65)⟩,⟨Z1218,Z4894,Z1218,Z1218⟩,⟨Z2085,Z5694,Z2085,Z2085⟩,⟨Z2878,Z6869,Z2878,Z2878⟩⟩,⟨⟨Z489,Z4273,(R (R Z7659 u64 64) u94 94),Z489⟩,⟨Z1403,(R Z5029 u102 102),Z1403,Z1403⟩,⟨(R u43 Z2251 43),(R Z5804 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7242,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),Z4554,(R Z7769 u94 94),(R Z775 u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5286 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,Z6320,Z2522,Z2522⟩,⟨Z3591,(R (R Z7347 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R Z7443 u64 64),(R u65 Z116 65)⟩,⟨Z1100,Z4804,Z1100,Z1100⟩,⟨(R Z1969 u6 6),Z5467,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u126 Z2762 126),(R Z6783 u28 28),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u87 Z329 87),Z4082,(R Z7577 u64 64),(R u87 Z329 87)⟩,⟨(R u87 Z1235 87),(R Z4941 u93 93),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5721 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2895 49),(R (R Z7063 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u107 Z548 107),Z4330,(R Z7681 u64 64),(R u107 Z548 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5197 u93 93),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2311 45),Z5843,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3337,(R Z7286 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z931 u90 90),Z4604,(R Z7791 u94 94),(R Z931 u90 90)⟩,⟨(R Z1780 u102 102),(R Z5319 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2556 113),(R Z6448 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,(R (R (R Z7364 u16 16) u80 80) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z164,Z3884,Z7464,Z164⟩,⟨(R u87 Z1176 87),(R Z4850 u93 93),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2043,(R Z5491 u124 124),Z2043,Z2043⟩,⟨Z2819,(R Z6808 u28 28),Z2819,Z2819⟩⟩,⟨⟨Z353,Z4192,Z7608,Z353⟩,⟨(R (R Z1302 u90 90) u93 93),Z4961,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2213 43),(R (R Z5747 u93 93) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7148,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z599,(R Z4472 u93 93),(R Z7703 u94 94),Z599⟩,⟨Z1575,Z5217,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6169 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3437,(R (R Z7309 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u87 Z980 87),(R Z4664 u124 124),Z7823,(R u87 Z980 87)⟩,⟨Z1840,(R Z5368 u93 93),Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R Z6500 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3684,(R (R Z7384 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7410 u64 64),(R u65 Z30 65)⟩,⟨Z1021,Z4746,Z1021,Z1021⟩,⟨Z1876,(R (R Z5394 u102 102) u124 124),Z1876,Z1876⟩,⟨Z2670,(R Z6672 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z190,Z4010,(R Z7502 u28 28),Z190⟩,⟨(R u87 Z1196 87),(R Z4876 u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2064,(R Z5672 u102 102),Z2064,Z2064⟩,⟨(R Z2866 u64 64),(R Z6850 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4236,(R Z7645 u28 28),(R u65 Z434 65)⟩,⟨Z1387,(R Z5013 u102 102),Z1387,Z1387⟩,⟨(R u107 Z2239 107),(R Z5780 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3185 126),Z7200,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4526 u93 93),(R (R Z7747 u28 28) u64 64),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5268,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3521,(R (R (R Z7334 u16 16) u80 80) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3810,Z7427,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1040,(R Z4788 u93 93),Z1040,Z1040⟩,⟨(R u45 Z1899 45),(R Z5451 u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2714 113),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4040 u124 124),(R Z7556 u64 64),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1222 u23 23),Z4922,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2095,(R Z5702 u124 124),Z2095,Z2095⟩,⟨Z2882,(R Z6877 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z500,(R Z4282 u102 102),Z7664,Z500⟩,⟨Z1409,(R (R Z5033 u102 102) u124 124),Z1409,Z1409⟩,⟨(R u107 Z2272 107),(R Z5817 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3306 126),(R Z7251 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4562,(R (R Z7775 u64 64) u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5293,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z6336,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,(R (R Z7351 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R Z7448 u28 28),(R u65 Z126 65)⟩,⟨Z1108,Z4809,Z1108,Z1108⟩,⟨Z2008,(R Z5473 u102 102),Z2008,Z2008⟩,⟨(R u126 Z2775 126),Z6788,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z333,(R Z4090 u102 102),(R Z7587 u64 64),Z333⟩,⟨Z1240,Z4945,Z1240,Z1240⟩,⟨Z2177,(R (R Z5727 u93 93) u102 102),Z2177,Z2177⟩,⟨(R u113 Z2928 113),Z7070,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4336,(R Z7686 u64 64),(R u107 Z557 107)⟩,⟨Z1471,Z5201,Z1471,Z1471⟩,⟨(R u109 Z2321 109),(R Z5857 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3388,(R (R Z7296 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z936,(R Z4611 u124 124),Z7803,Z936⟩,⟨(R u43 Z1789 43),Z5323,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R Z6460 u94 94),Z2575,Z2575⟩,⟨Z3654,(R (R (R Z7368 u16 16) u80 80) u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z172,Z3934,Z7469,Z172⟩,⟨(R u87 Z1180 87),(R Z4854 u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2048,(R Z5500 u124 124),Z2048,Z2048⟩,⟨(R u87 Z2832 87),Z6813,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z372,Z4206,Z7614,Z372⟩,⟨(R u26 Z1313 26),Z4992,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2222 43),Z5756,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7176 u16 16) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4480,(R Z7711 u64 64),(R Z612 u80 80)⟩,⟨(R u63 Z1582 63),Z5248,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6244 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3463,(R (R Z7314 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z989,Z4680,Z7834,Z989⟩,⟨Z1849,(R Z5374 u102 102),Z1849,Z1849⟩,⟨Z2628,(R (R Z6568 u28 28) u64 64),Z2628,Z2628⟩,⟨Z3707,(R (R Z7388 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38137 ok38137)
