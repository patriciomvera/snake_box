import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s32768 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007731) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 86871082516496) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 950349691261059092) (lf 3825541145) (lf 3825541145)) (node (lf 102762089264516544363790356) (lf 828743699055116308) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 79790579942186610048679940) (lf 3522847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 8265042148516679974936) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228341791) (lf 129756532932656) (lf 4228341791) (lf 4228341791)) (node (lf 1826971) (lf 1071957877122252856) (lf 1826971) (lf 1826971))) (node (node (lf 113809185431691) (lf 3440987) (lf 113809185431691) (lf 113809185431691)) (node (lf 11611234469) (lf 113262583201856) (lf 11611234469) (lf 11611234469)) (node (lf 8486430125394151096454) (lf 8707628889501600137224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 1098969576328527910) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235077) (lf 10940039198) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412501) (lf 7084369478396991160372) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132620) (lf 882782497342357516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 9002866893062316474424) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1335435) (lf 2072827) (lf 1335435) (lf 1335435)) (node (lf 8191210140077751713934) (lf 7527046280379342618640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531963) (lf 114359947386960) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 8707800032884510294036) (lf 1777875) (lf 1777875))) (node (node (lf 110512261177481) (lf 3309875) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999399) (lf 138549069316126) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015844192414) (lf 1098994319904112696) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305037) (lf 7674593222366639472676) (lf 15101305037) (lf 15101305037))) (node (node (lf 26939175854089) (lf 3195245) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228259855) (lf 138552693194836) (lf 4228259855) (lf 4228259855)) (node (lf 128106595147973) (lf 8781505937789120135176) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 9002812842170206535722) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268893331) (lf 13691543628) (lf 10268893331) (lf 10268893331)) (node (lf 16443187381) (lf 9298086854736732602422) (lf 16443187381) (lf 16443187381)) (node (lf 8781650092566125297806) (lf 9003074034455920082956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407344877774) (lf 8781587035567761784900) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 9463472261) (lf 16913268928) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 112160387203096) (lf 303139) (lf 303139)) (node (lf 102816351084699) (lf 1004407181514620964) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 1044926383753330726) (lf 6510288981) (lf 6510288981))) (node (node (lf 10403045515) (lf 3506497) (lf 10403045515) (lf 10403045515)) (node (lf 101716168335497) (lf 109962706092076) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953526433) (lf 639585917098639368) (lf 12953526433) (lf 12953526433)) (node (lf 15101272225) (lf 1098968476816900132) (lf 15101272225) (lf 15101272225))) (node (node (lf 88520417976457) (lf 3187075) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416605737) (lf 7527109338470707314718) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893214411) (lf 8707529812508821061644) (lf 13893214411) (lf 13893214411)) (node (lf 13282128667113555558440) (lf 855785088431358000) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330573028832560988180) (lf 837759151492251678) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107957911) (lf 122604673695752) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396644407632368042000) (lf 936826793187737614) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16846315699))) (node (node (node (lf 9597689991) (lf 3293453) (lf 9597689991) (lf 9597689991)) (node (lf 99517413531813) (lf 7379472332187444281368) (lf 99517413531813) (lf 99517413531813)) (node (lf 138550948823212) (lf 950360687853895722) (lf 138550948823212) (lf 138550948823212)) (node (lf 761931) (lf 107762877497392) (lf 761931) (lf 761931))) (node (node (lf 112711552835723) (lf 3359055) (lf 112711552835723) (lf 112711552835723)) (node (lf 837764100167843978) (lf 105565330604086) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125908377247941) (lf 1098966279136378888) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 7674701308757696561188) (lf 1892547) (lf 1892547))) (node (node (lf 12013707411) (lf 13087408144) (lf 12013707411) (lf 12013707411)) (node (lf 102816485367955) (lf 7600923341861002149928) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912724082885) (lf 7674584201973245181964) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 7674674294856513683506) (lf 15906726059) (lf 15906726059))) (node (node (lf 6789122479188201341064) (lf 954870335600754742) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339772813337) (lf 1004403881369075724) (lf 31339772813337) (lf 31339772813337)) (node (lf 14027432081) (lf 6125057704176870785044) (lf 14027432081) (lf 14027432081)) (lf 1135041812513849524)))) (node (node (node (node (lf 155659) (lf 16980599027) (lf 155659) (lf 155659)) (node (lf 1288063580368977934) (lf 100065222246416) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 106115288719529) (lf 950360686377500692) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510330671253) (lf 7010564470111323176980) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 79791760605869320014209028) (lf 3260709) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035920284480454790) (lf 9298167903037351002136) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 516151) (lf 950360688390766642) (lf 516151) (lf 516151)) (node (lf 2056395) (lf 1062953976402378814) (lf 2056395) (lf 2056395))) (node (node (lf 113810124955787) (lf 3440993) (lf 113810124955787) (lf 113810124955787)) (node (lf 11611185293) (lf 112163608428616) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874311) (lf 1044909887320358920) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 9002839861568947552294) (lf 16443580645) (lf 16443580645))) (node (node (lf 954846693886673028) (lf 11544059948) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 7379562419573154644020) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806735) (lf 6789203536828359393292) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676941) (lf 8707800052675719594040) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 7158066364012550996100) (lf 2072813) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910161) (lf 7527172381168909221904) (lf 106113677910161) (lf 106113677910161)) (node (lf 11585104751532957909018) (lf 134155385176180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777815) (lf 90170691289124) (lf 1777815) (lf 1777815))) (node (node (lf 7379454313395251101828) (lf 3424567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 102265856147496) (lf 57727649128485) (lf 57727649128485)) (node (lf 1441187619047669808) (lf 1071979319612260414) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353229) (lf 6567806592340562624548) (lf 16980353229) (lf 16980353229))) (node (node (lf 44531361882121) (lf 3285391) (lf 44531361882121) (lf 44531361882121)) (node (lf 2886000655) (lf 8264898036627138740254) (lf 2886000655) (lf 2886000655)) (node (lf 128107668906181) (lf 8781587002582412951560) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 9002839863767970807850) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671546515) (lf 14228676692) (lf 10671546515) (lf 10671546515)) (node (lf 16443154597) (lf 8265042170506912530496) (lf 16443154597) (lf 16443154597)) (node (lf 44535523156041) (lf 828750301896310798) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040927441) (lf 9003074071839315427408) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 138548666662936) (lf 1351843) (lf 1351843)) (node (lf 12953542829) (lf 1062965521542905892) (lf 12953542829) (lf 12953542829)) (node (lf 6510288969) (lf 801734202898137130) (lf 6510288969) (lf 6510288969))) (node (node (lf 13624500363) (lf 3195205) (lf 13624500363) (lf 13624500363)) (node (lf 128105521160357) (lf 123156845821996) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 6789068426640514777096) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 7674647265562168016932) (lf 876645) (lf 876645))) (node (node (lf 720655664502898824) (lf 3416479) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11215908654132547092496) (lf 9298077834343338311710) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 13893197963) (lf 87970325856268) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 1098979471933243440) (lf 15638241481) (lf 15638241481))) (node (node (lf 88520954929289) (lf 819747502097350696) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841255) (lf 1004417075240370184) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912858316945) (lf 8560117990604973473806) (lf 114912858316945) (lf 114912858316945)) (lf 8389566549))) (node (node (node (lf 10134610055) (lf 3522833) (lf 10134610055) (lf 10134610055)) (node (lf 125906229469349) (lf 6715425574329711493144) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 950373881993625642) (lf 4362592315) (lf 4362592315)) (node (lf 679963) (lf 130852622024752) (lf 679963) (lf 679963))) (node (node (lf 112711552835717) (lf 3211601) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053944578863022218) (lf 116560447045686) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412634141899923931268) (lf 6789140484234552836104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 9002866882067200196644) (lf 1925283) (lf 1925283))) (node (node (lf 1220629) (lf 10939990040) (lf 1220629) (lf 1220629)) (node (lf 133603213598867) (lf 6715425585324827770924) (lf 133603213598867) (lf 133603213598867)) (node (lf 130305886871693) (lf 747674507178983436) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 7674701316454277955634) (lf 16846250155) (lf 16846250155))) (node (node (lf 7969822190145161576584) (lf 954870336271843392) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772715033) (lf 1098994316951322636) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101206673) (lf 6789140490831622602772) (lf 15101206673) (lf 15101206673)) (lf 16577880247)))) (node (node (node (node (lf 1204357) (lf 16846250171) (lf 1204357) (lf 1204357)) (node (lf 88521357582479) (lf 112159850332176) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115288703129) (lf 122606553661476) (lf 106115288703129) (lf 106115288703129)) (node (lf 8117540287063797563540) (lf 7010591491709087449108) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110511187370119) (lf 3457321) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786663461) (lf 100066161770526) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405471) (lf 950373882530496562) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 1071964474192019524) (lf 1810525) (lf 1810525))) (node (node (lf 927820697673220230) (lf 3162467) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1062944631225090188) (lf 138551887888456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535120437257) (lf 9002812823478508863496) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 828755793683021866) (lf 15906676933) (lf 15906676933))) (node (node (lf 954862087250813060) (lf 12215148598) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170917) (lf 7822338320538517733428) (lf 12148170917) (lf 12148170917)) (node (lf 12322920481182758518798) (lf 7674674273965792755724) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 15906480301) (lf 9003074058645175894072) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 2483101701) (lf 25636585582) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 86871619387416) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325083) (lf 116009482977316) (lf 12819325083) (lf 12819325083)) (node (lf 1827015) (lf 936838893184614436) (lf 1827015) (lf 1827015))) (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 31339370061833) (lf 113260972589096) (lf 31339370061833) (lf 31339370061833)) (node (lf 175926222979120) (lf 1098994321514725456) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843297) (lf 8707628904894762926116) (lf 1843297) (lf 1843297))) (node (node (lf 10035389073414974177288) (lf 3252619) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7449403407) (lf 7527082316872943042590) (lf 7449403407) (lf 7449403407)) (node (lf 8560262142083443769540) (lf 639588116121894924) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 9002893906963499352106) (lf 16040911047) (lf 16040911047))) (node (node (lf 12282159239) (lf 15033983072) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 8265096218100487585864) (lf 1499191) (lf 1499191)) (node (lf 44535523123217) (lf 6567779558648170446862) (lf 44535523123217) (lf 44535523123217)) (lf 1941713))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 7379454317788934766616) (lf 1351717) (lf 1351717)) (node (lf 16980074669) (lf 950352991003951142) (lf 16980074669) (lf 16980074669)) (node (lf 5973286937) (lf 936842191719497770) (lf 5973286937) (lf 5973286937))) (node (node (lf 42334217707533) (lf 3342661) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044936279962468516) (lf 105565196386356) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 97926681079912863791333380) (lf 765699906710355976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 9002812838871671652388) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 936836693155233928) (lf 3383707) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 92484965266054652776169490) (lf 7527082322370501181480) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 42336231399437) (lf 936836692819181580) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 1098982770468175920) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 119307817394325) (lf 918828892922937388) (lf 119307817394325) (lf 119307817394325)) (node (lf 7010591510958326464662) (lf 950349690724188172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206735) (lf 738678309751390228) (lf 15101206735) (lf 15101206735)) (lf 112434676543674628493180980))) (node (node (node (lf 13356032135) (lf 3375385) (lf 13356032135) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 7822230218754297856024) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211743) (lf 1071979318270083114) (lf 35738356211743) (lf 35738356211743)) (node (lf 12765696388744587329562) (lf 936846589766008882) (lf 12765696388744587329562) (lf 12765696388744587329562))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416811) (lf 109963645616186) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302198343) (lf 747672308155727880) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 765703199339659302) (lf 1876069) (lf 1876069))) (node (node (lf 10182836929063844724740) (lf 878301993096364056) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8929061900174174208146) (lf 7822230229749414133804) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130306155323533) (lf 6789167508031340363788) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 8707746006181656166450) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080595979) (lf 918844288233209928) (lf 2080595979) (lf 2080595979)) (node (lf 35737953542169) (lf 950352989393338382) (lf 35737953542169) (lf 35737953542169)) (node (lf 942163) (lf 9002749779680795328532) (lf 942163) (lf 942163)) (lf 7852466233)))) (node (node (node (node (lf 1204359) (lf 1711436586065756268) (lf 1204359) (lf 1204359)) (node (lf 8191075032088930599054) (lf 7379454313390888255504) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 864792845495992488) (lf 14966587440) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 729159) (lf 9002839851673342902292) (lf 729159) (lf 729159))) (node (node (lf 92919001325701) (lf 3326257) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061863) (lf 112160789856286) (lf 31339370061863) (lf 31339370061863)) (node (lf 105565935583414) (lf 1004407182856798264) (lf 105565935583414) (lf 105565935583414)) (node (lf 6241820749) (lf 1099009161700474990) (lf 6241820749) (lf 6241820749))) (node (node (lf 1187857) (lf 3211625) (lf 1187857) (lf 1187857)) (node (lf 7449485355) (lf 116562057658446) (lf 7449485355) (lf 7449485355)) (node (lf 99135164195684672269221896) (lf 8707691939896383438856) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 1062942977795948586) (lf 15369543845) (lf 15369543845))) (node (node (lf 1677910023) (lf 12886237248) (lf 1677910023) (lf 1677910023)) (node (lf 134702322573477) (lf 7084387493895012302902) (lf 134702322573477) (lf 134702322573477)) (node (lf 131405532717199) (lf 8781505939988143390732) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 8781695118660283990078) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630618117) (lf 210014909087806) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079192) (lf 100065759117336) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 16845856947) (lf 828752496960143396) (lf 16845856947) (lf 16845856947)) (node (lf 1630359) (lf 765703206855852070) (lf 1630359) (lf 1630359))) (node (node (lf 9597722763) (lf 3375425) (lf 9597722763) (lf 9597722763)) (node (lf 89464347826477860678582280) (lf 98967589650476) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12953575585) (lf 720652915320127496) (lf 12953575585) (lf 12953575585)) (node (lf 193520556802128) (lf 855774093315014692) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 88520417992845) (lf 3449251) (lf 88520417992845) (lf 88520417992845)) (node (lf 3288702993) (lf 7084369466302363254814) (lf 3288702993) (lf 3288702993)) (node (lf 8560262142083443769480) (lf 6272559594774731063308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 828760191729549360) (lf 1908841) (lf 1908841))) (node (node (lf 31337759285257) (lf 16913031292) (lf 31337759285257) (lf 31337759285257)) (node (lf 11437233557518980268054) (lf 122606285029384) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 53331750395921) (lf 8781397854696597929998) (lf 53331750395921) (lf 53331750395921)) (lf 16577896691))) (node (node (node (lf 1006706695) (lf 3293449) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 9297915701458217795608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980025517) (lf 1004407181648838694) (lf 16980025517) (lf 16980025517)) (node (lf 14564368537) (lf 1098971778305130538) (lf 14564368537) (lf 14564368537))) (node (node (lf 9887797121270128132100) (lf 3457353) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 936836692550746120) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 8560118002699601379364) (lf 1876163) (lf 1876163))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406267060242) (lf 9297978760649094119464) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51132458639373) (lf 6272631652368769122316) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960491) (lf 1098986069003108400) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715631349897) (lf 954862082686615587) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651826838) (lf 1004396184787566604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027432137) (lf 828750302298963988) (lf 14027432137) (lf 14027432137)) (lf 139104664330421))) (node (node (node (lf 22541666230281) (lf 3408159) (lf 22541666230281) (lf 22541666230281)) (node (lf 3691323431) (lf 9297978751853001097240) (lf 3691323431) (lf 3691323431)) (node (lf 4362592287) (lf 122607894986800) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 882806692772347960) (lf 2056413) (lf 2056413))) (node (node (lf 43432789811215) (lf 3408215) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055082509) (lf 123157785346106) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 8707610875103090622472) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 855775192826642470) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190675) (lf 1008895936929988632) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579221) (lf 7527172396562072010796) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629901) (lf 9002776796880513089548) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824868412175078228012) (lf 7231979461982978293816) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12550660251) (lf 1135023667417153620) (lf 12550660251) (lf 12550660251)) (node (lf 3825639449) (lf 1044957718626762766) (lf 3825639449) (lf 3825639449)) (node (lf 1728659) (lf 6789167512429386874900) (lf 1728659) (lf 1728659)) (lf 206715166064696))))) (node (node (node (node (node (lf 90117) (lf 1007723) (lf 90117) (lf 90117)) (node (lf 1288046537603203086) (lf 92368640737296) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 94298575369917379513745432) (lf 1004392886789505044) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 102762974726248130400632852) (lf 1062930883168043028) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298439) (lf 9298059816646293913624) (lf 127005875298439) (lf 127005875298439)) (node (lf 516155) (lf 129757338239024) (lf 516155) (lf 516155)) (node (lf 1728715) (lf 1098979474886524984) (lf 1728715) (lf 1728715))) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 11611234445) (lf 116561118134336) (lf 11611234445) (lf 11611234445)) (node (lf 1646665) (lf 828737101985349640) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 6789203551122010554406) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136316053) (lf 13087522846) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 7822239241346715402292) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 936825693676109836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 8707746009480191049784) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 1597579) (lf 16980599021) (lf 1597579) (lf 1597579)) (node (lf 88521357598865) (lf 9297933711458680799248) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576115755) (lf 127558315409512) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 9002947938064399990804) (lf 1827033) (lf 1827033))) (node (node (lf 110512261243017) (lf 3326259) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241161) (lf 94569274638376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 1099000916973879352) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 8560036937906308562980) (lf 16980386013) (lf 16980386013))) (node (node (lf 44531361898505) (lf 3244397) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449600049) (lf 138553498501216) (lf 7449600049) (lf 7449600049)) (node (lf 128106595147913) (lf 7674728314962298044424) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 7010591503803715354666) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671562903) (lf 13691805772) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 9298113878533520130106) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125265038) (lf 747685508603494414) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958125) (lf 9002947964452679057476) (lf 1958125) (lf 1958125)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 113259898847256) (lf 319523) (lf 319523)) (node (lf 138001260109995) (lf 950373881590972452) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 1062940782262845478) (lf 5973385289) (lf 5973385289))) (node (node (lf 11476787339) (lf 3522881) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160359) (lf 112161729380396) (lf 128105521160359) (lf 128105521160359)) (node (lf 565315) (lf 7674485120582419595272) (lf 565315) (lf 565315)) (node (lf 15101206689) (lf 6789203550022498926628) (lf 15101206689) (lf 15101206689))) (node (node (lf 114908697043081) (lf 3219847) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941055115281) (lf 7600896314765679738910) (lf 26941055115281) (lf 26941055115281)) (node (lf 15772262603) (lf 9002677717688710758412) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 936849882931986480) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573028832560988168) (lf 1008913529518686238) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802102669491) (lf 855758701561626632) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858317001) (lf 1062927584633159694) (lf 114912858317001) (lf 114912858317001)) (lf 9224480056519836713138))) (node (node (node (lf 10134560903) (lf 3326221) (lf 10134560903) (lf 10134560903)) (node (lf 95119098552453) (lf 7822194189957278826520) (lf 95119098552453) (lf 95119098552453)) (node (lf 138551351476396) (lf 950363986388828202) (lf 138551351476396) (lf 138551351476396)) (node (lf 1007709) (lf 114359947362352) (lf 1007709) (lf 1007709))) (node (node (lf 95117487743109) (lf 3440975) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053944578930204834) (lf 109963377180726) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117111747289221) (lf 6125057697579801018376) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 8560145024297365651492) (lf 1892515) (lf 1892515))) (node (node (lf 12013723795) (lf 878294295977984016) (lf 12013723795) (lf 12013723795)) (node (lf 102816619585683) (lf 8265006128515753967656) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724082829) (lf 8707601870102859120652) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 8707691962986127622194) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969714099905612644488) (lf 1008906383028650038) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825655861) (lf 950363984375562252) (lf 3825655861) (lf 3825655861)) (node (lf 15101206729) (lf 6272631656766815633428) (lf 15101206729) (lf 15101206729)) (lf 1103514964915290292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980599019) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551816850382935736334) (lf 102264245534736) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719513) (lf 1004407180440879124) (lf 106115288719513) (lf 106115288719513)) (node (lf 134705007206549) (lf 7674647256766074994708) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 84122371432583) (lf 3309861) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 92369580261406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 1004403883919212594) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1071961175657136190) (lf 1663131) (lf 1663131))) (node (node (lf 113810124955783) (lf 3490145) (lf 113810124955783) (lf 113810124955783)) (node (lf 15906218149) (lf 113263120072776) (lf 15906218149) (lf 15906218149)) (node (lf 44535120453641) (lf 1062924286098276360) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 9002947947960004640806) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087250813074) (lf 13087637548) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11363446580124630417428) (lf 7527136372163099492404) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12322920481182758551622) (lf 8707664920497642422284) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906676909) (lf 9002947957855609290808) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1089541) (lf 2072797) (lf 1089541) (lf 1089541)) (node (lf 123705863954577) (lf 9298059812248247402512) (lf 123705863954577) (lf 123705863954577)) (node (lf 11585104751532957843482) (lf 1004393987374891044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728711) (lf 801730904363253796) (lf 1728711) (lf 1728711))) (node (node (lf 7379454317793767399558) (lf 3506487) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31338833158153) (lf 105564391079976) (lf 31338833158153) (lf 31338833158153)) (node (lf 175926223028280) (lf 1098994320306765886) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 6789167521225479897124) (lf 1843423) (lf 1843423))) (node (node (lf 44533509398541) (lf 3482023) (lf 44533509398541) (lf 44533509398541)) (node (lf 7449436199) (lf 9297915704756752678942) (lf 7449436199) (lf 7449436199)) (node (lf 128106595131529) (lf 9002947931467330224136) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 8707718980185845383210) (lf 15638257863) (lf 15638257863))) (node (node (lf 12282159251) (lf 15033172003) (lf 12282159251) (lf 12282159251)) (node (lf 16443154581) (lf 9298059838636526469184) (lf 16443154581) (lf 16443154581)) (node (lf 53331750412365) (lf 855771899660582926) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958097) (lf 9003074085033454960744) (lf 1958097) (lf 1958097)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 16980123835) (lf 1062972118612672548) (lf 16980123835) (lf 16980123835)) (node (lf 794713) (lf 828755800662409258) (lf 794713) (lf 794713))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 138550008840236) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 7674512142180183867400) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 8560090981101837107236) (lf 876647) (lf 876647))) (node (node (lf 7674566190327676371080) (lf 3441021) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1466419) (lf 9298086841542593069086) (lf 1466419) (lf 1466419)) (node (lf 8634004080183119200394) (lf 801728703997820940) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241449) (lf 936853181466918960) (lf 15638241449) (lf 15638241449))) (node (node (lf 101715631349911) (lf 864783498371137576) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802505322675) (lf 1004380791624548364) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085573321) (lf 8781478919489890746382) (lf 123709085573321) (lf 123709085573321)) (lf 8389566517))) (node (node (node (lf 11208351879) (lf 3178773) (lf 11208351879) (lf 11208351879)) (node (lf 125905692565637) (lf 7084360455804573614104) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356244511) (lf 1044951123436044330) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007691) (lf 134151156957232) (lf 1007691) (lf 1007691))) (node (node (lf 774698310208405636) (lf 3293521) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 7674584199774221926408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 8707745998485074772004) (lf 1990851) (lf 1990851))) (node (node (lf 46730922074131) (lf 13087473688) (lf 46730922074131) (lf 46730922074131)) (node (lf 6863008549520194945170) (lf 7084360466799689891884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130306155323589) (lf 8707610877302113878028) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 8560145031993947045938) (lf 15772246187) (lf 15772246187))) (node (node (lf 7969822190145161560200) (lf 1008911880586788928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825655849) (lf 122606285078542) (lf 3825655849) (lf 3825655849)) (node (lf 8265082710607389065360) (lf 7010501419716539875348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16577781943)))) (node (node (node (node (lf 1335429) (lf 1135045111048913082) (lf 1335429) (lf 1335429)) (node (lf 105014166282391) (lf 116557896908816) (lf 105014166282391) (lf 105014166282391)) (node (lf 101716973658265) (lf 122606687879206) (lf 101716973658265) (lf 101716973658265)) (node (lf 9003002018649834406036) (lf 7674674278363839266836) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 84122371432581) (lf 3162411) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174565) (lf 102265185058846) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691372703) (lf 1062965522482430002) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 1098992669026058320) (lf 6510321749) (lf 6510321749))) (node (node (lf 927828394321764490) (lf 3260771) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288686631) (lf 116561923440716) (lf 3288686631) (lf 3288686631)) (node (lf 57729259970569) (lf 7010591485112017682440) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 855777391849898026) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 12148170901) (lf 9298077846437966217268) (lf 12148170901) (lf 12148170901)) (node (lf 12322920480632667160590) (lf 8707691942095406694412) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104127590605) (lf 9003083065844430651448) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 4630585349) (lf 25636585534) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 92369177608216) (lf 123708011454617) (lf 123708011454617)) (node (lf 16845889723) (lf 122606552743972) (lf 16845889723) (lf 16845889723)) (node (lf 2023647) (lf 1044925284241702948) (lf 2023647) (lf 2023647))) (node (node (lf 1812045835) (lf 3391803) (lf 1812045835) (lf 1812045835)) (node (lf 57728186064937) (lf 116559507521576) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953575609) (lf 1099008065611399276) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401323098192) (lf 9002776810074652622884) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 82209907429028706310520840) (lf 3375481) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7449600015) (lf 7600869293167915466782) (lf 7449600015) (lf 7449600015)) (node (lf 7969930299079227113608) (lf 6789041407241773760524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 8707800044979138199594) (lf 16040911015) (lf 16040911015))) (node (node (lf 1253401) (lf 16912449571) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 9298113888429124780108) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750412305) (lf 7010501416418004992014) (lf 53331750412305) (lf 53331750412305)) (lf 1908945))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 7527028270378879615000) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953493677) (lf 1004396186532397094) (lf 12953493677) (lf 12953493677)) (node (lf 729113) (lf 1044928582776586282) (lf 729113) (lf 729113))) (node (node (lf 9887652990688889487364) (lf 3293511) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1044928033423917192) (lf 109963242962996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 97926681115941660810297348) (lf 87970057420808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 7010591500505180471332) (lf 1892581) (lf 1892581))) (node (node (lf 936836693155217544) (lf 3408255) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 92487031319406406334308386) (lf 7822230227550390878248) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 59928820162629) (lf 1062937482385784844) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 936856480001851440) (lf 1925227) (lf 1925227))) (node (node (lf 101715094446217) (lf 864790095440904244) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 1004392886252634124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085573265) (lf 765699907515662356) (lf 123709085573265) (lf 123709085573265)) (lf 139104664576213))) (node (node (node (lf 7305658333200028598407) (lf 3424537) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 8264952076524132401176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 1098994318964588586) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 1062947379332612146) (lf 1827037) (lf 1827037))) (node (node (lf 918828891648401540) (lf 3473749) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741897609229) (lf 112162668904506) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217785703672605851654) (lf 6789149491433807593480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 6789167522324991524902) (lf 7315726437) (lf 7315726437))) (node (node (lf 83418980840614172431630340) (lf 837759151089598488) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929061901273685835922) (lf 8264952087519248678956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130306960629957) (lf 7010528436916257636364) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590572) (lf 9002893911361545863218) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3959676955) (lf 927851487487967304) (lf 3959676955) (lf 3959676955)) (node (lf 4362543157) (lf 1004396184921784334) (lf 4362543157) (lf 4362543157)) (node (lf 1745107) (lf 6789149498030877360148) (lf 1745107) (lf 1745107)) (lf 206715971502168)))) (node (node (node (node (lf 1335431) (lf 1711436586065756252) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843104918) (lf 7527028265980833103888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864792845495992472) (lf 122607493185586) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 729111) (lf 7674701299961603538964) (lf 729111) (lf 729111))) (node (node (lf 110511187370117) (lf 3162419) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786663433) (lf 113260301500446) (lf 26940786663433) (lf 26940786663433)) (node (lf 864796144299327646) (lf 1044957721445335096) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389369941) (lf 747687701318516772) (lf 8389369941) (lf 8389369941))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228259879) (lf 123159127523406) (lf 4228259879) (lf 4228259879)) (node (lf 99135754527523827993837576) (lf 9002839845076273135624) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 1098971775351783466) (lf 1892455) (lf 1892455))) (node (node (lf 3691192343) (lf 13087801408) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573461) (lf 7527136373262611120182) (lf 134702322573461) (lf 134702322573461)) (node (lf 131405532684431) (lf 9002893890470824935436) (lf 131405532684431) (lf 131405532684431)) (node (lf 909391) (lf 9003056047545201262654) (lf 909391) (lf 909391)))) (node (node (node (lf 2483200005) (lf 2072801) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453079184) (lf 102264782405656) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12550758555) (lf 950360687451242532) (lf 12550758555) (lf 12550758555)) (node (lf 2023575) (lf 91270202916902) (lf 2023575) (lf 2023575))) (node (node (lf 10403029131) (lf 3408193) (lf 10403029131) (lf 10403029131)) (node (lf 101716168335525) (lf 100067101294636) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953526433) (lf 630578717843881992) (lf 12953526433) (lf 12953526433)) (node (lf 193520556769360) (lf 882795691481890852) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 114908697059469) (lf 3473785) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477609) (lf 8264961087021922041886) (lf 4362477609) (lf 4362477609)) (node (lf 8560262142083443753096) (lf 666609713886167052) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274569) (lf 855781789896425520) (lf 7047274569) (lf 7047274569))) (node (node (lf 48932092846101) (lf 756694358199435294) (lf 48932092846101) (lf 48932092846101)) (node (lf 11437260579666835849238) (lf 1004392885984198664) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 53331750363153) (lf 6789167509130851991566) (lf 53331750363153) (lf 53331750363153)) (lf 16846332147))) (node (node (node (lf 2617319431) (lf 3326217) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 6641602569237720039448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565599989932) (lf 116009885630506) (lf 105565599989932) (lf 105565599989932)) (node (lf 15101272265) (lf 97867272699952) (lf 15101272265) (lf 15101272265))) (node (node (lf 9887797121270329483268) (lf 3391821) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959791659) (lf 123157382692916) (lf 3959791659) (lf 3959791659)) (node (lf 112713432342661) (lf 1044923083607834632) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 8707691955289546227748) (lf 1876131) (lf 1876131))) (node (node (lf 3422740499) (lf 3539327) (lf 3422740499) (lf 3422740499)) (node (lf 102816619602099) (lf 7084387486198430908456) (lf 102816619602099) (lf 102816619602099)) (node (lf 59928551661581) (lf 738667307924226060) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1062977062656868400) (lf 16040960235) (lf 16040960235))) (node (node (lf 119307817394313) (lf 954870335466537012) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653868811560468630) (lf 122604942131212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 1062937482922655764) (lf 114912724066449) (lf 114912724066449)) (lf 134705544077493))) (node (node (node (lf 40133852274697) (lf 3440927) (lf 40133852274697) (lf 40133852274697)) (node (lf 6912663591) (lf 9297996766251510611992) (lf 6912663591) (lf 6912663591)) (node (lf 4228341815) (lf 122608297689136) (lf 4228341815) (lf 4228341815)) (node (lf 1810587) (lf 936849888300892216) (lf 1810587) (lf 1810587))) (node (node (lf 5301739535) (lf 3424599) (lf 5301739535) (lf 5301739535)) (node (lf 59926672416805) (lf 138550948364346) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503843527) (lf 9002758780282980319240) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 936839987327270950) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108257235091) (lf 1134990677302861848) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864371) (lf 7822320301741961707564) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854109071898132676) (lf 801717702841729036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944442740780) (lf 7674701319752812838968) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 12550627475) (lf 1135030262339436640) (lf 12550627475) (lf 12550627475)) (node (lf 35737953443865) (lf 1062972117136277518) (lf 35737953443865) (lf 35737953443865)) (node (lf 1744981) (lf 8707628896098669903892) (lf 1744981) (lf 1744981)) (lf 1693417238545760312))))) (node (node (node (node (node (lf 90119) (lf 1007675) (lf 90119) (lf 90119)) (node (lf 1288063580369010710) (lf 94567664025616) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 101717107974313) (lf 950352989795991572) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311307415701) (lf 1098959680723877908) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 79791760605869319544422404) (lf 3195173) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 819747502366670982) (lf 9298086838244058185752) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4228341791) (lf 130856849883184) (lf 4228341791) (lf 4228341791)) (node (lf 2056403) (lf 882809991307231294) (lf 2056403) (lf 2056403))) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (node (lf 15906218155) (lf 123158187999296) (lf 15906218155) (lf 15906218155)) (node (lf 44535120453701) (lf 855758700152225800) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 7010591501604692099110) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136283269) (lf 11275624488) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 8264961099116549947444) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 1062926485121531916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 9002893914660080746552) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1335443) (lf 16980549869) (lf 1335443) (lf 1335443)) (node (lf 106113677910169) (lf 7379562399781945344016) (lf 106113677910169) (lf 106113677910169)) (node (lf 11584834533905444192282) (lf 129756533358700) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1777863) (lf 9003074038853966594068) (lf 1777863) (lf 1777863))) (node (node (lf 6198790635083801870468) (lf 3391797) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 98967321215016) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356228145) (lf 1004417078864248894) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832804045) (lf 9002758795676143108132) (lf 14832804045) (lf 14832804045))) (node (node (lf 44533509398543) (lf 3309933) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449485327) (lf 6862945487022662680606) (lf 7449485327) (lf 7449485327)) (node (lf 128107132035269) (lf 8560226073697495678984) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 8560118005998136262698) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268893319) (lf 13826023502) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025301) (lf 7600959383852160712768) (lf 134702591025301) (lf 134702591025301)) (node (lf 8781650092016033906830) (lf 765699907113009166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960209) (lf 9003074065242245660740) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 352291) (lf 116558433779736) (lf 352291) (lf 352291)) (node (lf 9224227823600260169882) (lf 1004417077119418404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729173) (lf 1071947981517602854) (lf 729173) (lf 729173))) (node (node (lf 13624270987) (lf 3547567) (lf 13624270987) (lf 13624270987)) (node (lf 128104447402121) (lf 113261241024556) (lf 128104447402121) (lf 128104447402121)) (node (lf 581699) (lf 6051198663690790535176) (lf 581699) (lf 581699)) (node (lf 8302034753247350751392) (lf 7010564478907416199204) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114909770817677) (lf 3375485) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737416605713) (lf 7822257243650597011486) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758980235) (lf 738678309214519308) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 1044936275599491120) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330573028832560971784) (lf 1134996726899245086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015777091751) (lf 1004407179635572744) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573325) (lf 9002812826777043746830) (lf 123709085573325) (lf 123709085573325)) (lf 2007157))) (node (node (node (lf 11208302727) (lf 3375377) (lf 11208302727) (lf 11208302727)) (node (lf 125905692598437) (lf 8264916047727113371672) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 1004407181917274154) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 127554087092272) (lf 761883) (lf 761883))) (node (node (lf 112709673787525) (lf 3457359) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053936882281627786) (lf 112162400469046) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670172896167502018) (lf 738665108900970504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 8707718976887310499876) (lf 1990891) (lf 1990891))) (node (node (lf 12013756563) (lf 1008913528579162128) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 7822320299542938452008) (lf 133603213631667) (lf 133603213631667)) (node (lf 130305886871749) (lf 9002749775282748817420) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 8781478939281100046386) (lf 16040943819) (lf 16040943819))) (node (node (lf 7969822190145161576596) (lf 1135014320695902262) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953558553) (lf 1004407179904008204) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709085524113) (lf 738671705970737172) (lf 123709085524113) (lf 123709085524113)) (lf 9298262528114529304756)))) (node (node (node (node (lf 1106053) (lf 16980598971) (lf 1106053) (lf 1106053)) (node (lf 88521357615247) (lf 105562780467216) (lf 88521357615247) (lf 88521357615247)) (node (lf 101717107875993) (lf 1062965520469164052) (lf 101717107875993) (lf 101717107875993)) (node (lf 134704470204565) (lf 8707664924895688933396) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 92918464454791) (lf 3326245) (lf 92918464454791) (lf 92918464454791)) (node (lf 1035927981061849222) (lf 94568603549726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 516127) (lf 950363986925699122) (lf 516127) (lf 516127)) (node (lf 2056347) (lf 1098982773421408318) (lf 2056347) (lf 2056347))) (node (node (lf 711647915559436422) (lf 3514795) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130303739076749) (lf 116561655005256) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 7674647250169005228040) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 8781713119864653971494) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230218758660702340) (lf 12080930868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716797751741530148) (lf 7600923348458071916596) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12322785372643846045710) (lf 9002812825677532119052) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16980484301) (lf 8707908139066776682552) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 872488965) (lf 16980549869) (lf 872488965) (lf 872488965)) (node (lf 123708011454623) (lf 9298077826646756917264) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325107) (lf 950352990869733412) (lf 12819325107) (lf 12819325107)) (node (lf 2023635) (lf 828752502127525924) (lf 2023635) (lf 2023635))) (node (node (lf 7379454317793767399556) (lf 3522871) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728185999397) (lf 109962437656616) (lf 57728185999397) (lf 57728185999397)) (node (lf 175926223028272) (lf 1099000917376532542) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 7010528450110397169700) (lf 1827023) (lf 1827023))) (node (node (lf 44533509398537) (lf 3277173) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449436175) (lf 6862963501421172195358) (lf 7449436175) (lf 7449436175)) (node (lf 128107132035209) (lf 9003074032256896827400) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 7674728333653995716650) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671546503) (lf 15033720928) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 7822338327135587500096) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523155985) (lf 936836692953399310) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941737) (lf 9003083094431732973676) (lf 1941737) (lf 1941737)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 6715371531134182948888) (lf 1400995) (lf 1400995)) (node (lf 12550840493) (lf 1098994318561935396) (lf 12550840493) (lf 12550840493)) (node (lf 6510288921) (lf 855777398426681386) (lf 6510288921) (lf 6510288921))) (node (node (lf 24740152582155) (lf 3260741) (lf 24740152582155) (lf 24740152582155)) (node (lf 128105521160329) (lf 100067638165556) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613893) (lf 8707529810309797806088) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 8707664933691781955620) (lf 942183) (lf 942183))) (node (node (lf 936828446616682632) (lf 3506557) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 32439284441139) (lf 9298167906335885885470) (lf 32439284441139) (lf 32439284441139)) (node (lf 1679437) (lf 828750301762093068) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 1062953972912341040) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520954912905) (lf 900827139132686376) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 950340894631034892) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027448521) (lf 8781505941087655018510) (lf 14027448521) (lf 14027448521)) (lf 7852433461))) (node (node (node (lf 13355835527) (lf 3277077) (lf 13355835527) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 7379508360984463310872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592315) (lf 1062965521945559082) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 828760198708920370) (lf 614427) (lf 614427))) (node (node (lf 918813498284261508) (lf 3375445) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 138550679928886) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 8560027915313891016712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 9002947946860493013028) (lf 1990819) (lf 1990819))) (node (node (lf 46732801155093) (lf 878294296514854936) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061901273753084066) (lf 7379508371979579588652) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912724033677) (lf 765688905688498188) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 8781505960878864318514) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 1004392886386851854) (lf 3825655833) (lf 3825655833)) (node (lf 1728595) (lf 7674584206371291693076) (lf 1728595) (lf 1728595)) (lf 135805928259766)))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 1597573) (lf 1597573)) (node (lf 105014166282383) (lf 123154966773776) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288604825) (lf 116009886548010) (lf 106115288604825) (lf 106115288604825)) (node (lf 9002984002601856041108) (lf 8707691946493453205524) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 92918464454789) (lf 3244331) (lf 92918464454789) (lf 92918464454789)) (node (lf 22542605918217) (lf 105563719991326) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911309471) (lf 1098994319501459506) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 1062977066146562152) (lf 6510321741) (lf 6510321741))) (node (node (lf 927828394321764486) (lf 3342691) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228259883) (lf 123158993305676) (lf 4228259883) (lf 4228259883)) (node (lf 57729796874249) (lf 7674674271766769500168) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 882798990016774186) (lf 16443547845) (lf 16443547845))) (node (node (lf 1677910035) (lf 12483584058) (lf 1677910035) (lf 1677910035)) (node (lf 16443154611) (lf 8265096207105371308084) (lf 16443154611) (lf 16443154611)) (node (lf 131405666967695) (lf 9002839847275296391180) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 8707746012778725933118) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1409392645) (lf 210014909087806) (lf 1409392645) (lf 1409392645)) (node (lf 864779649745617040) (lf 94568200896536) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12550824107) (lf 950357388916310052) (lf 12550824107) (lf 12550824107)) (node (lf 1826967) (lf 1062939682751217700) (lf 1826967) (lf 1826967))) (node (node (lf 2885787659) (lf 3506491) (lf 2885787659) (lf 2885787659)) (node (lf 57727649128457) (lf 123156577386536) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575585) (lf 1099008066416705644) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401323098192) (lf 801730896981262372) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10035389090457605750796) (lf 3408249) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288703017) (lf 8264952079822667284510) (lf 3288703017) (lf 3288703017)) (node (lf 8560226109437932765320) (lf 7674485122781442850828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 8707908131370195288106) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301653) (lf 16912769148) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638307680295) (lf 9298167936022699835476) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750395977) (lf 6789149494732342476814) (lf 53331750395977) (lf 53331750395977)) (lf 130857723298000))) (node (node (node (lf 7231862348606289805445) (lf 3178761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29139809902597) (lf 7600815246673852039192) (lf 29139809902597) (lf 29139809902597)) (node (lf 16980123829) (lf 122606686961702) (lf 16980123829) (lf 16980123829)) (node (lf 15101272277) (lf 1062942981286101034) (lf 15101272277) (lf 15101272277))) (node (node (lf 81000834017446539126980612) (lf 3408201) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936279962468488) (lf 112162266251316) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 97926681115943859833552900) (lf 828750301493657608) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 7231952429390097743908) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 9297969753449839362088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388872717) (lf 1071944681640542220) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 1044942872669356080) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307280490633) (lf 878307492533633076) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 950350790235832332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027448465) (lf 87970862727188) (lf 14027448465) (lf 14027448465)) (lf 134706483601589))) (node (node (node (lf 1122313) (lf 3490073) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 9297969744653746339864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 116010422517808) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 1098976176351641650) (lf 1810643) (lf 1810643))) (node (node (lf 1171471) (lf 3490133) (lf 1171471) (lf 1171471)) (node (lf 59926403964965) (lf 113262180548666) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893181639) (lf 7674593206973476683784) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 8707628905994274553894) (lf 7852597349) (lf 7852597349))) (node (node (lf 10182981059645083369476) (lf 878307490654584856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 7379517379178834346028) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 7674611223571009454092) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429720636300764741676) (lf 9002947954557074407474) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671579283) (lf 1135017070347386952) (lf 10671579283) (lf 10671579283)) (node (lf 31339638497305) (lf 122605076348942) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728707) (lf 765693303735009300) (lf 1728707) (lf 1728707)) (lf 206715971502136)))) (node (node (node (node (lf 1597575) (lf 1711436586065690716) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104910) (lf 6641602564839673528336) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 833265998702641304) (lf 122607895838776) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 581655) (lf 9002866873271107174420) (lf 581655) (lf 581655))) (node (node (lf 92919001391241) (lf 3227955) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128487) (lf 116558836432926) (lf 57727649128487) (lf 57727649128487)) (node (lf 105565935583390) (lf 1062965522885083192) (lf 105565935583390) (lf 105565935583390)) (node (lf 8389369933) (lf 6567788577942053109796) (lf 8389369933) (lf 8389369933))) (node (node (lf 26939175854093) (lf 3342697) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288653839) (lf 138552290541646) (lf 3288653839) (lf 3288653839)) (node (lf 99135754527527676485877768) (lf 7674701293364533772296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 6789203553321033809962) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080563219) (lf 13423108168) (lf 2080563219) (lf 2080563219)) (node (lf 12416622757) (lf 7822284278442500816950) (lf 12416622757) (lf 12416622757)) (node (lf 8781650092566125297862) (lf 9002947933666353479692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 8781713133058793504830) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 4630683653) (lf 2072769) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624741008) (lf 105563317338136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 16845856939) (lf 1004403882979688484) (lf 16845856939) (lf 16845856939)) (node (lf 9076798002143725928598) (lf 828753601639153702) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 11476770955) (lf 3440961) (lf 11476770955) (lf 11476770955)) (node (lf 92919941079177) (lf 102266124582956) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581241) (lf 7674476113383164837896) (lf 1581241) (lf 1581241)) (node (lf 15101305041) (lf 1044925280483147812) (lf 15101305041) (lf 15101305041))) (node (node (lf 88520417992841) (lf 3506553) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288670225) (lf 9297978755151535980574) (lf 3288670225) (lf 3288670225)) (node (lf 1663051) (lf 6567707499954620760076) (lf 1663051) (lf 1663051)) (node (lf 7047258185) (lf 1062947375842476080) (lf 7047258185) (lf 7047258185))) (node (node (lf 10330428896601853558792) (lf 819744752982736926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015777091763) (lf 1004393985495842824) (lf 105015777091763) (lf 105015777091763)) (node (lf 12396576851988690042896) (lf 828740400520232974) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16443662515))) (node (node (node (lf 2617368583) (lf 3195149) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 6715389545532692463640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138551351525556) (lf 122606955397162) (lf 138551351525556) (lf 138551351525556)) (node (lf 15101272217) (lf 101165807632432) (lf 15101272217) (lf 15101272217))) (node (node (lf 95117487743115) (lf 3457357) (lf 95117487743115) (lf 95117487743115)) (node (lf 90068884532266470469812234) (lf 138550545711156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377215173) (lf 1062937482117349384) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 8781478931584518651940) (lf 1925351) (lf 1925351))) (node (node (lf 10134659219) (lf 878285499884830736) (lf 10134659219) (lf 10134659219)) (node (lf 100617462112403) (lf 9297996775047603634216) (lf 100617462112403) (lf 100617462112403)) (node (lf 100344827939109294114947140) (lf 6567779557548658819084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 1099008059235991600) (lf 16846266603) (lf 16846266603))) (node (node (lf 119309428072601) (lf 1135014320561684532) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515577) (lf 950357387305697292) (lf 1515577) (lf 1515577)) (node (lf 15101206733) (lf 1071944682177413140) (lf 15101206733) (lf 15101206733)) (lf 1135041812513980628))) (node (node (node (lf 40134926016521) (lf 3473695) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 7379562404179991855128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 116011630624816) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 1044936279357980728) (lf 1827019) (lf 1827019))) (node (node (lf 5301854223) (lf 3473751) (lf 5301854223) (lf 5301854223)) (node (lf 59926672416781) (lf 109964048269376) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893165191) (lf 765686706665242632) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 1044926379994775590) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136283283) (lf 1134990677303123992) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 9298059827641410191404) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117504253868195217548) (lf 828739301008605196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484331) (lf 8560145035292481929272) (lf 16980484331) (lf 16980484331))) (node (node (lf 12550627467) (lf 83572547584016) (lf 12550627467) (lf 12550627467)) (node (lf 4362543145) (lf 1071979316391034894) (lf 4362543145) (lf 4362543145)) (node (lf 64327135043605) (lf 9002776801278559600660) (lf 64327135043605) (lf 64327135043605)) (lf 1024123))))) (node (node (node (node (node (lf 155655) (lf 8255332411) (lf 155655) (lf 155655)) (node (lf 1288063580369010702) (lf 98965710602256) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 101717107974297) (lf 116008409235476) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704738771093) (lf 6789203541226405904404) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 79791760605869320014209030) (lf 3227941) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981128999074) (lf 8265096191712208519192) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4228309023) (lf 134154579509296) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 1044939577892864062) (lf 1728667) (lf 1728667))) (node (node (lf 113810124972175) (lf 3408225) (lf 113810124972175) (lf 113810124972175)) (node (lf 130303739125901) (lf 138551351017536) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 936823494652854280) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 8560118003799113007142) (lf 15906709733) (lf 15906709733))) (node (node (lf 810731505810817156) (lf 13087604776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864341) (lf 7084387492795500675124) (lf 64325255864341) (lf 64325255864341)) (node (lf 1695823) (lf 1098955282677366796) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 8560226100085774745656) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1597587) (lf 2072821) (lf 1597587) (lf 1597587)) (node (lf 123705863954585) (lf 8265006115321614434320) (lf 123705863954585) (lf 123705863954585)) (node (lf 11585104751532957909034) (lf 129757338665068) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2023641) (lf 765702107344224292) (lf 2023641) (lf 2023641))) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (node (lf 1441187619047669808) (lf 1062972120357503038) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353237) (lf 765702099828031524) (lf 16980353237) (lf 16980353237))) (node (node (lf 26939175837705) (lf 3342701) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228210727) (lf 7084306415907579953182) (lf 4228210727) (lf 4228210727)) (node (lf 114912455598217) (lf 8707800026287440527368) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 8707691958588081111082) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282175639) (lf 14228414548) (lf 12282175639) (lf 12282175639)) (node (lf 12148056213) (lf 7822320312737077985344) (lf 12148056213) (lf 12148056213)) (node (lf 1712209) (lf 87970460073998) (lf 1712209) (lf 1712209)) (node (lf 1958121) (lf 9003083072441500418116) (lf 1958121) (lf 1958121)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 123155503644696) (lf 417827) (lf 417827)) (node (lf 12953542837) (lf 1044957720103157796) (lf 12953542837) (lf 12953542837)) (node (lf 5973385241) (lf 93469226172458) (lf 5973385241) (lf 5973385241))) (node (node (lf 11476885643) (lf 3178821) (lf 11476885643) (lf 11476885643)) (node (lf 101716168319113) (lf 116559775957036) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 6567707497755597504520) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 7231925407792333471780) (lf 843877) (lf 843877))) (node (node (lf 114909770817673) (lf 3391869) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737416572945) (lf 8264979101420431556638) (lf 35737416572945) (lf 35737416572945)) (node (lf 15772278987) (lf 765699906978791436) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 1062950674377408560) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 84122774184073) (lf 810740302842593320) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 950373879711924232) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448525) (lf 7674674275065304383502) (lf 14027448525) (lf 14027448525)) (lf 8389566579))) (node (node (node (lf 13355786375) (lf 3457297) (lf 13355786375) (lf 13355786375)) (node (lf 99517145063557) (lf 9297933715856727310360) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356244535) (lf 950367284923760682) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007699) (lf 129753110380592) (lf 1007699) (lf 1007699))) (node (node (lf 112711552868493) (lf 3539279) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 113261912113206) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7822338331541218279556) (lf 6567779555349635563528) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 8781505953182282924068) (lf 1925315) (lf 1925315))) (node (node (lf 7748434236364146507923) (lf 1135014318145765392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 7822338313941447966760) (lf 133602945163411) (lf 133602945163411)) (node (lf 112713566560397) (lf 6272640659568023879692) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 9002839868166017318962) (lf 16040943787) (lf 16040943787))) (node (node (lf 7969822186296669536392) (lf 927847087293972544) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543159) (lf 1062972117002059788) (lf 4362543159) (lf 4362543159)) (node (lf 14027399313) (lf 6567779561946705330196) (lf 14027399313) (lf 14027399313)) (lf 1135041811574325428)))) (node (node (node (node (lf 1138821) (lf 16846315707) (lf 1138821) (lf 1138821)) (node (lf 105014166282395) (lf 109960827043856) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115288703145) (lf 116009483894820) (lf 106115288703145) (lf 106115288703145)) (node (lf 9003002018649834406084) (lf 9002812830075578630164) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 92919001325703) (lf 3162407) (lf 92919001325703) (lf 92919001325703)) (node (lf 1384489) (lf 98966650126366) (lf 1384489) (lf 1384489)) (node (lf 106115691405495) (lf 1004407182454145074) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 1062957274937262148) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7600770206283894702214) (lf 3539297) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 15906218125) (lf 123158724870216) (lf 15906218125) (lf 15906218125)) (node (lf 57729796874309) (lf 8707664918298619166728) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 801734195516145706) (lf 16443613413) (lf 16443613413))) (node (node (lf 954862087049461892) (lf 13087703092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416622771) (lf 7822284277342989189172) (lf 12416622771) (lf 12416622771)) (node (lf 12322920481182758551566) (lf 7010591487311040937996) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484269) (lf 9003056044246666379320) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1409359877) (lf 16980484317) (lf 1409359877) (lf 1409359877)) (node (lf 106113677861009) (lf 9298113855443775946768) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325099) (lf 1004396186398179364) (lf 12819325099) (lf 12819325099)) (node (lf 1728663) (lf 855774099891798052) (lf 1728663) (lf 1728663))) (node (node (lf 1138699) (lf 3178809) (lf 1138699) (lf 1138699)) (node (lf 57727112224777) (lf 112161460944936) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047669808) (lf 1099000917779185732) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 7231889378995314442276) (lf 1826975) (lf 1826975))) (node (node (lf 10035244958226898321416) (lf 3309941) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449600039) (lf 7379472335485979164702) (lf 7449600039) (lf 7449600039)) (node (lf 128107668906121) (lf 720654015100207116) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 8707746001783609655338) (lf 16577847527) (lf 16577847527))) (node (node (lf 12282224791) (lf 15033172035) (lf 12282224791) (lf 12282224791)) (node (lf 9002839869819446395028) (lf 8265069192104676802624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412361) (lf 1071944681774759950) (lf 53331750412361) (lf 53331750412361)) (lf 15906709713))) (node (node (node (lf 11074183301) (lf 3293443) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 7084306412609045069848) (lf 1466531) (lf 1466531)) (node (lf 16980074677) (lf 1099000915631702052) (lf 16980074677) (lf 16980074677)) (node (lf 729161) (lf 882798996190953514) (lf 729161) (lf 729161))) (node (node (lf 24740152582149) (lf 3293509) (lf 24740152582149) (lf 24740152582149)) (node (lf 828755251310133384) (lf 102266661453876) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 46734412161093) (lf 9002677715489687502856) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 8781451909986754379812) (lf 942187) (lf 942187))) (node (node (lf 936836693155233932) (lf 3359103) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 63225878454323) (lf 7084360464600666636328) (lf 63225878454323) (lf 63225878454323)) (node (lf 59928551710789) (lf 855771899526365196) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638012073) (lf 1071961172301299760) (lf 15638012073) (lf 15638012073))) (node (node (lf 101715631349909) (lf 1134999476013858856) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322663) (lf 122606285062156) (lf 135802505322663) (lf 135802505322663)) (node (lf 114912858284177) (lf 8781713106670514438158) (lf 114912858284177) (lf 114912858284177)) (lf 68727329169461))) (node (node (node (lf 11208417415) (lf 3293461) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 7527082313574408159256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 1071972721200316458) (lf 4362592311) (lf 4362592311)) (node (lf 1007643) (lf 855781796473192498) (lf 1007643) (lf 1007643))) (node (node (lf 918828891648401546) (lf 3391829) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055131661) (lf 105565599039546) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 9002749773083725561864) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 9003074047650059616292) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46732801122309) (lf 810737553325326360) (lf 46732801122309) (lf 46732801122309)) (node (lf 8929043885775664726162) (lf 7527082324569524437036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510062301325) (lf 6567806579146423091212) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 9002866889763781591090) (lf 1941613) (lf 1941613))) (node (node (lf 2080595987) (lf 1135014321366990912) (lf 2080595987) (lf 2080595987)) (node (lf 35737953542185) (lf 1004393985898496014) (lf 35737953542185) (lf 35737953542185)) (node (lf 696403) (lf 8707601874500905631764) (lf 696403) (lf 696403)) (lf 7852597305)))) (node (node (node (node (lf 1138823) (lf 14020088513050675347548) (lf 1138823) (lf 1138823)) (node (lf 105014032031887) (lf 138548129792016) (lf 105014032031887) (lf 105014032031887)) (node (lf 7084382990303170461848) (lf 122606956314666) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 9003002017000365523092) (lf 8781478922788425629716) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110510650499205) (lf 3211569) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241189) (lf 109961766567966) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144299327646) (lf 1099000916571226162) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389402717) (lf 1099008062188847212) (lf 8389402717) (lf 8389402717))) (node (node (lf 927828394254614662) (lf 3178857) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288686607) (lf 138552156323916) (lf 3288686607) (lf 3288686607)) (node (lf 99135754527527676485877828) (lf 8560117987306438590472) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 1044928579018031146) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080579607) (lf 13087752250) (lf 2080579607) (lf 2080579607)) (node (lf 99517816152213) (lf 9298113875234985246772) (lf 99517816152213) (lf 99517816152213)) (node (lf 113813078204559) (lf 8707718963693170966540) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298226494919463764140) (lf 9002947961154144174142) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 2483134469) (lf 25636487230) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837821472912) (lf 98966247473176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12550824091) (lf 1004400584444756004) (lf 12550824091) (lf 12550824091)) (node (lf 2023623) (lf 1098968479770247204) (lf 2023623) (lf 2023623))) (node (node (lf 5033271307) (lf 3350935) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999369) (lf 138549740404776) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581247) (lf 5239505895649074839560) (lf 1581247) (lf 1581247)) (node (lf 193520556802136) (lf 828752495148138532) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 79724190736521) (lf 3424633) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477613) (lf 6863008537417445982238) (lf 4362477613) (lf 4362477613)) (node (lf 8560262138234951729288) (lf 6051198665889813790732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 9003074050948594499626) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759301641) (lf 16912449603) (lf 31337759301641) (lf 31337759301641)) (node (lf 11437260579666835947542) (lf 1004380791356112904) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 44535388905489) (lf 8707610878401625505806) (lf 44535388905489) (lf 44535388905489)) (lf 7852679219))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 7822176175558769311768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980123821) (lf 1004403883113906214) (lf 16980123821) (lf 16980123821)) (node (lf 14564368585) (lf 1071950180540858410) (lf 14564368585) (lf 14564368585))) (node (node (lf 9887797121270329483274) (lf 3424585) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1044936279962452104) (lf 113261777895476) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 117111747322053) (lf 855771899257929736) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 7674674287159932289060) (lf 1990885) (lf 1990885))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 92487031319405306755432466) (lf 7084369471799921393704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 59928820162573) (lf 1098966279404814348) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 1062957271447273520) (lf 7315742763) (lf 7315742763))) (node (node (lf 119309428007061) (lf 918833285130780707) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 950352989259120652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556937) (lf 801728704534691860) (lf 123709085556937) (lf 123709085556937)) (lf 139104664461525))) (node (node (node (lf 13745036271623) (lf 3359007) (lf 13745036271623) (lf 13745036271623)) (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 532543) (lf 116010825220144) (lf 532543) (lf 532543)) (node (lf 1810635) (lf 855785095008075832) (lf 1810635) (lf 1810635))) (node (node (lf 2080514063) (lf 3359063) (lf 2080514063) (lf 2080514063)) (node (lf 59926403964941) (lf 116560715481146) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503794375) (lf 8560036922513145774088) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 828753594659766310) (lf 7047258181) (lf 7047258181))) (node (node (lf 10182981059645284720644) (lf 954870333587488792) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339638579237) (lf 7379535393577343860780) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 8707628891700623392780) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845393964) (lf 9003074055346641010738) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10671579275) (lf 927853686511222860) (lf 10671579275) (lf 10671579275)) (node (lf 3825639465) (lf 1004407180038225934) (lf 3825639465) (lf 3825639465)) (node (lf 1990867) (lf 6567806583544469602324) (lf 1990867) (lf 1990867)) (lf 206715971371064)))) (node (node (node (node (lf 1204363) (lf 1711436585663037532) (lf 1204363) (lf 1204363)) (node (lf 8191210140627843072142) (lf 7084324422609508073488) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 864792845361676440) (lf 122608298491966) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1540279456575832086) (lf 8707745989688981749780) (lf 1540279456575832086) (lf 1540279456575832086))) (node (node (lf 110511187435657) (lf 3277107) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833174537) (lf 123155906297886) (lf 31338833174537) (lf 31338833174537)) (node (lf 105565935550622) (lf 1062972119954849848) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305045) (lf 6789149506826970382372) (lf 15101305045) (lf 15101305045))) (node (node (lf 44531361898509) (lf 3178861) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449485351) (lf 123159530176596) (lf 7449485351) (lf 7449485351)) (node (lf 99135754527527676485861384) (lf 8707718961494147710984) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 8707664936990316838954) (lf 7047274567) (lf 7047274567))) (node (node (lf 3691241495) (lf 13423370312) (lf 3691241495) (lf 3691241495)) (node (lf 12416622741) (lf 9298059833138968330294) (lf 12416622741) (lf 12416622741)) (node (lf 8191291231262545068174) (lf 9003056020057410568204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 8707800059272789360708) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 4630814725) (lf 1843393) (lf 4630814725) (lf 4630814725)) (node (lf 1008911880453030032) (lf 109961363914776) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105015911276715) (lf 950363985986175012) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 855775199403425830) (lf 1777753) (lf 1777753))) (node (node (lf 13624254603) (lf 3473729) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402149) (lf 105564659515436) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581217) (lf 720654014831771656) (lf 1581217) (lf 1581217)) (node (lf 15101304993) (lf 1062939679261065252) (lf 15101304993) (lf 15101304993))) (node (node (lf 114909770817679) (lf 3539321) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362477585) (lf 7084387480700872769566) (lf 4362477585) (lf 4362477585)) (node (lf 5302231115) (lf 6789068428839538032652) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 1098976173398310960) (lf 7047028777) (lf 7047028777))) (node (node (lf 10330573011789929414664) (lf 878301993499017246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107957927) (lf 950352988990685192) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396644407632502259728) (lf 855761998687109134) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16577880243))) (node (node (node (lf 4764852231) (lf 3244301) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 6862963498122637312024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 138551351525548) (lf 950357389318963242) (lf 138551351525548) (lf 138551351525548)) (node (lf 14564270233) (lf 104464342564912) (lf 14564270233) (lf 14564270233))) (node (node (lf 112709673787531) (lf 3490125) (lf 112709673787531) (lf 112709673787531)) (node (lf 129204227498123) (lf 102266795671606) (lf 129204227498123) (lf 129204227498123)) (node (lf 117111478853765) (lf 1071944681372106760) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 9002839860469435924516) (lf 1990887) (lf 1990887))) (node (node (lf 10403094675) (lf 9664225296) (lf 10403094675) (lf 10403094675)) (node (lf 133602945179827) (lf 7527136365566029725736) (lf 133602945179827) (lf 133602945179827)) (node (lf 100344827939109294114947084) (lf 6789140486433576091660) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 7010591508201761865778) (lf 15906726091) (lf 15906726091))) (node (node (lf 119309428007049) (lf 878307492667850806) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558581) (lf 950360685840629772) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709085556881) (lf 1098966279941685268) (lf 123709085556881) (lf 123709085556881)) (lf 1135041812513980596))) (node (node (node (lf 40134926082057) (lf 3490079) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707719) (lf 7822320290746845429784) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228341815) (lf 127558314950704) (lf 4228341815) (lf 4228341815)) (node (lf 2056415) (lf 1062950677867495480) (lf 2056415) (lf 2056415))) (node (node (lf 87420906365067) (lf 3490135) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403915789) (lf 112163071557696) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503777927) (lf 7674611221371986198536) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 1062940778772693030) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190661) (lf 1135014318682636312) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412517) (lf 8265096202707324796972) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 855760899175481356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 8781505964177399201848) (lf 15906726093) (lf 15906726093))) (node (node (lf 837756402512576650) (lf 6346364587667236257808) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543129) (lf 122606285127700) (lf 4362543129) (lf 4362543129)) (node (lf 102762974726248130400632900) (lf 801722100888240148) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389615675))))))
set_option maxRecDepth 524288 in
private def p32768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c66580110b3641547ff8421070234341b5830120b109ae2cd90490b360bac211871320ba349c38b8d2b10c209ac37886d306ea406469184c3049200e42ad87751246212446584d5200617ec2fe8289199600640c7459b88460dd4683824904de09b4389804b1a4e417c7e24423a0aa3ffc21083750492108c2cd8d150e6234344938d2b070e4042493c2492039166e21182bb0b36400c12490551ffe10841ba871704ea00448118d0d009e332c0258cbd00a6003c68382e70ec2349c17e89d08b3734ac493859b1a19249e15d84230702332c80183751f6a013c82a8fff0842092417380bd202e28822cdc42320aa3ffc2108375124e166a808cccb009e058413a86d706e1249e1ba842320aa3ffc210840908b5166e124901088470c0482884231a1a0c0482a8fff08420dd4124859b1a560e1c665816120b20daa2cdc3010846343482a8fff08420dd412487bd20b20db2211c301209634541bd8d2b06f2332c82a83011ffe33fc2118d1d04ca0dd46838249178e2f2480182bf062e0c646618d2900d61ccc14683cd079e166c4935061904e1f92493c8270fcd214e4298926911f25044475055848a33fc18082471a1a091482a8cfea0bb0c047e24fff86ea341c1248fff20ba0bac137826d0e26012c693905f85fa32f282ec3751ffe092482e8713061609ba82ecfff10a234ac7e2830119fe218469386fb06ea4064691901b20930c2465e501b816a156c80982dca0330924029871904e53f164288d2b1a4e0dd46838249204209bc1368d230da60034025804f197a15fc665855b07020e1c80c8d0d1a2a0efc14648619a4e0dd412487530eae33fc1808fc504d92146693837504921c5c13782730056012c0298cbd1a4621443ab901a90a3349c37e855b0eea2494428886101b202d480dc30119fd27466918cbd1a4e15fc2ad89d09443092413a87191a461c4c6938d07197a15fc2ad901b1441245636888531229405e1758d070492003c05e8275197a1c4c17e8d269fff3ffc6868d070492412417587311a2a0aec80b8cf48e630dd4124837906f6332c3988d2aa0933ffc68683750492412467f900305760afc68a8d2506f20dec6658d2b009e1c5c13a8309061632f469380b50de61d5c16e8893108a247c3ba905b8a9a156c7fa8d22a093341c12490471a3a412468a82bb19ea0c7c18e8d2919861d9c061842f05d141261ba824906f20dec6658d2b06021cc6027871704e9166e303860d0c7a14d4264806d0b361cc428050479a0e092419183211a52330c3b380c306020b927ffc3751a0e09248248ccb009e05848238fb504ea1b5c7d9905905ca3ffc0618d1d0642330a823d05b060233fc8238d068ebf1d743af868ea0b333fc82c8d06a0b70c0467f9049199605841ba8d0704920dac82cd003062a0f2468e5049a09233fc1809054a0af0c6c68e505586ea092482a86d50dae10d41b8801f05cd41561ba9053849209d40078011086a0dc437282e6a06f012c65e800f1a0e092417e8d27086a40da827c8290f2d412616c9049209e41468258d14a09f09941ba83871a561ef4826c8270fbd41268268d15070e4124695504d85b2412e15d9002a0930dd468382490e2e09d40089023208f10b4822c3151a39410e006800f05121b7417250418ec20b9281fc15906a1227e426889ea07b131c029871909d140ee26380530e3213aa81cc43f1fad40de3b082e690df2144437503584e21c34818453b848e0a841d9853aa06702f4172453b8a76001c1aa50318fde34922c2c62907b115fe2c286770afd40be00c84f9031a197c29c502d924a40ae4818860a053217c813c9311195409648f8774a0471ef41b850218492014c38c8270910f24c444349d196de27441bc837d1a2a33ac1378d070576406280fc76b01920b9a80ec7170f7a0dc40088274a037030c4e882750daa0b9280cccf513a2405e801831d063e330c69480c3202b1d9c17250138eea224c4a0891ea0230dac1b680110dae09d2510ccbd1986053408e8a20a01f1a7c32a86c4822b254443b41138226005c08a500d81921a3a805c7f9201312bc49b89391179401e49d900592562362801ccf51a0e0c4c67f50018d56196c2f286c499db1aac2f986550c79333e14e829119d933166628ccf06fa33ba662c38106fe33127eec6ab0b8a15042cf45298d5a3f72290c5290a4218f25f1cbe317ca18f27ffc24f087e0dc437282e29ffb1da41724ffb9022203c3774ff99f8608847fbc1f7005114ee390827c8a6b14ec31285349feb131c306871509d93fce3b287630d1d3fc63dc883d0fbd3fbe32f81e69fdb197c0f44feb920e3fa64a488ee9fcf25244834fe58e9e14e27f1c4130306079a7f0c6ad09ea15042e1859e9fbf1aac2e58fdd89ea168a7edc5410af53f666788d03054234227ebc76705d13f5643b895110e13f4e0f98805040e3f464198fcf90fe24344ac4fcd8fd61bba7e5c76b0d1d07ae7e482e7087a1a3a0f0c1eb0c5207827e4c43b018e0b9a474c8c9128623a27e3c7570ee53f1600782e49f8706a40fa82208f270fcc25547838f061e4c3774fc183f2086a7dfc34d076d3ef632983ed0fed3eee23886b29f73078c0f2809d08313ede32086930d6d1ace0cf8204817f193435940bb817602fc3474fb58dd21b5402782749f6705841b74fb18482096a7d7c04901d9) (ReplayFast.packedGroup 6 0xf1e39b87350c7901c61258419078e18f439b80708dd31b94374816506e1347602480f099ff24f4661c90d10e92e1e81a8882908b0e7c5c345218e1614843a84759861e349a398c84520661d6412781eb0e6234741e48893109240e41748cc319fe0cb4694873320620a1a81cc06b17920b5c1424d078ec202f418382e68e63341c398831519fd218643088848e6340cc683824f06460c8439850338eb207ac683824f085a347418d8323064233d46948cc30e66249c818c7a705ad2f263968bc881e720b4387879681df03bc00780f287971ca43df83cb0fd9406e38a87de892f085424b50118d3e184a038c0710511400e06182e49feb1b2c3ba4d2b8986156c26a4d27809203c482584629a4b1a3c05d856701e1332e4148462919f240c4674cbd911e220a2b4c5690af21a3a5c3c1cf083d2dae0b08a1f8092061a50ec5670d1d247e3ab8778913b1ca4377489b89f200a244ac4c30bfa134a3accd07108a1d641df824f112a0a343998d29063233fc21f83231a3922560358cc3062e33fc21f83211a391d6642283bf0eb2341a449c24f0dba1b94146801906e5212612788488eb3093c3ac8849802e007c14686df06e51d661278849051a0064035837319861b9418b875890931b7439982e91a520c6467f48459a0e093c67a831d20060c7c18d8cc31a52347406190388f031d543b9476781620474069475985d233fa25cc6570c79108e028860d031d0d4e3c086ee84d701447fa41eb8ece33fc0f584211a0e0c5468e84230eb2098450f82bf1a4a0aec68a87ef1a56209c25b845c83d707ac3b38cff1a0e0c5468e84230eb20984135835309722e1a1a9d0110ece33fc68383151a3a123c21181eb0eb209841358ad083d71d9c80890591a1a33fc68383151a3a0ec418b8cc308461d641318a1f057e349412281eb04d6226c210830b0612349c65e87570de602d416e8893112a2114424891f113a1dd41a9903f0f6e332c82d8d2a8eb31d9c67f8a1d0eae1d6469387a31a5128763b38cff1a0e41142118a1f057e34943b38cff048a07ac1358d0704920c6418b8d29198640c45b5889b067e33642108a1d0f4604e46938cbd0de6406c69180530e3209d2818c3a9206234aa5b5c1eb04d612e45b550318846287c15d8d15057e40c2808ca1f0ece33fc6838249202140760fe81fb0051404618c83171a52330c3998bc980d60a3250fc767200521764a1885c9087210c005489b89463364428c21509391d9e68388511a2a1d9c2528d1d085e40744288d151a0e1d9c2528d1d085e0c042118249057e2f241714767860207ac6838249208e347444d8cf52022005c05e80c3197a0534661811d143e0c9469487670e660b8c247828ca023226c67a8423057e0c0412482e517931d843b387b4897312e466c489b90a2108c13b82d50f4e226a5e3c24307660d4a44dc89b1a0d211e423800a91370c7c694485188460aec67a8d0720ae108c15d8cf5085e21420f5cd0704920bac0f586d50e26349c17e82f1197a40cc67f41eb85d6341c8248ccb113600ac01a803d197a348c8088d2705e233fc1248bc7179202f40f580f091370bac8248ccb1a0e092444d8d2705fa0bc465e8cff009602f413a905101e11da63b4868ea0a30e4468683a91a560e7468a80bd04922f1c5e490550bfa414282ac54d017a09ac1248bc71792213480b90519a4607ae2ba856703d61da4347843b05c124c6498892291370bac44d8cbd2023012c124901104e9412e4178823017540461d48d2b073a404468a44ed898e15dc276501789861c042fe84d491370bac8248ccb1a0e09241778cff0ec2226c69583a9202e0b92824c249009e0e9c13a489b8f8a0bac68382ef19fe09243b08fc904d62f1c5e48169113609d41c8839d1a1a345481b8d23209641242b2504b898e13b43cb903d0d4e15ce32b86128acb15cc2b2868ea0931d84124843d05c540de0ac87b705d6130c38085fd109a13542a68797102a408a44dcd0705de33fc175826b0492003c029903705ce348c68684210bfa091c3db815906ae226c422886b02e9108e1358d070492108c17590211a46130c825827104de003c015804b009e32f466582ef05fa33fc69390370ec20b9c1d4839d1a1a113c6958d150f2e1c042fe9048a097108c17590211a46130c1358d070de21c4c38b8d271a560bf41788cbd19fe012c7ff80bd074e0e441ce8ccb1a1a345407885fd007a41262a6884d09a940d64a0889aa0471f440ba892f90de24ba80ec85119e940463f787ad1a493f16036863c9443131c27649d180e218f2496c9291259248643089208847274469582491f8a0e7468a842300960c2481a44239f8a0e7468a83911a1a0e9c66589d11a5609ac1248cbd006a28848108d2309861c042fe884d09aa1534211855b1a4e1c4c3b082710f2e003c22782e6909b05643db8247118e2334422884d113621b41aa83ed02e53f1613590191a463f143898d271ffe32f42bf855b14422dba7ffc24900960c241364fc5849209bc510c30108452746124871708460ea4180826e924f01ac14448619286225a428cd0704920c7c18e87319a52330c0618fd68b370a1414380170dba0ba2211ccff1a0e400c18b842300d6330a211ccff1a0e0924801831905121ccc694426b8846166c175826b1a560c2c428426b86ea108c124826b04e6)) (q (ReplayFast.packedGroup 6 0x3f063578fc084371abc10d421d8d5e08722ebc65b0bad449e24a91269a0f0934683501f849a407a7e1c6af1f8546760d081e284431abc110519b9f2217f47c1519989ee18f28cbc66d0b19465627a85cf0a7102fe0cd864d038642ec05f51938a8216027eac1971fa9464687487f6a31f176c29947d78d2e1ff44a3460f8be61f5c307518d8e521d428c5c6ad09ea18f28c4c489223121e68758878a30f07940f4817b21e942163579084a30b01d42668532a30712540d783d4a30317f464349318e7214c22ebc6ab0d42175c36248cb9262232a46fc90d11bd45fe462894c90eb01fc43a517d81fe040c014517b8bce027c0f186390a71251e3258946a2671ffc82b48d9832e44ca43ac5f30ca6100439f8cff0ff2187449d893d1256243446c88750a3606f426681690c2133fe329840100fe1cfc0e18cff0ff145e611381e48b8b1a842e2857aa2ef089c83a51758d56089c80751738c8a1f244a3c7f7126a25244a3881aa2e324d43f9516f8d6221028b6c40703064422102c197040944ee2d7913aa1930924864516b82d242a28b4d0330951202e45c84ac9013202c40486eea2cf44fc7db48d79272235a3bec7870ef9459645e84aa8efb1df437751638346088c04f81e2a20720148815161900a11b48afc7f922bb421c499515ba08e1fe28acc80508fe20ca82dd1231167416c459508ba116186c885494f900a1fe44a78932a2af192c4028485211542b635784f50b9e42b28aac3eb0ff13f6632c8fd8a2a7039401446018bde1802872d0e5126d454619d8aa2a29b1e64294513b89e2147243bc47907fa065c329913b10ed213e0058903109d3f663ec8fd8a02b093480a46138be61a9c309490b92162434460914ca29f027c2f38150a29b0ff489e514b83c2078c0d38418a083192c35b48f58cbe027c0a98151017203c402680490a6618e40f148c5921a23d2434c8c510d123864a888e0838b093482041bd838a186c0de5149891244e28a3c8a71171429e2f990a68e6f17cc39b5145809a03aa8a1c90f2283230c25844a788de129a86ac949114a0e2a307c4dd0c1d15ce2f986a70fb215ca7ecc5f30d4e435215bcefd056e3f6289fc90b121a230489ec33b096144d61fe9134a277254445c893310e212bc3fc82b5038544e613c83baa26f17342945135867612ba899c7ff225144c62f990d4a25f0ffc896c7fd08ee41ba831c7f707a70f4c4a3503988d6065c255903920c5428e19f80f7214612b2895d065117544a6242910aa227194c8895121a1ee1fda4a7c951129e4482892c7fd224905f60c2817d0051449e35781af03f20882892c7cb20ad448e4029121890620ca88fc6390c6e0f5288ec5410d1d446e3258fb70f9a412a88cc6970ffa422a43bc877129e445e10291158cde20ca889c1c1222333fc3fb43d3929224d21e8c3d10c760f4a887c7ff221b1f2c40d510b9fa20812884c1a7220f19640f251058bde1f2430150758d5e41d2881c46d20dd44061029039095d43fe2ca8112a1fb40cc25650fb900a20ca846c67b0ce64232839c7c920e543e604f8feca1ef3fa449a50f58126022c01450f387e643c63e687f6a1df102c0f481e50086431a876c7c920b1415e325869720ad43ae4a488b2914f254445350e9a0f624ca47bc95111ee187a873c66f20ed184e32c8612a1cb24e448486b69187231446150e392ae239649588e4a1c31e342f08580a18b122c86250df890e1aca7dfc3e31f7d4376402847f2115436e83e86b6a1b3119c25550d78bd234a286ac1830c25434e3e49030a1a302ec01450cf80f6334a866c5d50b45432e3fe9076a1931c3413750c18d5e4302863c6af0926431c030821ea18f1abc249908f1a4e07d401450c58ffa42e685c86b2a18719242dd86b4a18312447e05095917223044a8890d10ee242c84a8204a02317cc80850bfa0e2065c48782051103231444050bd8d42177c36248a9927222a285dc90910e724e443950b99f9e41da822d045040942de3fe906ca16b187c438895111ed42ce45c88c112a2243443b890b040a42c633286b6a0db11cc8369078a06740cc4a75091a12221da7eac64d03e63f5410250af8092061c00f80f0a15b041c2cf50ab8be61a9430950a98be6184a853c4d70c1d42960cf9062a147230443f8206a14317cc307509f921a242a84ec16106d53f567ea81c0815b06b427c863c815702ac00680aca1370cfc2565099867e129a84bc0f70411425630d86b6a1271ffc40d43e187c20eda848c9511209423e3578493211b06bc10d508b8d6e4226482908792a2253c419508583ee03fc10c48ad918a22b2841cfb7210312ac83fc90b121a2302477d05b11dd41f6482907b92a2253a83cc473106541de2458832a0eb12540d78fc0a0e711e482c50718c9a1ada837c83320db253c4a8906b917212aa834c7ff033e0d3423e84291166252443c8204a0cf13d429c50659292251a831c46b03e6081282fc8f5121a253440d48d591de252446a48f1927223c282ec5ef0c82180c7f58fb6a0b725244a950598ffa40c44a3894912a620ca82bc81b0d6e3f9e7f38946a0ab069c0f250518f8a206a43fc90d10fd412e3fb90479216243449e5045895640e643b903392a222e2818c7fd1035403e0d18fc09a531aac8074d2783ee086a12dc03f04b51cde35284d70c211cd61ff86530385) (ReplayFast.packedGroup 6 0xde42145277817a0b9293acfb724e7439c48251c98b8e1682531c047144121a6265868e8263298c51a8ac715922b2c2f786930ffa3edc48289071212243c83d8fe920ca23f443487c92392180c40b87f70fe620c40da876f03721ce43cc88f70a0e2b043da85a70b9a17642f38ac5158628142ad8130a4e3411c7db526f8d261ad27e8c7fd1fa149b63e79092a12f121c84b526b8ed60324172526983e6499e2408206a1bf255486f5265809609d23a6c7470e9a1bba90ac75b0ddd482e81484d096ff03e490a858e94cb07cc9054a6394ca298c3268b7e94cb191c3208a64817f01e405f526391a22232930c71109d1497e014925d83ee042410c525b8bba34a292cc5010c79495e2ff90f70fe5495632e92538d4249462ee86c4a47f0f7491f524f91a624f26b0cd91070a3582926c94508ca421a925c6df0fbd492684f86b68f771eec3ef52478e160b5a3c3c78d0f0e13a2922c0b901d5490e1f187f6a48323f43fb523f80ea07a291ec1a703d148ee27a859ca47342144a352378cd6157a91ac04d09cd48ce31d81e4a4631a2c2c0522f8e2a13aa82ec4f120b948b634986410b6a133c8e0522b89d61c442c0522980d60a32913c7ef1cfd489639f91549fb7171c7ed502591f64092911c8fd0fe5475628787390a264752910c09d03c1487e04e81e8a43b0d943e1521b8c4a18e40f352198e32288290bc1a303d11ace23e81f30d6548563368202a4271334300521180ca0b42907c4cd0f8a4282906c0f91239482e2428204a413013427451eba3d6255a903c8d70a3145ae32887c50c2e133428f916b0a31481630e81c2826303ec098520380c2029a900c0a723ff00640c3487d91ca21f28fec8090d1d47ee1fc87f6a3f3011c020857ea28b15ec05c9144a3ef012407551f591c241ec8fa47838f06150c2bd435f8fd20d7c3e151f58b1647ce3358830a1cf045483d90dfa1ce437a8f8c3f90f9a05b488951ef8dde47b62a3879d0b3947ae472858ea39f1ff447c88d312aa252c49e91cea3d31ce43da51e78ffa20c27e8c0f7091a3f44104484b8bde14e429a84ef099a212c7f485fea3cb07e411051e38086029a8f0c01f030d235646a85fea37306ac8dc51df818640528e6c48b239a41da8b5c61d0fde070a7f9c7c522d516667f985990a9547761f687f8a3b7133c8e451d983360fb40e151d789e216328eac1eb05ad474e2a1868ea3a302e40784951836225428e7c8310fe6205c3cc87390ede1ed28e6c959239721fc10451c98d261f247db8feb9fd617fa8e3c8230d1d23ce08a820291bb438c2c5455d899e18042ae88dd11e546be34987cd235d47162c891c3a1c620d28e0c6011fd2241c35a51bf835200a28dec7fd106546ee0658028a3730d740b351b78e2a13a2398c73106ee33aa3f3c5410b391f863f386d70fc146d63e4869b2367448430148619f6221841a451b18df23ec28d7c6b51fd6180a8d6c1a902cd2e1e5c38354a3571c2c27451a98cae42a28d3c8fd0ca61fe28d2c42108bd468e09e8095126d461e05e80f09087210c435517b80a61c6413a50cd822a431e48286baa0bb14fc2c550438e720b5a81fc35b07a140de850902f80a213a27fcc5410b3d09a613482671441211e42388569fc713d429840bf87d202fa7e9c043008e1842695c0670c79333e027861492a306ac014494986f640da4a3c659230d250e34b8946928306bc863484d86f6213249cc00d205d24de3578ff89257197c8bd48d983e62362494c69320b924762428fd292271ab4866425b8e0a096a056c6af0159166e126859a8f031bcc3c049118dfa34aa422c4bb1089243614d8cce9207091c81f4901849a410a47fc6591fc50d66123835886ab091c1aa4357848e0d5a1a8c24706a10b7612282dc89a3130c26844d38986134a26ac4c309a90966120825884bf090412f46038bde180a2ffc5ef0bfd0976120825c84af090412b48d3921a234a423c943108d23264a188c8910b250c44248dd92562372433c92b10cd2246495889091f324e447c48fd927224da46dc94911b522964a488a49163254445848b7916e2472468c8b711a113ce48184f291d7240c475485992062162436c92910d923ee4a088fa9087250442146d192261b4247dc9110da119c648086708c3f23f430f48f991f6187a469c8ff0c3d212e47c861e89e7234c279400b9096002a894c80503e644a28d0c72104fb090c13e504d8e1241328cfc01f06e1429e32b86a5214d458e0d1821a8c1f1a9c30750bd8d5642f284ec65f22c5349e3578d26a02f093c84e500f8d5e403a801c03d202d2f261258bc89ffb093480149278496249a7ebc24d1ff93f261268fd684eb092413a4273849209ca272c4c709c913ae26384ea8f8717dc3e14d0d849a3f220b3c5f902cd09be124826e84e30924138426d849209b2145c24b05150a36125828c85c3093417046c58d561b12144c24b05110a1e1258286850b092c14246178be6185a308c5f30c2118562f986148a97132c2a544e7898e139a274c4c709d1167e356859e8a03132428042e9849a0ba2171c24d05c50b9e12682e685cb093417245a18d5a16822cec6ad0b39168e35685a28b4b1ab42d24ceb83d633aa398c7311a190dc6127837086e7093c1b9436f849e0dba1b5c24f06d50db6127836c9f67093c7d9421f8d5e087a10cc6af0431))) (q (q (ReplayFast.packedGroup 6 0x2cda963d2c701a54e0635586af04752c9e3499156964b1abc59286af08da1214593537f827a079a9bec49d07a93166192831f17ee4d8c62c537b88b2114c9b653798d5e12729bbc05b04f94dd628a874098e34dcc24f4c5398e20c5c5fe4bf3880a127a53ac6f90e3a29d412c4b5b8e3a1d02199c6ad0d5e0c6418f832518a62fcc03580b9022d0cbe1978c5526c60ccc5fa4b2596b611e45925373880e08e29b8c40703d14aee35792baa6df030c7e4536d8d5621029b5c1e7047149be35c86bb0cc218642c64b638c961aea5b0c64124dd2d7e5b18b610b562d7a9b4c061021d4d9e3998926a6cb00dc12b53638d5a1abc64dc0c300d6045a623cc47193631e41548c3c988f311c63f82ad1865311e15282b3188d4d8676f8f8f05523d22771cee3070a3e6a9afc2a9055e340a9aec0311f614d6e38e86f914ea3fd601b8fb08d8f1b1c7fa535991a2216a85ec65d046242f2866c0f90b66433410353578f3620d29aac4f10b5e16329a9c65d046607929a7c7bd06dd3d869a78e131dae0df47b0535187060de475a534fa69e382c1c18ec8a69f0ddc1bc8deca69b1e7c27d859ca6971a942a085c70f1213842bd51fd8d5247f29a4c52b0e16011c27553478c9216bc35a534582be030401453438c924c3a998c6490d7547d632484f10b5e1e6c35d91f512093c160d784930452087a720c95712b2239484f858b0c321ad2678c659012606040f14bc78f6e2f1a672c27909123c12526c3f707c60fe45264ce399ca0aa414e82b519c5339667282af052e33c2672d33119c9336e66d8e41052a38ca9a0c023002a03c299fc71704dd4cf6025826c883b103c20e533b817647da99cceb31dde0bc476053379aca3bbc17e8ec0a66b0264999c08f00514cc61518e9a9c1f383c9988f3d05da3b32998c2f105ea3ad27b3c01f031d383e78f8f0f05f63aa2703c0bb23e203aa6f3ce071c1e3b441c38de69c1f0e141c18e0e9c0f3d9c70383891d854cbe9978d5d05da35ea997c2f305de3ad2996cd6f1e1e0be4754532b8e2609ba994c049031d48a639992288e531ca43f653278b1e198435a53258e9e4a4a991c6950d694c86085810900514c7e02680b901d94c763e290a6a17719342dd807b0d7642ec8ec531b898a1c7c279931992361d0298bc24b04920b4a98ac04f0c2d4c4e02780530c21456e8ad86b4a62322dc3a0529d89ae4b0a94dc19f0c96122c94e9273a4e61ada421c02f040a082433481f103de016447c8175098a210a5c9c6970d2a2e4a7f9c8fd10e63fca39bc657214e1cdc3e2816925350ee6121824707714c3e34b86b4a61b194c0e04ff38ca63ef47f981c0a6171ef4984c70f0fbd4c16850930521514c1e85490a102c24c1602881869fcb179c7f252cf8ffa43a63fb90e9106142d640487ba9787066c32984f100f64b3c5e190b4a6073f0c9808221126e1a2c27e859ea60318e40d6859f25ff152401452fd8b46168431c868b04414bee32b87368a13142447b52f98e721fe2979c31d1c8947c6024804d0c2123763cd84f10a7e237441c517da5d245f47fbd2e9043e08740d68ff694e702540468028861b012c186440fa3e220fc2078a7315b548de05c81109707205c068923694e7103c8f892f3107a2e5c539840917064bde3269188a5eb1b5c1b652f394e619341ee8fb7121223f4945883d23e2103c56e52718142054253ac741116e2232539c40f107a47c441f841507ba29cc5388a75150e1f2493887f6a5e3201484452ef83f20872976c6290c7214da975c5db0a693ab627e81050b3d2cce17d8eac96632cc42d58b32a3e347c497583dd22354b0e05092c2a5d720f49755299a2b222b494c52eb882a20fc54391f107ba2c843e5869720961ada43cc87908514ba60fa81a904354b9e3e78928a5cb498c26851ad8bce054a834c1f523593efe0f9906888fb11f40cf8fbf03e622ac43f820aa5c71fdc1e9881ea3e320fc20a8a47107e102458f91f103362baa970c7410106216448d52df83ea1a3a96ec04101d94b6e29f858ea5b33efc96586b2a5af141c2ff51bf835a46fa53fc6450c9e29fa96ad24f0ff14b4e32d85e50a714b463e49120a59f194c03d91d8a24344842ff4fbf833e3efa966c54b0d1d4b2e43f88aaa2671f2c8994fbf88fa3efa94ac69725294b2634d87c920bf417c30152c7910e217a962c77110394b0e3a785e70a694a563e59294a5831f2c3eb4b958f961f245ca4db986420c8c18d8db8a57f013c95ec71704e94aee244848d09062cda7eac4851fa92a1e3258a86a573014451052b7906e43a43fc52b58cc61ada543c6450ca62a1a959c72b0e5218f2844d0890d690c36389830d04e94ac635784a0a55f1a4c8d952ad83360702955c7cd0d3246ca954c4cf0c014a9e8bf9030a54b0f4c81852a38f9646463fe919110654a863fb90470d694a7e00782e4a53b1994331910a915b22b44ad51b58c8a46d294dc19b22254a6623f8fbea52f43a48ac5295a0c6443a949c4f50b9a14e2859c471033e42cc2555291814610340d38fec94c7298c298528f8f1a3f6a84bc19f212d0646354878d0af5062e0c8801103154a3683d90faa5171f243fb52898e5a0a32943c7c910354a1600780a6a50703dc48e455d8c861572940c04b01d549fe0618028a4fb120c88c4131957e20fc55f883d026149ee1fc911aa4f3) (ReplayFast.packedGroup 6 0x42840c187de9027204c3474bfd838e18f25fdcde71c320ddc6f84bf98d2642225f3c5e717d924366718be7121a3a8c1538cf697ef131c264865f0a6d2fd62f0819097e72fbc79382fb1e212fbe17682f51e8d27de406868e93e7171c0c849f193e216ac2da89f293e327dc2d789f08323131c265819097db131c264809f0cbe14ca5f5cd7d1b260bc46b84be799c6342475e82951df92f966eb837f1ba12f867bf8ee706ee3db22a4c3ff2619040608085490b3d2f6e2e68fe2903f1a7c30844278c1a13aa212c4270cde109240cc8190cc6207a5ecc6630cde42fa199c33318ba32141968bf497a704845fe44ed809a1c442764bcf8b6e2ea25e5c00d001e045a5e2c76d0ddd08f6251936d04792f0603280a497771b741724b2da06620da592c337154519ce00980f0847b08f425183750ce611dc59281b310ee0e9c1d58183278231045e58b2d1776046460f814102722f145fb803127792d165a28c1097771bc438287030dfe32bc65a804d09d92c9623b84a30d561abc11c8b24968f02f41704b4598320bb460b4b2da74e31ea592d379183d297e386804b04e121de35586350d5e188c9cf81e48ce7128c9bd86ab0d5e19cc31183dd073e0e84854887717764aec2028b25068211e42368b47168a450c7db487787ba128c9bd86af17822f3c24d8405080e2a8c52f86af10ee440c5964a5fa206297a5e7cbc107420e3c1cf839d09460dd435586af1882302c6478cad00760564381825f111221b460f8239036605c25e0c39d047a4f046208bc118f52f2e251938697830bec1768ca71a0e31925dbc57b01e10cbe6088c2705f6306211ec4a318e20cbc5e5823d17ea0bf45ec8bfa847b2f2c5e0832f047a128c35586350d5e188c5e98bdb17b22f842528c8305fe30cc1d38bcf176d2f8663c82fd193d2f663558bd897b7128c3558c7b05fa329c5ecc82910812f4e9bd8bd30d5618d4357862317b12f2e5e0832f047a31c4251937b0d5618d4357862317962f845ed84a517ca2f4c5ecc3a704722f3e9bf823a97830cbc11e937b179e307460c84a505fa0bbc60f8c272742305a197c4a317820cbc9d88c1e865f2f0411e8c7109460cbc9d88bf6865f128c19793b118f50cbe35686af065e04f4089432f89464ec425186ab0c6a1abc311936b26f64ea455186330c6a0e9c1c9832f059e0f546329229063232a25e0d37b1776128c9b64bb789464e5211ecc71176e0e7411e8bf717da2f2c5f58bc117b24dec35793b497b30be45fa4bc189461aac357937297771abc23c846d165908f6251937b176e0e745dd840508ee18c431986350c46307c5f18c41047a2f9c5e24bbb873a2edc251937b0c6218cc31a8623177608f45e08be318822f145ec8be797ce2a8c17c8c7a97cf0a9c63d4bd989464e2a5e0c4a30d564f0c95d4bbb873a2f3c60893a505f230625dbc39d18e2128c9bd8bd317b22edc60c8bf5047a2f045f3828f18fe0a549e48c54976f4dec35586af17762fac5db938915450d5e3db8356976f0aa4153829117f22edc9e38bee977711945f382a717764e8c6118bb897771abc5dd4be7a6f61abc5f98aa297b31abc6088bed18662eee5dd849e847b1aac35781d9027a08f25ddd37b0d561abc1e28405080e2a8c11e813d17752f4e5e98bd918660bf41778c4b274230ba5ecc2ff05f20bcc64193a118b92f4e5ed8bd305f60bb45f38bd927431d8421782e298e3128c3558c711081329615482f9154531c665293b3094631c435586af047608e408c840706ea18c431986350c460e7422788292576329c5f18c410dfe02c417f93a098e31aac3578c70a74300dc9d053c98e5a0f1414353c7878a4e6a9ded3bd04b94f163cc87b4a7631aac9d88840994b4ecc65286af09464db424e53c3889e21029e0c4a326f14efe38693be90bb217406a53bf85960114138539b858a4e6a9d8c6af276132966528be517c212945ed4ca588ee128c3558ca510814ee604e8238994b31ec08e938126f60dd435586af105208e465381b305fa32949d48bc527724d9401893bd80b24eee9dd888a994b329c33e8673028e32942c0855715854eee42c8080a77318cc35586350d5e188c227823903ce0e9c1c98c4107aa4aea9dbc08310b2222a9b6c44f26d94ed6546847115754ece251936d089e4de49d953a589460dd4357839d073e0e3c1d08c1117fe306c61480370e06097c0ac87b7110640d41aa83570762108423393a4a76711dc60f53b1889e12729d7c55b16f14eb65508b2325362bb29d5cae908fe2bda611c28f18220a441548c132736308a9d4cc7b19320ac45e253a799320a9462053a58936307a9d1d3a3078a307a9d1cc13052230429d0d2c704bd4e7e11d814103cd31fe6198bc1055e31fa62bc72d05152e662428b98985730ac63c8c3305263152615d39f18560a9462b539f85320a4461e539d8f6e05641aa539b8e5a019414553998e660a1a5dec06b05092eee5de829105362eea5decbbd054e30aa9cbc7550ee94e5635586af04714e4e02180a8a72301941444c5380ca0a12199c33318a54e3e032938d8e5a0a22197c0c3065d316608d8bfd80b20202197c6ad0d5e4d8c167813d26d10c861908bfd06460cba5fecc5918f50c865fe8ca9064232129c5c6ab0d5e4e262098238a70f4e0460f53859c8220d29c1c69722ad2cde23c847308da)) (q (ReplayFast.packedGroup 6 0x121440294271066254c4aa90eb11fa1fcc1bd8428a89b0fcc8815447a0f64454a238836a89711e419f80f7095e445445c53c1833e3e7a804d0090fed163607c853f08f2483c4ab895911ca21fc2c6861d0411493e7fd868ea41f11e48de5169867e45a22c6c5ad0b19404632a90109137132444d518588ea298e19b84ae8ff70fe41f68b808b9717bc32987fb0fee13bc92744f58b9613d432d8a632781330e38887070a611fee32987f7126a24f47f48cc30bfe46140e1451791fa235c3fd920f0a2d512645e84aea84b0ffc32984792849511e07a87991fbd07c62e98eac83df1f1460b41718e9e1ed202fc16d0f9d002e02f81ef03e2002c4368170a88b0f9c3fb544387ce067c82253f18d3a4fc2895d12b095550eea1d8028a88312348de543f87760c7425753cd88f224cc49f811520f6230c41b8833095e0c949e6484387fe065c32984790ffa20cc102895512b224cc438887f0fee1cd40e087c9108550f634e910ca877254413f808d020a13f403954398db61bb43ef54378daa1e2c1748310a4971b4c925543587fe40e24eec9dd05ad50ce36c86eb0fbd4e2e39982d49efb1b8437587ed2715204e37586e70996204a771cee31ef950c632291b28b4b16943d5859ea85f02e4030810ca85b0f641e887e906e146b604f91aca857014c90c524789ce139481e8047248d19c647c8670a8531cfca13c805090a457a1d1c3a3009e09caa12c7f71266081608a907b040914a607a8528a847013c9fe542181720432a0fc16106e150763dc87df0da61fb2037c285050e01bc1e3541b8caa40448db881e89d3149c7e984e88193032417444b989f212e2a0cc08d04fe0b3a8aec80522b9505e313862907ad46ae29291aaa82b1c6482451058c8a4412a09c71304e55046313862907a9444e0cb9112a81f1b5437287dea81b03e42c6540b8dca0ba2a04c19707f2444a40bc7fd102d501e36a86e50fb950161e883d903560dc25c1c2d117060b5a40bc8172379500e311868ea7c71ef49f14bb18c8a193c5d85401a6e643d29ffc53f0b561e6c7208836a7fb1c4c13a53fb820a05429e8c48d27a1437e38b827290f721ec86f53f98d5a13d425c511187f21f2c88881c2a7ef1ff48de8771102d13162629318a0971f2c8255211a4220b5a9fac64b0d2a1f347f553e58fd21bb49f253e1a7c225129f9c48321114fc63ff92c48b0b189c2c25211a422029a9f7c48521f54fb6369828c8abf1dc4068855ea7d720142dc9088a7d31ff484452b98e224ae29f3c06501513fae2da84cf1fd61ad29f2c4f5231604044a853e38e2e1f7a9f0d07b2379476e1fc91da9707019414648dba0ca236c34e877117054f7e83d9122a7bb16d484453db87c6446a9ecc7cd0c054f5e3fc93d58e7214e29e9c2db08554f465ec8832a0e31a5483853cf890a4bc29e6c66f040d4f2e7e981e2a78f065c8944f6d83e63db2886c4ab208a22ec3379065221945a623b9169237944ae8958818a7870034007810ca783196c2e59066a28f11e4880861b20150ede2579147076d41ae23c906b2753045483d93a8a77b0d1425853b58e6a04841044f9f88f24114337906e9c433ea471085fd1f3d41ae1ff906aa7671fac27d8ceca20311e4257910111724ec63379086a75311e4102c8330cde08129d3c46d274b45a46535115822a41ec88a8206a747194c1ff87f8a743101413082cea73f3c9c3f78f36a72b0b9c36a8274a71713242fa863ca6734ce42d58b0aa71303740718028a33b19640bd919c84d309a416b53398b5216d458d436186c24dea7aad3391eaa0bec1768f369eab3d7417a8f1a9ea73d4c6c08f550aae1eb47ab53879b0e17f469d4f159e2a0bf41778f2e9e2b3d5c17b8f14a6ff1b5436e8750a6f706840b352338c4e48ca9bcc1a500e54dce127824b07ad4dc631685f706e20f5a611c1a7184607a262ac4f900e52fde04f8c5517ed4db629c85330e162882878c64521e14dae4a990eb08514d7e2f186c491ab269c4d480288113264c4c88028810f235428b4001810e00040445353834e4dc297fc69d0f96416296dc933259341ec65352bf906e438c96d52bb834e027420681e8937f104c91049bd937a26fc01452af834a02440f151218c9e1a6426787cd22414aae051841303c14aa6236869921d949c63e58c7aa3bb1a7426792d0a3b7194c0b692aaa3b3179c93851cda0f623dc333c667106547062e986c50c4a18a42cf91af8d1608628a1c699255129d61548a74a147192c957508b8c92476a82fc19f23993f8e32591ae9edb11d48514df1855a4d7a5e3c37b178d1c5632991dc89e7194c8ec44c5898a13ca213c715084d338e3fe907894ff194c53f4cb581860b8212dc24104b5244601c8910995f190434991c098ff068c63f481f8caa207a654c3ad257d183e32b860e994f20142368832991f102c0d39352990b1ff423c908a9907168c2d084fd25fd31fe11290c0897317cc25c458b8b5e13c42c545998d1e03142cc4c7ba0c640c263cc1a7014623fa638c1f90d5e2034354868e98cb07e410c4c5d8446068c0f4908521e9308e31383d693bb1ecc0a949db9846276c3e489dc98ab1b8436c8be70ea1308e3e687cb13f11f3e3e7905e983f1904964481792a6419440b4c1992a6419481845c5898e132c2e24c178caa1a7c8504c0b898e1bac36c86590c22) (q (ReplayFast.packedGroup 6 0x172e2e5800b160d172e8b78653032e002c54485e91a52172c2eb8b0315fa17bc34d87c9239e1234102893311da4b5c3f945cba2de2a242f48d290016172c1ee83f908022bfc329869d16062aac56887c904d2123457e8205099e23b42ff45cb801645bc5448d2915fe194c0cb869d16061f248ee85cb15f92a260058b04950b17247fc4a2f945e24f2541c09d02a529ee1fb948094f31d846864a67880e069c0f09233280129668de88ef13ad28be84f8842945b506413f82750e960b52515c76f17d60bdc17e8f109447138c2be405f8d36017a134c0a10e9e09a4961435f8faa0d7a4bec697217d25ee0308028902f1914945480b87420782400c5e70a651b463279224833b17840a9400b8da2002c0ce83e715d9067640b88010946067420986d108f2080424f8e7690031b4400594711f3e065c0cf8a788da306740058817080a1b448b6925b2522518432e92bb24aa139c4bd897d100211e44054801900239824bec337067e1134511497b88f2285c57d8ca712b6230c2568afb2252247430d81251622200c903480b81ee4454405489fa1fa329a368c6d107fe002c52446d1833a205c202889f0da2397244fc4a3033a205c2028841001645b432e925b25224aec92984e71cf2512c400480396422c442678b16900328bc51584cf14591b4640b800b0da23e7c0cb8337089a299a368c4a3033a205c20284791f7639da0cec00b033a2d640058ab728c2067423c800b067612bc88091471172067c39f907b173e20dca23879b1741162695a883286c307ec1b0419d80164ea45ae84790016205c25793a7220251948a388b91182186c0cb819d0dea41ec88a909f106620dc331880310021adc2c484071cb9162638e879901ea0ec41ba8a8914b229ec4bd897d0e7e0d6c3688a83113e178c7ef83511ce216245424b5d80162d749d4c3fd156d4b1683d9115064a20da5aed103102e002c19b833b16ba11345514b5987fa0f9c5ac522ba45615f2955c09d03d20b5c16781a52511496e04c817f03c144162b69234a0e7177c6944fbb840212722c6c4e10c2d11c62f0814e8017002ca3043b98a8217242c0400b902e0dd483981b30cba483c4a989551fd223f492983b90bde191434d87c9220a17fc00587f30fee05a41ee83fd20aa07940c988f9154e141c9558ae28773483c4ad88c312aa22a43fe847908e20ee46948ae907ce067ca1f905e877316341dc8b128b1b178c32e869f0306506c7e981e303c2064c1ee8f9e88e3483c4a9895b1186419487587fd08f245b458992c5158e113492d8af6877317a42e88a130b1a2c62005c7c90d3619142f783e708e2067ca2292d1236a24cc261803d022a229c47b8fbb04120ee40055055880e415292dc1f328c62472839d07307fe515a839d0732752496c52253a9a0e64ea45228d290ba229044fe858d14854ea683990d7148941ce34d9072a4a328d41308a328b97196c2e551f1a3e203b226fc4df1fa647c49898054a1630b94222505d8b524172537c64b08f2065c9d48bd913b32414858910a902f494456e84a3102e2102421c64b28d5205e9288817108619749298ad493af1a6c8824843a4a2205c4eb925b10861f24a2f484393b2210c53849d793ae210c53752518946494442054818e7e1fd2975c4d7013e4baa928d4810d4249448959482a90344aca4083f3102e512c51652518cba4942a40d12b290242f4a41d06b149152068958817162d51fe315868ea8fb039c0a945e58bca34a2a3dd01d0d1d51e62708c16a8ef02e40a95475a88a24cc49e8115213e42c47dd54738fc21a2433c87bb09c21c3c2bd546b8d2e1ada950c6972483192c95051418f9a1fd2886d141127d41163e583f3095622f447e9241221a199482252418c361fda80dc611203642a240bd24128d61a74a399475248251ac40b8d290ba2281c2c68ad6a8e72b6c32586b728e62412a3ac4a3102e50f686b8840a48351ac23a87cb07e64904a1e546ba8d62b74591881707e6435ca258a16a8c712b4938c31708552d5623a8792902f51ac5aa881724e21a745868ad90c9e476a938cb2116ab2d543e4881724e22b4c267946311da51ce83d920e96ab205c5aa51218676451a5aacb1115ba0fcc8904817902e2b6440b912b1641205e40b8b550f9249c4a2fd425146d49c634c864523b70fcc9384b5595ba476c5244817902e2d5456c545788f21ff48374b5596aa44ae1f987cb28ad2d56590881796aa1f84895945f15b61f242f18e930f921a643228acd08f2205c1f39472a8bf11d494887c9154a0cec1fe945ea2572d543f094610f92178c749847507e61f2434c8645225651ce2a992d0a8c3128c4204b5596aa1f3456e4b5596aa51845764b55a52251cc5aa83fd08f20ceca2f547387e6515a534c3e707e60ffc534547187ce0ffc53c546f87fa0d1c257546d883243e2a35c4a322dd51a632583e72165519e2679462a8cb11e4a2f546188e20f9ca3054638c8a1a642ff54618c8a1fdc49f88c3095512e60d284b8a40f329c48e92072251517e880861b201146663f59198a8bb03dc2469114a8b71c442725459834e10340f34b85834e2e12a2bc4791f3e4906255861b248151560d380a3081a3fbaa29c40d24414b1634e92c4a8a31cfc92b4b9586ea2e543e68bb4a40f255430e8121240d490692088bca4af191492b544f83e6) (ReplayFast.packedGroup 6 0x44a4838c44f15dd402e39e8fdf8b9620ec58290711d0f241483d93d0921705843ecc04f031d109e02884268f270bfc733473d92161cf41ee87d9244205a404e83f307ce172c41d87931d0e2b3456d92bb08f2196456c8fb7245a241456a91150bc23f7a743c5cb089e1f642e58fd912161cf41f3883b04023a1c5748aeb164e4612743c3dd2576189c0d3922107264df2455c2d5059e1d2c13a47d98b96242c39e83f307fe1e4c51b87d9089e28ea3ecc96912d620ec523864f22ae329c48e86910d261a544ac80f5148a290484f87d90bc21aec0a8814f0b5e023406f8a4302fa150485486250b3d1e1e35391cd12661fe43fb87390f8a428485484510cce0eec13b941505a5199e45588a911a62554333473d92161e1c2e5883b0e7a46cc74393c115d53a1e41d92bb0cb2113c56d8b1f1d0b4f348784dab8e3213aa39ec5cb10761cf48818af894ab4a6c51c47878b9620ec8d98a548e7b3a1c100847521661e4c39e890b0b96080424e878721024cc23c3ce5f051e140c40a850f0a2a16d47428cd7012a0b0416387871c7e38bc74482fb0ef60c744918dab110e04dc7fa8d4e9d0f0804743847921653a1e100900b08f21274743500b92160b0c3c9864f04021e9c23a900b093a38fc18f8e8a922b17e43474359922a228c1ac4ce5834e126a592c611236e42a2485c5cb0f2633944858b2507e6113c5524b2588ea20ec55a914d164a12bc99892c512092c962d3914d0b5e16d42578ab1155e1504354878d0b02039c592490b9216172c41d8ce5236a0fcc55a8aa9154a455c7ec8693156546d641d8ab5236711d489ed14d0955448692488c0a1cb457c3fc866321c90ee635480e70f2a0ee288bc04f04d9242e2e5883b121533963c9873f07fa4482485c90b20d63392859c49d1ced33965198a4708f2453489e4b8587e60ff41ff8a4a92170ff41ff8a328f27172c41d87929097027c3a7931722dd1e4e425890b0f2642cc88b8b8519ca4a4423c85cb15b62bac0cf91b3163e43c44998115114e41ec1dd8833106e19bc198820aa36726b404f86a7233a44fc8b7c65f013e47648d68fe50172226a8b6c029203a02ec34780c50295339604f865f222e452c0b48b850b96080456d847919ca2c7c32287cd21e246cc49991678cc6421a672cab5170a2fdc32f85f322ce1064575849f19ca3264037516786761a9c89f860f0be626b432f809f0bce12a445c907b106e1e643cd8b1b232a4f9491d87430a8e1bba88bc44f0b950d860bc83609a1b104c68647939216212c88b916708f24a6c8a687931599459e88b864b034e4a4487c83dd22ce11e49e6914d0fee44f455987cd1549459e0d390f907ba192c23a914d095e4a440d38cf1013e467487c83dd0cbe179c8d6914f01720cec4c2889b279a4f5a88bc65f013e172c7ec935322ce0f741f390f915d2064c23c8fb7120a045483d9116a2cf027c32f93530b963f648b3841321f218e47f25167a5362ba48b38aa6a2a30f9c1f98acca27f197c0c084de92172c3c4259151013a172c89f8b0d155a242c7db513f9fb2192c5568ad308f20fbc89f5151a2a24a6c5715151a2a245b45868ad307e6446a8b6c84b034e196495d81e907ba192c5568479227f44fc35b866320dd454642581a72166172c7ec9353080e0d6c312862707aa11945868fb7120a41ec88a883701ea03f43cc89131615287635385f3101a209c21b8a1d214142ce425916d21662be432f809f22a24d4c5c29102a2a311ac0f9944315d542ce425916d0b9645bc8da91570d2642cc7ec944d22a142ce32590b307ce2ba28dac1a721f20f74881516fa2de461694d8adea2df192c04f916f07e611e488d8af7230a198c34a883315e6255497588fd25f1461623c864b0d6e241488a85e71fbd454632591510d261a5456c8acd15aa4c74a3a51518d6e241408a86b3159942ce859846b03e62ba43499150a2df027c32f9353159d2e161ee83e707e62e1487c516da2da45bc1f98ad2a2db212c2e58fd915e245b4587516fa2062bc28b6cb271619454684a84aa9097172c41d884b14ab41ac523484b909629bc52a8475229a45441f98a36a2a312bc8c2833b1466192c05091d901ea445448286b7146a1a548658a40a29b192c2c4c8b9118241ec84f8588a273198c4194a5594de192c42585cb22722414484890f20f623f44618475222a45441fe80f50bce476452a914d106d454607a85cb0bce476423a84af22a21e3c41b87f90f3247a28a8d18522a1295607e8a54a273192c7db86b7148a1a543ec90a71481432e2ed947c95031a9c8d4484b909641ac5404fdf81ea0542425ca6f147d142685f92410a1224ca2e5c00b160e212c7ef85caa17f19142f787f324ae24cc49e88f7213e141435a4ff987ba1fe27efd0bd10813eee756901c9ce31234103484b8016212c57f4d0d84c24aaa425c8410b961a74a1e800b0bd2343458187c90c8a212c57e84cf0bfe23b483d90cb15c1212e32e869d013e19143e48ae1033e432c42589550e72488a686c8410b96197434e943d0016069c95d8d0d1f7639c457e4fbb813e43e40f183dd02d246d45814e7196062aac26794509a1b50f400587c91605172e00585cb14792e8683d9440973f46740144b89833e121c89c4b5d97122d3c3688b8096b31f2c9214a898baa0402473c0490311080e47388810405))))) (q (q (q (ReplayFast.packedGroup 6 0xf542a089f70939052e03885e109b209a439e814b02a6106432780e701ca2b444258aab157e09b4570825307ee24cc0cf8ce91dae30e428588f68297172c03885e103221e3426c82690a061aa4610873d040214140a5857f0b024064341867d0a8215142a18117001a006c036806b0a2e13ac3858aab0e7e336a28bc1a70cb2138431e87e91f9914162e580710bc2064426c82690c9e1aa439e80e701be0394568899915562afc136873f04a6513c577880d0a0a2c0435685411d5a00a480e89148a0b16bc71844d99842141426c85cb00e209a439e80931fb2140c35485e10a3e48ac2a285168a3f037c28bc5e1032202745708999109643d4499836120f6456457745058e7a308403890bd160a13642e58c2100e23f64134864f0e7a178428f8a8315c22c0c28b884b033e05a4282451f80e2039406f873d09b2172c61085e103223f64134864f15c22c0c4cc819f0bde1a4c28b8179005205440828b0109e246cc9a345058d2617bc4998935127a23dc7f4909f0c0214145b045178e7a30842e582690c9e26fc0f08aab07ba1cfca13907089b3172c610807104d2140c85e873d0402136428b89ed13d6101c0d38fd90d521784333851f01be189c5ce4667812648ac265868b0a8a147c87a81d52371145e39e8c210b963f640388b030d2626644cd84d9012609a432785030d52178428f862503aa145c915868b0a8a46e453345179336037c09b8a6706c246e4577868b279e167c2d78b0089f342044a944d98e7a172c6108071217a2c147ec8b030d26101c0f0816904d2193c354878d089e2bbc24293cf100a16bc4198b0112a63f6c7f4921284d3145c0388c210b9617840c8893922aa027c32f82690cce4b0c8ec874f1fca2a0c98b84db09b2159c495862b0c6213dc27c934523f9199e32f809f0832452c87c8639034214cc26d818e84d330848aa865f013e09a42e580711272178439e8fdf15c22664322819f090e199c555916f13ab104c92d49398a2e308403890bd0e7a069c8aa809f0cbe43e49a981e307ba05a4404c8091609147e9a990550126022c0bc80290a8a037c9154517984219642e58fd900e2178428b9155013e135c2998639253a51b228bc73d184201c42e586a90bc21e340d38cf10cb2455404f84d7233a14cc2bd85451332226a286c62f034a4342105c4fb0c7901c62e5873d00e220ec58240718e7a145c28f820b00e22e6c9ed8bac80e3082c28b86b100e21cf449c420b8a3e145c35880710a06082c3258c210e7a2e2c5c78b810b6a1a542f7922d099e067c35a8169120a242447b88fd09e22d745c6809d24420f743fc850d0baa348c91a81528a3f1cf457f873d18421ac410580710a2e147c49cd3f51605147e3258b8b171e16d434a922d099e1ad40b4890928a623f446b8b4f0e7e3fe428f45178e7a2bfc28b873d0d2a192c9398ae0909746d457045178e7a2bfc34a873d18421ac403881a70cb24aec10585170b6a212c1fb8aaa9097192c35a890911fa46143fc45178c961a542da86b5121223f42e586a718421cf44e989d5169e1cfc3fc851707ba13bc278894715122e3228bc64b0b6a1a5435a890911ae196428b923f0a3901c639e8b0522aa0804610820b00e2212c32f809f0bce44fc8ec874f264a2a0c05c892b1272045a89fc65f0832452c0f4863926da0144299484b80e2082c610809f0cbe069c0f1816921f20f7439e880996062b44294c7cd214501c639e8aff00e2082c61085cb0d4e44fc04f919d109630842f3809f0cbe10640f486350c72069429c874318422f9c2f385cb0d4e44fc307809f233a17cc32f873d15a22664294880922da2bba038c73d15fe082c2f385cb18421a9c89f929117ee069c87c809f233a17cc32f873d15a226642948aef101a12348db8b010d5a45b4038810518a946de34a93fe8a531a5432593cf0a52513a8aac73d15f92e7687a835d06c24df2105c73d160a082c39e8aff1842172c5ce873d0c9e1a542da86b51212235c04e80751fb22c0c26791850a3d2e7639e8aff0c9e30842e58fd90e7a16d434a86b5121223f45ce86d1155645544df4b9d8c9e1a542da86b5121223f461085cb1fb21cf45ce922d02d207841ee84070ff21cfc4df8b56973b2e74203915503c13fe603a8ff903c146d63688aaaa30b1cfc555515582d22bfc9168b028ccf0fac8a488a70cce24cc27793d522a9402e1f58b8884d306840bc81e28417172c39e8c211fbe19147ec8aff160a2bf404f865f0bce4d4c570819f041624cc4828269264614a639c85ab25262c02105c48d022a41ec41b88330f321e6c3378b010a52082a134d1550ff209a45554fdf9fb22c0a743c013004a061a43dc3ed1fe621ea134c3dd04d11e0e05d80f08e9b028486547478d52176c05090a709ae1f4c29a87470f061d32610c5cb1fbe1aa439e8a3d0ca6065c805883b0f1a2c14894929b15de2b844068c2116063a1c7db4c218bc2266c4cc929d15fa461458085af09e24cc461091b391f224228c2c5f30bc21ab42a08fdb0b021a3c27180df03f650ea88ac7c515013f7e39e8aff1fbe28f2889d0a90c2e195c81e50b3a34e2422840d0eb0855402e840873d149e172c51e8ad11556065c41d8b0519fe446c57e8b0320162bfc97d90a702d21f148894a4fa166293c1fb8a6aa1670fe42008b4ea103172c39e8a3d032e) (ReplayFast.packedGroup 6 0x173c32f88490306038c06e889b034a43e420a921d08160f742f285f321963a8459585a702a214e4299806b0e7209ac3fa8b3b166a2d3459482790f963c0475282a719f51fd65988b3d0d2e1f2c3fa893520ca443c5a185ab08922d025a1c44916852cf65a585ab16912cae04f81a521f20f74424865f0bce453c29c853300d61ce41358efb244a2cf4595827919e94896325869722b53bee59d8b35169a2ca43e582791e15173e2e793fa9d431abc081806f26f133d667a8ea1054e3bea911c22f2359487680c82730e1a14da8a1c7cb254140061159000a0a341448084e33a28638ca909c88f206a4ddc3668354a40f1bdc289800126b213428fdc1e903ca01840219344a3d301148eec70d04e5473e2fc85f3031d471e41791c697f320145fc51cb8cb206049e551c98f7a0db28e1c1a3210a08640a881f521e9470602c802d0236020a8dcc0c305d146d60be9010a367003c08841b78ca218740db851ca263196489844df8cae137a8cbcb63230b41f4653516f8ffa11e45d2cba509594346470907b21a145b632983ff0fed45562ce85a109fa043280ad015002e0a228a5ceb71db20a7474f4e339c5238b41598e32a29337a41c08edea287450c15482a51cf9450e73282ad1cb944fe1e39258a23b068c1128fec8d731a542dc86b8a1c3057c0c347e58be617dc3f250d1a3e6163a861c363077e00a413182d29ff3041c7fc822b0cee19ec2cf8d238c720862336c7070ea1136620590f8841320dc8718592840716cc26c89051a46080a103c209040e1874336866f2386164a85fc011001e10d418082e70dca0dc2843c02d0de6156c840c51309a1075e034806d0c7a075c20d507f8ec23ff2838c64b2529415611792ba8d671acc8488842a08f08940d3840b1fda026c4a050078f92415a235c1f308d6081a26cc8e1022a1362101c6b90d7619841014a2d8d2e1ae230cc5b3145a241430c441d883a106a7fcc22b2381212e0fd884a9fe71fa490e4bb18c962ec2449c6432285212632f92ae81931dac064443f879210fc424889305d13f7e1f68ff2929300e44a44e078be6381a7e6c65323f5321634b8c848e6f0fb439b48dd8b5223727c3c1a926013d8634b90c29c63150c3b64dc1a8ba241269ac665206121f683d93ee8c3303e42d98c390d7619943308619040e21f4a0642038c36080a691c6650d71080e07c82030b1d34568738b8e99b716ec9984341868232be1f784b0987316cc35c8a2d12092f663d987ad0afd2eb62ec858089ef13dc29847318e6234525d2d08711712e763fe8b9b87be41b23e7c6970c821f3a5c7c9050d712e363868b8b809e09d25c0c42d07b12dfe2608eb68b1b4af42c6827496c31ff440e4b5d9a6a049c6e04b4f8bf217dc1b74a89a6ae256407e91ca94f71e6c2d9932687d30fa48a448f38cca23ca535c07914d529de3268197091649cc5ec8665221529ae1f481c294cf12349ab4a2d91c2045407c8209040e18748cb49ed8d5a15042e3947f0fcd1e1e325878693b3028c4f647fb8ff629ac1f18a7693a741fc35d420597b2065c325820513b11d263a489d293db197c97681e693cf1a5c88749d38e861bba434c5f510d126fe3c8858092fb16cc5d24939893a0f62495c697206124563c685d90af5212e1b1937a90131f3492147878d264f622a4c1970a911cf67f3881c8ccf21b446646018a82171c2c045cb87f24b0228fc74f0a61145e2a091c882cf17cc35685410b8e4d340b3450b8d5a4472284c4e30c2114163a084d11192246226cc0f916fe18742c84269890225f2082c1f30209071e2a085c32475059e9a5924e820b03dc93340718e7a30840388105217a2c12082cc21020a027426c8167038e09a439e8ad1230a2c0c57086930f9a067c85f4167838e3084082809d09b209a42e580710e7a14140b38169217a17843c6850b0afe1504266850915560fdc4044509971e2e342d78cae82cf14140e38c21020a136413485030b9601c40d3809d012617843c6850b032215fc3458545203213ac36d90f502ce0d8ca1b845a838f3084082809d09b209a42e580710d521cf428484190a2e18040e3851e8c031cf461080710b961aa413484d9020a142404e84190a2e196404981e5215618440d090df269e131c2f0850b0a82151430045178cce071c28b466781260274073826d026e050c06f865903ca42ac308863903424d3c26385670b3e180687a89d313ce16bc7b045099842041404e84d904d2172c038873d034e14240e985170a3f140c2f0878d0a1606442bf85410a8a251c27086e313a6272c4f387510e7e0fdc2d78f868a2f037c4cd8999128d14262e5873d184201c41348105013a196403a86a9221242ac30883dd0f8a1424282850b8d524382284c4cd0a12461432787f5200e146a284c5430a8219f426385f309de13c44f385168a0b3084082809d0a090416038873d184242f40828b04829713c458041178f9a2d848238a7a820b08042e58c2100e213640a5811704d2193c39e8ae115a2067c1f18105160617bc34987cd0a1243c2082c73d00e230842f0815101ea08042e584d9022e2b84568847d15de0f8c0cf89991506039406f819104d2193c32c919d005204142458b0109e21e1a08bc5e11506039406f80e702a2064435481a725761034a2986210c46189c32c8a2d26e6063c9a28161022e)) (q (ReplayFast.packedGroup 6 0x4c7a3a9c7531a8e0bb46a2475385f20bbc7134247a63e233499382470ae7351c38982eb209e1d6c18c8d54848f4c7c17593fd073a0e443899049263a09c446682ef1cb2374c7248e4b0ae61d6c72b82470bf617f498a45739ba60bac9fe87130f2e2524727903d0ae64862123c39d119a0bbc72583911c924c7c38982eb2092374c72c8375105205643db8247006a1c4c17587970ea646a481e8e4f09861c0442690030aaa05d4728886b0f5e23ec38e8e52a3531d3c734c7ef1ca52336993931f05d6391c6a482f31c521c4c8d4882f0f2e4d3c73588cd207a4084029874f27fa39941ce8bb38fde3972466c2eb05e638a438990491baa00d44178797269e39ac3ad8e690dba39842fe9347142603448018bb3119a21b49a987cb17214d4e1ba839102ea056472d53479cd639841798e2905d61c4c8248dd50bfa20bc01a86150c52195c9a393fd07220e7472d8e5d109a400c2aa87b11cc54d1e3808713209237542fe804519a64d1c1c8839d04ce396c72e8751109a39942898894a68f118c23090c1001e00341969346a69f0ea4a0751a99a920bcc714871305d646a49a6c82d0fbe4d2e3728796a3530bac38990491baa4d349fe8391073a396c72e934b144328848d4903ca69739ac6ea80351cc2185c9a5534d9cd647940298e610bfa284c0688b128fbf0ea43ef534b8bfa213450980d120054d1e0868da6a64f0bac077531f85d64be407792f28f8310e41c887c106e14c761d492bca62b486472753018bfa00f4811c1590f6e0e0481152f9a5f20bf417b8e46a5f339541778e66a5e735246a982f11a8d4bb61188070a5d708ac83a52d7830640427efc19b1fbd4b164a990faa4c71c14269926304b54ade0358110a3cb014c98a51c5847e08ec0d191e48b2313c42d88590a2731e6c8e2455f8a7e157a330c64b0b5e19849aa88e111ca24144ab91390d6919ae2d991968cc3192c335866121114ad619f83e7229a12ba8f9c64523231f248c8458ba68e1e6c48288e120f647cc2c54c21847230828a1d1432081137e0c284dea55f005c07651d7821605f28b5c5b123ad06de8b58169037a06fc3f781b6a55b1a9c34752a183f2068c111821aa53b068c1118c64a33b14fc8ce52958132079a945c0f71ce149f623b91b6a203065c1ff9100a4e721cca244fdb8d2a16ac7ed526789064a8a41cc4830f36201441c525b8ada4c7a1cbc397202d4206127824b07a11b3637b90808013002400283b306aa1b3413e525588ee1e6c95b524f8d4a135c2bd524987e61f34a1850ed8d3643b25d2c7fd174948fe0518fec9f9b1f2c7e6506d87ce41b291dc3771eed48ce2fb8370a44b069c1ec81e903ca488e0329392818b03140884d2b834a34aa90ed21d1c513a9e17b8ea6a43b391c1798d488a1b068428651eb8cba08c495d44ada29a12b2782c1071e09474e3ce923a839707740e5863c997b00c49bb8cbd1f61470e21a8370a35b068c1138c64a33b1e6c07d91eb1061456e326911898333064a20514f891a081284ac8431742241282dc48320b642528a1d3df1209436e32485b527e23f9c99150d98c9649f2134c1f304d1432e402847f069a4dac8ac50958ffe4f4a7fcc4bd096e3d027edc79b0a7e4e12785c64b22313c063fe8d0c9df7474c3774ea187ce436271ec64b21b6329a6d4c8b927624252048c1a501223fb20e0c19b07da0702686c3e520d933ee1ff906e93a70fc432689d3095533d62e38fdb23da4d34611c7890ddd2fde7e98b24979f1a7c7e9941a81d303840748028978b0c4c18c83171c7a3a049b38da8975f1cb44934ba98bea17dc341868517892d3638584ea9697154c28884d096930df41c08e3694bf1e442bf452b8a56297a198c3311cd24bcc6d7433196920c941988e3a9693369c18f8da2944f2f3c5134b43975216c45d74b41802e003c0544b3d823e352259dc1df0a5e02aa59ac7b706a92cc6381838900760972595c3b324252b9e149825c95630f949564a5f8e161d424e2c65f113600a404885329383041c2ea91c2937b07d410c45d38ba63fe24ddc1a50446040c10c44e983c213a4694492f8612297a48fc4b30835212617a891e900305642fe87b702e624bc3e8466782e6199c26a47f5877a0daa23ec019003e0442135c15f03fd0096135822f013e197c012840f20aa3fb40f081a12446038c686818e804b08bc0128bf708fa06940d09389235917963498695162511f611784bd21f10096135822f013e432c32f86db0026009451085e5082211f40c781e288fb027c32f847c8bcb027c32f8fed08fb18e4400426b845e027c8ce826b049e092c2e7914f01ea179425e81e1223a308c0c1898d0892115c3fa899108fa26523fac0130042006c4de89bb138a27041f590708bcb08bc13585e51359173e124824b082a0b3a135cbe708ae027c117919d24464e240d290f9081610541ee88490306038c06e889b0bca432c32f85cf0fea2bac5918adb156a1f2c13c85e7229e14cc035826b1e151fd63fa8695013e197c2f385390e72192c8ad47f5962e450c56a45cf8fea027c117919d24464e242e7865f01c6037444d81a521f2105420583dd0bca432c2d385390e722cac3258ae70ff224cc4538ab10b56402c5574ab1a0162ac2573cae70b562b92595cb23156a2bac8058b2991522554a2047f5813e08bc8ce92232712) (q (ReplayFast.packedGroup 6 0x1f341f190a296fb102c91e4b798cba089c9294b7780a246aa43dc19710f52cbe41f8abe94c320fc5978a6116ee2afc41d800a96ef2afc2eb8b7916fa1a8c34f8b7715952df632e935e96f32a348ba917708ca2aec41d85e3159634a41f391f3158d2dde5618abd25522b1a5bac1a30932086a5b6c46d113d2cbe41f8abf14c2197441d8b7d00162cbc9298b7916da1194236900f16ed2db634e92ff21da41645b68b7b0f8a4b5a530ce3b14c220fc55f83ff22062ddc41d8b7d00163c04597907516e938ee32d883f157e20ec2f18d290d8a28d456583ff0ca62b1c0059191151a1194239908d157519a633488f893a34c4c95e4643842a044a2d4c9d1227d021e32184cf0b5213c40434e278bf24b7a6d5cfcb0889351e3cd85929a4b1aa49474cd19e123a7c1bf8f0291f71a6c47d4cb987524cfa1f4c19b07d12ece6818cf3052233a25c4c6df0fd60dc41ea4b5180864802535c0b91f5d1b3601986cc94a308bc90f49179e0e0aa477b48fb8c86180a0c6c0430319233602884e6912b066c53541678d4a059a435cb892596425a432c6df0ea1213699f91e504d914ee216838f06d9030610b80c122aa044a09ad31f0a760bc409a8e28900315b48d54667809a3492262c70b241104d609a853b05e23984262853b05e20bac38c80532042412413a931d051e0dd41c88e5d1cd6375472d81590fde399416582bf19a638ec0dc802f1656016c42a886b010a05cc28185fb1b55131609a853b05ee0bc498f82eb1c5235241ce92650e32398209ac53b05ee0bc498f82eb026a1314714839d1a924d5473244c58a760bc498f8e29026a14ec17884c51cc9153e2ba818e898b131429d82f705e21dbc97982eb0e1a412401986fd0096499498e8375072239746ea8e6b1cb606e42fe815910021dc433344c5826a14ec17884c519a60bac9df8e64898b4c7c2a7853a826b14ec17b82f1263e0bac09a8513098a38a41ce884d1ffe09b40228cb8909b0b1c669482f831e17c60c385758cb24282262d31f0a7613142a7c2f11c51131629d82f10ede1314913854e898b14ec17883a91cd614ec1788bb2826b14ec17b82f1263e0bac09a8e291a92012c7ff931d073a153a09ac53b263e04d401982f705e238a466982bd098a0ca471d41358a760bdc178931f05d604d43908574826b14ec17b82f1263e0bac09a85748b1f233c98c45759c52352471d804b05764c742a7ce5d0fde39aa262c2eb1c5235246d38045269904d614786fd0a760bdc3ab82f1048a0ca4195813519a61d0448c88c909a215342a988cd1a92050c73141358dfa130c02d8575122e246448d888f11f6232442c93770be22d2c36684d3010a020c0cd854f0c8e04d4432886711c2163c262861e8aeb1bf43a0453b905e392c29d8e4f0dfa15d498f8e270ede0bac1ce9227109a0b1c1648cd125f2394c93092f3112a4d4a426ce59073a1bf4281826d1ffe09bc0068011009e01146a386d30dae1c346e98cd10ab6394c2fe803d118e223c81a884d1cb229441518e3905160ec41df939d1c9129465a890a716a5225648c8dd300962942417d31f1c4e14ec72786fd0aea140c417876f05d64be4979804b263a3964932870d1cd100f601e8894905f20bc1d3803d1ba514ee2ba8503263e389c175871900a6408413a828f06ea4d1c7258e4719a24efc15e8e531c721bcc3908741122e4c741c8888f206a396472487b70a75391e9a38e4b263e389c02982eb1c8e4c7472c5347a63e389c02982eb0e320e7413a4e47a63e389c1759021269e4c7c713805305d61c6413a837520420a3c2ba850300b6391c6e9802f0372021442a8b2b07223922595c1591655391e98f8e2705d65052528c8c926ad20be1d383a91ba639644178894909b0e04724836f07620efc71c805b0e420a8c13e482f875239642fe8391073a39244268e4a8aeb4d1c668931f1c4e1dbc17592f91c8e4bcc0258575125e40841368e531c9e0e9c1ce8513056a374c72581e1037229422bac2eb263e389c3b792f925e6012c98e8e590df64d1c668857520920e9c38687191ca6393c9ab88cf12364d4c41753578066144c26986cd0bf615340c7801f1a3915d614782eb263e389c3b792f925e6012c98e8e59268e33446e9802f24c2393c81e8dab0aea17ec2c6837507220e747248e4b02b206e40b9886b16564d3e71c82bf1cd14986017828f05d64c7c713876f25f24bcc025931d1cb21bec2fe934f119e234448d885b26a6392c0dc884d24c2392428983911ca64d563869264a6a70a3c15d82c91c72394c39085130e814d3e01782eb263e389c3b792f925e6012c98e8e590df6225480185130ee2394c38682c904ea392c1ba8391037220047245347a63e389c3b782eb008a4be472392f3268e0af471c831d1b4a4d3609b9244a68f0bac022931d1cb24efc729826d073a20ba98fc2fb05ea391a98ac01701d50d5e0ac8356a4c302140008059023249146d2522785d61c5c9329219a5f24bca488c5fd0072213448851a9808e4982827c555025228a24a4c8270fc120be3f78e4a8ae73a5c9138e94848f0bac98f9327119a1d4c38982472092014c022857305de374c7278cd1024e252472c85fd1426479430a882f0cae1e5c36e8e5104ce0e743a88e691c95394650387cb142d2526389934c8eb720b4a0787968ae74c9c46687530ae6) (ReplayFast.packedGroup 6 0x204e248810725dd1a8e84f8cda8cdf063c01481a5128d196e440895b2881184620581a70cb2294228fc48d151108f626387c50f961f244c78e471351064611e89b90a3e26c484a81908a3f20fc28f899a8bdf0d148b7451f847a36940c889b90a3e262c23c9045089a263a28fc9b9074b0cdc8b7423d847a20f44cd423d907636944068191134a132c2fa89b10c96147c11e847914de0e940f686650cde1a3c61c908912d6258435489f0874b26941d281908a3f26c423c898f075b0fcc89e43a592623f3c5fa41919b4a06444c18023003a0e9483a8975224d0e961d2883f13350e964d289830c22196c314881303f21a8c4d284c7002a1b9c37580270dc21b643d083a50bd234a43ee81890f363a4474c8ddd0bfa25dc4fc8f0113c10e9637086e70f42494c41b89a5098e0054011801d0a3e03b408880a70bde207c60b869f1a5239041d683a50f6638cc5c1896319a917be4b38465002a00740538a7f0f3617bc6aa8daf19be276c08d895c902707e4351822b0426204c4b3c96712fe25c44efc3e7216d259e4b389db802a009c011801d1e0202224b3c015003a259c4f284730a3e029c5e189f492eb08ac088483787fe0f9c4b8465b930607e435186110d5e3df431f86550cb6204c8608fc112ea27bc4ef89e908ca489a409c22d1335196e4c186af1efa1b044c186af1efa195432d863f03f21a8c30889a51f8211942f7881313c225c41ff9190902711941f391911e0225da2f7c97f13f227944fa85ef03361e6c27888f912aa20da308c9830d5e068c6d281910cba45dc7be41919362260c0c88b8f0c2231fc4cb4611902626948fa899e875b42841d6861090d3061c30b48139b4a204c43484470896276a409cda5102621a64348657088e39062638015004e061ca198614902736944d2896b1c8208a44d48fb71212204c47e8fbd1325390683a89a90d2639044c9896107da16cc9204e41a18218a424892ef20ea131c264869313260fb492085a70b5614cc29889a3026e2f626d2c191132d2e3e4c18191171e265a434c6a710d1368e23b8f0a971f1ac45c7884097eb1e6c23b8836971f266c26585f518e2268c93e89a493ef471497749cd8f36479a4b6c47721d9258e4b689628d471aac26585f50d4627da4e1d0d1171d261e04f8fee92cb1a5429f8e41106124c607e8e7090730dbc2224813804600740889126890324145b14191902626c40c884810d2e20f44dc4481934a120441c89610b664c7a41cc96b098e20e44cf92c3130e10042f3864b09924c7c4a784830b561ce44d1853117ea195c4dc9191135112064d2848117ce24c441c899e9263204c4d84481902612044b28023003a24c40888191044a068c21089a50dce008c370801d043e0ba43d0849301f60a344e64931902612044b289a5241a270a240c9a512c224c46d184811305368e97a864b219a260a498c961126206441128421134a1b9c01186e1003a124c07d828d05d204443d089cd9b4636941958dae92634c640c84813907e06420f7c2c9074506460c8899b03de2692335c7c9103507be0f788130cd6195c00a8027004600744e688d48cd725ac1ff864b098e1324335846d21ca179c498451f898e0054264801d0cb6147c2f1934c9027131c00a84c9003a26c44b5865b0a3e178c1ff8533014a40e44c190010d42204c4d141ef97ce19ac4d8883b229226e40f789a28cd719ac4b052a9844641ce0d190f8939b1a4c71e458988da16220c8c99b134a27344cf819122924d5c4d141918322204e0f7883b137107be653895320ca131c00a802700460074954869d206207bc46a419182321aac21080150bea009c011801d25e625ac32889a30d4206441ff846d102626e48c881ff20e623529acc46d21d94d5e402846d11b9227e236889ea293131c00a84cb004645224e6d357133d25b64e6896ca6af26944cd89b126ab16bc8cb535388d24f4a52fc5e101ce297a9a7c6a518154d360528532a68f17643c8924ea63f201432593f2a0e708ac83951718bd208ac69448398b5e4cc4482907b1071206e40d906522e1452635085dd0af645242be451f898e132432d85e30a3d45263c880ea9fd708fc10f49cd80f601e44e64de78c823faa5fdcbfb1bce0dec1bf9148a633008c00e82250346044410f52f9870639b297ac1f313054bce4d190bd12c121a64068868a1a71a6c86941918bba0642434c6af03f221a296fc69f1815391e32c8e46a3d34f7c4a24bfb9bce2fec1bc837d1dbd2fb616591e893e3169c5f689f0a277192489d52d781ca025e04b81529ae3357c6b882f51b254b2e35390a08f17051407743538f160d4a95ec04f074e09b2947c6f50a2600f2944c301072210d49ca527383064bea8d9c18f001a46ca930cd7d1abe0bb46b8522787da4642516d09f1459487e20891078306441a83ec805106641f48204273a5ea09ca900c489254546ae325894ea2ab0b3c94482d6a27f041c48950a3957641d42418abc8b1319342c484aaa0bb20f455f43e188fe0f848ac50598d2a4f727e5c80519f53e7e4ab88e520b93c0e27882088387066c03d865107ca49cc0e14e698a7214d426d889a9ccb0a4c7a2489f867e227a730c83b1595394e0cb8f9e8a9305a42a44e4f8d1615ea456c00f04e90f86456819b069a0f82724c7e906ca0f52723c1830c2932be1a38cae9c77)))) (q (q (ReplayFast.packedGroup 6 0x316c1528497058a4d245a98c670bfa1f8c639449798d63bf42f9894885571a0c31586c30b4a17aa149c189180a09f40048c5104960f742fb85f50be618bc3108075055606e40f38a4b14e20a4c6398b310bfa222c633885907361cb43858c5b084e1bbc24b8bd7024e0be40008a5b0a061e14923449798b6094463682fb0622296a213c5f3009a2d344008503084731a40968000873731cc3f78c6a852709f4310818907ba18bc03a81e7180a06e41558a4b04a201d42fb85f30fc60b5a0c4c5f30bf20dcc0c780510312319c13e8bd704a21a0c33a8c6d0b060bfc2ad831116dd062613e85f3031606cc1ee862f0c4217e40c7804303d22efc155805118ce1c141b98bd7006e097425f888b10b240ac6658c5917e217cc1758c5b024e020400080050a22035463484cf031109f61ba8383070a0ddc6028c7318be04ec63582ad06e62f5c2fc842304fa319c1498bbe86e701248e74293848231b409d8c6b0a260bfc6e74241905a1f9209dc5f7209900261ee82771d3e00241ba83771d462a242168c5e80130a4c2f98ae71116216400487050dfe1c0c37c8c6718da31cc63584ed26922f5c5df803700b627bc04180810a0606e42138c04801300241d98c5f1d3e17dc1d885f9085a0dca042c141182900260048bd715ce0214633803f11162164441888f1d3e0a4c13b83dd04a2125c5df805b26ee1c8c637813b04822fc209dcbbf18ce04ec62d82cf096a0e6c87f44b5977e319c315862118d214cc288812d143104ee08c813b01061444634449798b60c745f88cf30737085460a4241863a316a004cae7010a319c01f888b111221b44419035111e3a7c14982410012139a13ec5f30bf2010c1cd818e8013002460a405d89aa15442ac87d10ffe1fc4338400980ea130c46785f70bda17e425a855d180a002421688e906e631cc1d890030bfa15540bb8175036a06ec003827d23421c9430f90050a3a00f2004c27707ba18b431783d718be0ecc00481591206213c210805d092e2fc2474c5f70bf210b41ca83708abb17cc2fc80431d31139e573808518ce00fc4458859110640d474f829304ee0f742f9862d0c5e2efc02d89ef11d2020460281b3182a12d40c583ab072631cc1eb8c5f178e108424c40b798d217cc06980db016202dc2ad855d17e2062609f8a12810b222c42c808517ae36dc2f984e703122efc9a485271d6231aa0c4c037052617cc2fc805b13de23a40408c05036606226dbc04700a22efc602805b11d227be0938c5a89cf02145eb8037052631a4273804700a22efc602805b025223a2273cc6917ae223445b888b10b21a0c2f9867513de31ac39087410a0648ac27349ef8be64d245a68bbf0a06016c6db4085911a22dc4458859052617cc0268ebd18d64d245a68bbf0a0600c402d808513de06cc4738c049dfb1fbc6394ebd8be6013439087410a063ac63f7922f18e52b9e57382930be61c1437f8c6718da13b45eb936505f2316a573cae7005600c401d8bbf180a3a6e74d8c149d470dd41bb8b4f18bd3a7e631831b18b525ee02085f50bf202e44bd4e9b8be617e474cc1cd0311239e2f985f911cd3a46310940291d30a54018838303724eec57345bd89a223a42de4a298a22155450d874f14512fae17582f1209234e2515ca2b17d60bbc7934e7194563d1a732ce6505f20bf41778eb09ccb35646b182ed1aed356617882fb1ab1395e17c82fd1891391e1c2923a8183167406085968fcb1c3c3f24e45885a2fea082d091020938e632f80a320cd38ce288904e8b2f1ab431585970d1d20d6257903310691f8e38487e29bcf1c8c65e4dcf8ab627a26dbc129010522763f4889c9b034e1c6c04dafa4c236bc75b82ef1d5536be17c82f31e211d4e3a9921c9b531f24a334595817204ec2ca92b69b4b11e46d44d558066481a6a1c64b21c92e1634d8b8493d300fc4f44c59805a31620e0c6530381157e34e855e8bb7176c96b46998e024c02043c699010d34fe01f9262979f19545e74b4b8dfa2d2a69ec3e320e1212637f88489a2f1a546f34a898bf22a22684ccb525110d5e1c083568a770ef429d4cf78276496a679c137285d337e2a391d296770b3459d403d8e0200f265ac391217d30e616193c8801720540054a79860a29e22e2c5c5032127ce4f9819097870cfc19c8abe9767249c36e8ffc94f703ec53d4b8fa5764aaa5c2c64525a11636352858c97071ac499c4a898c5e4dc22aec6990ab920263228808922b1aa448a4a7f8d3649b2537c0a11fc9293e5c28a4e94a30e9c027818693f320c4871859093eb068c678917c93e3203c7f949ef837202124f4c70525ca096a4f2c6ff1f61142617d82fd1a890ade14d829917650a863528508853f0a7c15082b705660ac467b42a1853e33cc77b82b51e0d0a7e14f82a105360a7468b42a1853e340c1518f44853f0a64150829f1a11245e48b89e522960a641508ebc922f27a448b82a5055a3bf24f4ce9f1d360acc75149e585220a5c73240f38ec203ca4f0c24d001e008c0618ff692eb32d44ba49db9eea388c1bc8f8a934b34fc6a1837b1a7925fe37f935c8abf16b42af49778cbe026c0f14975843a07dc170497192e23c341928db692e30c7c18e8dce92cf0df497c496386fa0e241c18f3923923d224aec1af285922063758370906f20dc72283191c7120de18f83131cad) (ReplayFast.packedGroup 6 0x1c7c329853f033223e44718592831b17cc281851318ce15aca2d41898e3a4dd20b9c00905d63ec412b87030df20dd4639813b18d505ae3618c1482b717cc0b541578be617e41cf81d30319032e1d08240816f1c843a040af83b23052004c00518c217cc0048c7307422522004cc5b015e0be417d8bd718da002414782a905220a9c6358c51271e2efa004c0b7000a318400484bb182902de1ba838906e63012004c0090e060014630825d1106222481a892d016e2054231838f073e317c0658c04816f17cc2768c67016e0e3c1cf8c5f180a1edc2fe87d0816f17cc2768c6706e630142fe8829172d02be62d8157154602bc0028c610be60dd41bf838918be30145a7840d031502be62d8157154602dc730800518c212f455f870304b2220c4449035125a056c602817318d60b341618bbf18a206245b981b5015e0c6c63141b58be62dc42fb85f906de2da462f83b5210506266308e61097a2afc1c78c5f0f6e05641ab87d106aa119c8418ac882e71c0c62d815704b2223445b8853111224b405b8acb105231b42f987810ee61dec63786cb0d9e15343a087d10a06133c633923517ae155c3d58c6882b7096444688b710a6222c42c8aa3159620a46368e61000a31842f98169073e0dcc5b88b7317ae00dc0ad87730ef61b2c916874082b7318463582cd05862efc628812700b602048598fb682af02dc0028c610be60aa414882a718d631445df93492736319c1df8c5f0d3230542ae8c04816f1c0c0028c610be61f2c05b8157071e0e7c1548291054e317c6028c6b18a22efc3db803b02b24e6c12f83b1170d055e381800518c217cc12c8883206a02dc0ab838f18bd055e63085f3016e0e7c6028815097a032e8d28356816f1f245b840af911e2a8c63085ed0be60ec42068405077a4ddc52d8b7118be1c94323921302b64b5202ec5f70bea1c1c90a40098be600fc01b8c6709da2f5a002cc1518b60a9413e800918a217cc00280af00ca15740208141180a00ec02e82eb05f603bc636854d0ae213b46348c670e0a097444588cf09a2140c28780a9058a31aa02ec14100123144125897b0082019415285f300ba02dc63582c526922a8c0548c67061e14b44f48c6d0aa631a205bc27d0012314434185f30c5629d463787330f56167c3f78c73104e501c3d0405d8aba301401d827d054a095c4468853001231441258065008205044bd850301520b1463586f902ae12fc633850f18d2017436182ab18da15343bd8815108102be0028c5b054a09f41ee82510be62efc05b80af18d60b5c065816b8a06144c28a8c67220a31a2065c03104fa0a9412b888b10b200246288a75016631bc9b38bf0816f00c42f982eb05f631b4276805d18ce31a4382851104ba222c467885909a202cc2a68bf1027203ba057cbbf00620a9413e800918a2092c2fa85f904ae222c4678859015e02cc5f8806b017200a40248c05016e06e421140b78bea17e4125806b017200a40248c050e5a017463686ff19ee16546338ba909a61c242fe8c72816701640908082815f2efc018827d054a095c4468853111621640c4800918a217cc28180af180a0eac473804918e606cc5a68c670a2231a402e8c6d016631bc2ca8bd317e102ce0a287030eaa1dd42a680ed01720aaa057cbbf006209f41528257111621640dc842718ce14443d98c6880bb0c3c2b8878a800b316c152818904fa002462885f317ae00dc17c82571106222c81a902b10b201740578bbf024e02cc28180b718ce1c2c5a684e500a2153460280d50372001404040b7806e09f412b888b10b240ac444886d016e06e40408005000e03542678172816f144405b40b3824e4704000808317e206e40038c0507560e4c6398c5f166a0ec45e440af8e5a316c5eb82f9049609442fb85f5058a2a8c1a9831080bb2f5c01b827d18b60a9417c825711162164467902b03120f7412886870d0a1a0c33a8c6b00ba12fc059855d180a02bc63380cb02d6400c4f48c730a1e0e544138c69028e1b0c11d87b10622160c22f82ab042a11120b5c5550ab631a43d88c6c819731ac17c862b0c42140c2988a750f5631ba057c00918a201945eb803704fa0a9417c8257111640ac12586870d0617dc2fa85f9008e00a405780cb027a055c281852714ea31a4637812b0e664d9c06a80a30aae27fc1a98c6c82af011c2f98eb0816731ac62d8bd705f200dc12885f3177e0b5c0938ca50102000418880050a06144c06a8c670a9a516a02ecc6b18b6062402e8bbf037230141d58efc80bb06cc5eb800918a2092c34386830bea17cc2fc80650aba30140da80b300ba319c0238029019604f49018a130a4e04ac634405d8aba301437c8bd7006e09f415282f904ae222c4678889125a21b40c485ed0be634fc26a85030a0e15340ba815902ae2b1c62f8459089a0e544018af718e61f1c02e40b38aba30140da81bb036600dc13e82a505f2095c445902b110640d40c4800918a20f742f6816b0ece2fc409e8293008e319c2fe8c73072a317c24b8c6f14ea141c26783ed01b20d441aa88d30166201c19188b50855125e316862f24520f5410a93c2852700dc13e82a505f2095c445902b0ece2fc40048c5100ca092c2fa85f90052480c057850301a6036453a812b18de31a429387a518ce156c636418985262efc0c48c0504fa002462885f70be6)) (q (ReplayFast.packedGroup 6 0x11e2fb85f3008d01763499240808f20943ee403f8dfa1d542ad8774807b0b4448b8aa2805f0af49c84009842a08e2002c5f3000a30b4004802f277e2fb49a4830906160ea41ce83a70722319c5eb8c6d18e63184602891118bd00be0028c2d0012011462d86830bee17cc2fc867518d600fc633802f17ae011c639803d02ae0e741638c05282617f463685830ab62d9c5c8829d0702314462f83bf06dd00f60028c2d007a011e2fb85f30e2e0ea4830402f808e00146168009008a0c2498e8c7318d63ffc163802e808f00146168009008a0c2498e8c7318d60e74017403f98d600146168009008a1c640238309007e4992023c5f3000a30b481d80090a4e50ac63580450d0619d42c0830b22f600fe98e839d18e600be3f78c6080130014616800918c20e745df8c5b005e1c3409d82c9007631cc7ff90c920320e8c0158bd705d60c2c6338c05024e31b42ad900311a2218c06d402f800a30b45df8c5b18d60ad40178bd7007e0bac1858c6d0de6011c6338513210e156c467892512361b1c3a04047800a30b434185f30cea50ac5d6903a807f31ac0178005185a0024630839d177e18ac310917b18ce14dc28980470196508c639803f1809011e6338bd718b61a0c33a8c6d0b060bf49d7403f977e0014616800918c20e748bd8c670a26316c15a85f30bfa2d945bd840f066e2e9a017cc5b177e0ad40028c2d001231841ce804b0612056c7ff837304ea4c748bd82bb180a1bc46398c6718a24a3c390858e80132efc0028c2d0c5e18841ee8047180a079c0dc802f18d600fc02e8bd700960c24004815b263a29b41c38c7280bb00bc0028c2d0c4217cc315805d285640ec2ec853880bb316c5df8127007e00bc6358005185a0f740238c050372188431781e7056218ac63385371aaa144c2ad8a6d18da0e1c1208c72807f00bc6358005185a0ea477e402f977e001461683dd008e30140dc86210c5e079c62d82b104921a0c2fb85f50be619d4386802f17ae00fc15f872d14ae1bbc02e83a918e617f4633942b2076408429287850b0101765eb8005185a1a0c33a90c920320c2c633858318da156c52940478be617e402783a7031d00fe628805b005a316c09382b107ba06e40408855007e011c62f83791655011e2fb85f90c5a18bc1b88b8106dd00fe62d82b1000a30b41ba83911656317a017c005185a1c345df8c5b05620f74316862f0c42012c184892f04ea412415f8375072230140f38c5107ae317c01781b91656016c1d98855115e29740408345080500f61cd8c6080770b248ee40098be618ac31085370a7215b4a1540078be617e43ec4005800a03546024005982a0014630805d03b200ec5f8800718e600241288c5b007a01040a0831d18a20b045e0403b800e31cc01d803f18d60174004800518c209440238c1503b2316c1548173111a22dc01e804112f6480c1258503010a3142023c137007b032c188400780ba001c01e813d182900f6003800905d600ec01f8c6b0df20e2412f888b119e01740238c67007a143c63481471829011e02e80090d0e1a0c2fa85f9008e02bc628824b00ca4e248dd400780120bac01d803f18d61be41c4825f000e319c0528c51015f00fc635805d008e223445b800904a217cc62d831d17e202bc2758503010902be36d871112f60c42052c05d008e001463082c100ca02bc05240858df20a5c05b400780120bac01d803f18d61be41c4825f1116233c444886d1106223c02e800518c217dc2fc85fd007a140c0b5828f058231440ba800702b2468462f83b1071e0dba01fc05d00120bac0028c610be60b349a48c67007e1c1404280d5180a04ec63985fd0712097c44588cf10de00f4281816b815606cc0bb413b874204ea06ac05d00863a6a042c05d010a17cc9a48c67182a09440028c61001201740ab8c0517ae046401f82eb028e04f4634831117e2155406580b118e603548149002810b021402ecc5b177e00c40028c61054e05cc44688b7031a31a402e8c6f063e31441918c63187231ac37c818880bb2efc0c68c69025a00c41538173110a225c44688b7111623ac42c800905d6001463085ed00ba31ac37c8515036a1d041a480b30106000432687210e3e2fc40cc8c5111ee48a44998871120a0efc8b6930d28d63edc8118c5e80bb2efc0c68c69025a00c41538173111621642f9872702d60174125801318a2016c04185030a222d34633416b977e0634634812d00620a9c0b98885112e222c42c88cf02d6002417582510be618ac3108c6d06222d2c63383490e16013421384a309d64db40d980e7047e30520c6cbbf0376063463587a9177e06ec0c68c6b04b231ba0ddcbbf054e002412881bb0622095c3d78c6a83772efc153803102e6222c42c80b317e2097463587a918d600146308c6f063e06ea12ec2a7006205cc445885901662fc444688b70df22d6c6378595016e314212bc00905d609445eb83110f4a4d6c637418d801209440ad818d062105ae5df8c5b02d6095a12cc00518c20c7c62882c30e5a0c944938bf084af00c41538173111a22dc44588eb10b21ac434185ed0be619d463481b518d6095c281851118ce1c2c5a684e5009a1eb42c04257800a31840968031054e05cc44588590166020c5f8805b037731441618bae836b04b415380310df2145405987410b7e020c00085c10e3a) (q (ReplayFast.packedGroup 6 0x18dc27d8651081e2ae44138e44856b105c5278daf007b1e9c01e42138112008408386730baa116c22e878f04264c0c97e80e31f92053402283108427022422d845d0446008408386730baa084c179879f1f920ad4184814d14e600bc20f8a4f063b0ca46dd8ef3063a3c42194c38f1b7a0ca477b43fb9c023d241c08f38871f0c4c18b8db4856b12647e4845b08ba1e3c33983110282038c9c48187287613f403983c50792209c5fd87a7149e0e3c5528df119d20ad475b438f9b923d1418b8f2485e71e3c01081070ce61754641913712261ed407184fb029a025402294370ea10086044802105e60e3c0839127049a09241fd89891996103a1fdc451133226344c88b9d13690e3e126824908b611743c7831085e7088c124824b020e050417982cf07ba106c893838f13310bce08382f3224e26644c283fb12e625bc1f7c3ef22050fee1fd838fa2062652179c4171d0e1bb4124824b049e26345fd8827209a24344694021820e1754010814e843b0e3c7938d7105e63b6a010c8b50112041c2e988cb0c7206bc0d187d90d16150410e84990042233c4fd89e313d63c044bc48cf8492092c46791d9082e1e9c48b88d39396273c4e48b9d138d233e232898d133226844ce89690b6a274a010c4510041232e08385d30432319410f868b08b6119485680e7135a26544d0899d0c96201482c4089820e19cc2ea822902a2053c0208089102522d608385d50b42244c3458d229027041c0148f87235e3ab2044c107045202240d184b7043d0226782822910261754083814f02a2010400d898d011225a41f08994915f200c99448ad9cb238dc1768e6a912f19640e98bf69113222443882fb1c8d22261bb837b266d22161c48f3e9107300461a8381189921e661b8c030702313a438cd5d1d6a0bf476648658dae2192437c22f082a4882436d32f265919c66d78671064505265de8c53029119c61bb837b0ce121566d083811b152096006801701e1208e02d872125c119ce26586728b3b1324265859d0321201e26484cb032217542cf4801817a20022cfc59d23be49ac2cf45e58bca41f2339c4c90fb20642010c0210ce51f7618687dd27f9200e00f801101e1191e3238de49003010407847f1870e38da3f2c5f325591f8e37687e900520d9c3e147dd808a0522328c82d104619423ecc5d50b3d1df62f388f48ca31f0c3be451d8ca214720eac1d5239e2ff23e8c019001a063a3e3c793017a14223d7cf391d860bec7b1478b826a39fa22bc4bd1052209c25f844b08ae11543d7878b24311ebe5a381350f26499438685728f534204782819122f9147628e8eb68e4b01240258bfa8b83196439245378a6e17023c9c1350f4a1e4c73347a5826a39523c9c2ed1c691e2e1708b470a131e2c2848e3505f2354a3c5ce290f2635223b9c97505b61dca207ce65081d1e1606382188ef3201416d848309f2448a3b9c4831c991c9e09b82188e4b1a9c8bd89d125951c7e35386168e0b011415e826c8db70bf478746cf8d9e37e479483811e391b3e3678dfd06f23c82367c38706f637da365c37b0d8f3c6c6bc82fd1e6d0b8e17182ef05ee380a171cd3b05e23502170c2e305c21b5445642e785ce414a34cca2b1ce11a164e890a08ceb081451b425f822248dc2a2825e881f103c33a82ff1d4d19d66ad82f51ad917062e08eb88ca32fcc32846719aca0bbc75946519d560bc476d46478a320bc46f7461f900a07cc242887914c917d695987508bdb17b42fa8e0106fa3ce22fac38306ee37fa2f6ceb726a237922f5c01f002203aa2e0cf4d05ea3c4a2dfc00f1ecd169605e8d1c8b2b0dec61a4593839a163e02181868b034384347456b85fa31da2aec2fd1db50b9e36a86d7233e0b9a2accf811c220e2476945518e1a412229bc5371dca0bb4795453785e22cca298c71724c914b6317862d07a9149e022826c8a4b0bd4701451d97de3c4228ccdfb1bea0bec6f14507825a04845ae44ed831a438496644e7878e4e42272c64b2485136697481af043e25745c4892689ab08bc04981e089a703ec89c44bb89123c2a25aca8b15522ad43598aa6892f197c8ca448788fa46ca133c00d097a099c8aa44278b4e2d8a211c415266a0782207ce651d7e3c641798d8488071a6c3fe83ff22e50ede19f846f076d0ece19f847717490b1637e82c511961de21d1c2e524d60b8c0fe868e873b057c135844f031d0e6e59b839b08f6121c59f439b97322ce21c8c3fd154d0e3e6b882f705fe3aaa1aac0bb1a390c8e19183551e7e0ddc7604355870a0dec75a43519af60dec6c343239e923adc1bf8f38863f104c94a430f982e40bc808430b8ca2235c43992050a310b1637e803909a10b060618110855f0abc092812d197d0abe66981231b4d0aae7318cd9024e3542153c6f9055e3ec214bc1351aa639541798e3485271a94285427d8d4a464a12fc6a90af90976389830b209109663ed90a884af4c140c54241897e39da0ddc00d23fd06e63c880e70b0106d614083d8831b003c8f04189878e0f6a0bbc64b0f9628bc9214105820a210a02fc64700bd05d60b68b0282e70fe40b687cd1c3105ae3858709214102a600880a882b708bc0d384d882b343d40f1413b82da291a06ac6552035032e82b8b1e816f196480d40af8346089c10d40a58bf248ca042c40703cd020610a813f0475) (ReplayFast.packedGroup 6 0x25ba425c1f90d3e195435585f306b606bc24a839503120d7e407835e8d1b18dc3f491ee83e3059c34681f903e208d20c4c9cb0fd60622042c1a701090e564259080815f1264057439387260e5480849fb8fb651e24f7c79b1f3e2fd24f6c23121ad212e1cf884a93d70614150484b874240422efc17b109513f623b833f12210ad615a84fd203907c62ef869f0be6150415a81f103f61944511901c88eb1e6c23a49e98f1a278e2ec89d5938a493a0acd06902b1082e35687eb0415270e2d9879b138527162a292fb09ae17640bd89c482b3068c111908502b1273e0d182231f71272e7fd8dab0ddd27261bd8e5a938f3e04769837f1ebd26fe7468e2f06fe39ba4d0ce5b1cd60dfc714499d8eda38c433b9037215106e62f081b892f7482430a497983020a8223ec47d1f8525d635c8973921e230c492496f9ff63bea080c101004125268bd8cce8d671a843594413882602744ea8a8323a205420bfc231034642142e9819121ea00a40bf82f2928326f401049318d5227b2497c40f125b10bc21a83d4924f0274a2c492588ee426a488d0fd17e9229e2b180ee9147041c94e4895895240cc5fa47ff98ee01bc77b479f834a022c0f4478588de426a343c24b04920b3a301d2a70c0516462268aca8827104c3cf44af8446488218fc17f063d0eee7e1836e876f3f249b7878486af00640d0925884f71a1c10c41c3820e2a12085d25d021600a20cdc33f0ca60ffc237819b038612bc1db9009117222f445388fd10e60eec9d18ab1112a09ec37a859106ad1ace2ee89be8b234c44451447581f61642134c10300e5032e100823500150246359826901962a7463f8af7044a0244589869d0ffe11d4574883f163e192c69e8ad908224eac84485b90b6a284c8398b0c88eb0244589869d04d2032c54e8c7f15ee269c4d48475208e2c7c58685b521b64d0c563890720ca443c2298ad8819720f406548f98a8e1db2065c8f916421ff42238ad9107e1f2c06548f995ee2c84242883f1e162c7a47ac1a503d1233ea3b8150919705fc26a479f84c22e3a134c83f04d1196e00692ae84d320f45228b1f04d21934465426984d2196c41e8ba28d6720f4590465b8cb6024458986952285196e134883d176909a657b8b1f150e09a49d5911884d329140488b130d3a09a454e865b142616e498f465b81222c4c7828b19090646da2edcba1128916a632d928a812320fc2a68091163d11d62058493210216a2048cb1308ea0244581846d0d66329c4ac895b213e230c2ed8a1319b651bc8cb8b0d156616cc32f80a3264a2c622edc79f153a02445818ca712b6230c4a990eb0bb61acc0d3846d100a10841118539158e0cdc9e984a903da0f7410c92a901ea041c409cb0d0cc22c623cfc91d102602445818ca703e63214590895910fe254c87581f308da201449893d316320ee456346b381222c0c236880519f629122edcae90bb629140488b0308ce201483c895312b243ac43f90a5153a1acc95a8a128d67068c4028b0315d2119c21082230a721264563821b03da4f4a2edc09116062014686409181221acc54e88f51352269c41e8b21208e2c3434b85db0f3d1ace41e93831641024647a883d16421ffc34b842115d21acc54e864b1a7a2b64208822503464eac84488cf142616cc2dd8b19161a497432f911d01220794021817911a9233e11289a713524aa44e088ce8d672ba441e86b3164123d641e8b21148a120c8ad45db8926269c4d48f050bb6233e58c858b161914e62f080e70446233c0a981d30f22178452f8223213a14e2467c7910346178452f80e7044643e429cc53902a6053c9a4936f0f6914e681d831089b7049c72e44759626233c57b88f5160611d4509833f08ee453478584af0a722c8223ac4db08ea2a7447bc22320e911d647a8b0308ea3c2c8a68b21095614e61f9844f15b1136e47a8b0315d211bc95a846f134e26a450985e10c960f9ca348a9d03f2068c1119085253a26ec07a810716322fd43cd866124aa2554586873911fa197c04f85350a72136c277862b005208241b0853d15b231c45ac8b2091eb31fc41e8a9d212a2c82475c77f184523a623b84ac91cf0cdc25641718bb205c2471ca2d1299233e57b8a45119e2c0c1ff88d388ee44f2467ca450c9a20f4465cb2128d6242447e8fcd088e2b6245ad3c51061204e07b8a128ca3037c8a945db8452176c8be43e587ca11cc32684ab0ca234323cfca130f3b16ec98f46518cc6448216dc2db0849125e04f84968b53089c32e8b7d1282010c64744fb892645f21e6c3cd079e16a226cc5a9078e1fb220bd07509b10ca63cd90e881fb123407e913885e7197411381a303c50ad6350850a818b01b4315868f0b2e031214fc917053e0114a09417582ea28f201ec5b526610086083803d0baa19cc010881304270544020814e811319cc5398150807b022401e85d3108100f610981070baa114401e82e524d61e742d0403d8426114411180890042041c33985d5056a050417980290096175422882f3020e449c01e841b22a90bce7568541104900f62288107224e105c1799399007a105c4148a4f0a390bce0839127082e114433985d50a2e4bf44898d1d085a18dc27d8651104e293c722851d15710ad61098451020e449c1118089004219cc2ea814d0b2629cc62984170a4e0ad497e8913085a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc23b89ef0f364954104896c99970ffc881819b15ee41d45744cbf948a32f4876907508e628e2636c00b09de2a6469485e30ba22a5c4f78a9a8baf0e4400585dd0d42494c2eb8d290c5213bc63685d302a22a1c07a896d08be07e47e08465086646f48768e9112ae2c6429e88e509e2351a636c00b0bba34a42778c6d225e32f65229359147531b66948ba718da31aa277ca3108062a721c8ca490ca60ffc6528391162e225450b84ef0bd20542277c5d3163a14fc07a847713de1e6c92a8b110413082439c84ef25a522561ff910303362bec83a8aec87230ffc2ee85d71a522c4465e8391142e174c5438b1d1cc211dc44a439187fe0e448818acb089a2bea65ecb2108c62b743f08a870f9a2a1450b4cb7a1da4bfc5894a859d2639ac0968ce08bdf1f2c7e6869d25490e461a290ce831320ec36081890462089c542846b0ffa41b42f7844d072202140b481830c062cde54e8c6f14250e463fe906d166e2a4456f90ed20de44a45748391032623fa2f7cbab174a02140b481830c062a742f78ac68c0719143e4869b0c052e965488ba522dd2eae5d5833714092a1623583b30a2b28048958a0688d72a846378a16831306248978cb6831332dc1ff883b107e1b0c36086bf08d614541158a1722062bec0cd844d03f22bb40d7849501ab0cfc56e89b9136a0ffc32986ab09622a1445e87c50f9a21cc4f88b2101aa17cc9838c1702d2062426e81bd00f62c4265bc83b08d608ac63543d38ffa43c41e98b5a8a2b08ac22f8c6b225e14525d2ca09068a2aea28ac3ff0842285c730819b068a2bb42588495117a23f49d1873908ee13f47a58d05163a14549498b1088d720ec65e8cb7149228c43fe920f08f2254c4ac8ba5208a43ac43f8a37089a28ec23581f324e132f61d28cb7a25e32961ff8e5315410e965248a31074a28d2647c125025632da642c1291a61320e57f8da915f931ee3fe905f15c131ce32e82f3073e485a636c3ff084241d46364c6b98d627f2065ca49019628c25ebc7fd17ad2d6e34d92868ed31da44e6cb0115c22d6c4e647698ca62c0457087690f360fb49674c6fa8ba22e44924ba7942e2e9c4fe4c6d833645a45764c6b876629225d3c403142529f639f8ba7080229f24b6cb1112da2c32601c557180531a6730800b15192eae50b916f14012e9e5d38bab18cf1a6c3e4864518f5318e36986dd0f2d0a9e7e18238816302c41534c61861a054a62fc16306d5316e02080eb18a6063497d49bd835226f2629c01725093146008836a987304e40358215284130d639990148ef7003498a477785d60b92364c7770d921dea4bfc14125b9016e4bf805b276d163602585eb030e1632616c2eb01d5217633d8e4e90af217442b4c2380b6020a60ac67b2461302e0d1822097770a1414380171775301655b827915d907260ed81c90c7909f681e827d2075280e602833f0676280a0b5c6a502d53016555833d141912d636987a0821f25441eb40db896a2ada06bc0d70006036a034c0c3021e01a47e24083805a020a043caff15fa2c040438a5c80d301a408742a780624b1c1534039807204ac2aa920b01b5300e06d902d272d3006388920897af2bfc57e88dd160111a62348aef08f62b82237c47717ad11a6234846f15bd2ff657793c714792fce54c8a97099e2a725f8c6e90d1d2fbe23c8bd789062bba07cca0d01f22c023b4c7c914b919ae34e8b60875303243b443a787520e9c88946478ffa19aa292ce591cd60bbc6ab45198c8e1464176852497a704d46ed46b394be175c3c880e70d6611c481d83110a8646e25e4d02f0e96484240fc65d178d13a640f86550d3e13a25e3c1a322f12f06024804303392efe352930480bf1ff402f4bb585fa35322aec2f90ab92eb6293826d009e07824a4d33f129209b25d1c22920e92e7e36b934a834306844a34b9d8cb202424e8c65922f627442ba45c98b9215047dd850a9733358c1bf8d8a972f35146ab829706fe10d46a54b9182c24ca25c7c0df128e06840d2865093c725e44f14b89844a068c8774b87a3f6087a5c0c7fd202241443e2906296f720f45654b73a85a2e241444a2b8cb228ac854447181ce11c25b8c48b2171288e2f98a2296df51744a24b69886210dc1ea4b678a82493a5b2c4930452105a1b2c7e906ca460a5b1d15916b73f7c4aa468d8b9a1a349fc4b538f3616b407d92be9697196460591fa836b1fac0da491188ee24425a3c08f03c12cd68dc814c966710d428e4895866e22521aec191020e19ca0bcc17906ba41a2598d33f04da19644a44b2b99e22e7a581c0ef0d4a381a573d09d02f6226a558c90f1186426a544c5e10f1a1ed2543c0e703392a1688687f694eb125420d4a718a82082c8fe49f5844627d24b2c5ab12c929b614a8cbc94cb0bf46ac48cb827249122d2c41111950c1618185a4854f00c415340478e1e011a079c30501e50e661cc93e294bb024458149798cb225e252dc5cd19bd295e98b90c2836f193c0db4a538a8233d24b1c37512c5292e23b92b48a1b18d4286475986e61d623efc7170fbd1d6e387875a945f12149624a2da2620e8488347db81de14223eac7eb0d190e5634f91310faa1f6c0c186550d5617cc0d3840706b60e54042903f03123f4c032901c94571ef405b4a23817647c250cd2fb0756429a4ffc35b080a0f44140827f203a) (ReplayFast.packedGroup 6 0x8d452e402f80ca20fc0c48a3d133626640a5800b089a2afc0178a5d0caa1a7c8b88a0d00ce2bfc34e877116c225344a588df1fbe157c5708b011096449c084825900c205f2033c83f029606240058a3d00ca00bc52e869f0caa07e44cd899913f6059c4258768805f07e432987fd13362664355869b18ce180c3238b5b07ba0fb420081690e7225145708aab20f606bc1ad9075092a0d940da88310a5a1b0c35f903f005e272c3cc83af0e1e1ed2032c83f031228f432987fd0296002c03a86ab15de07c432a869f22e228340328aff0d3a2d8c570846f1066254c4aa906511ae21cc81890510f8a05a460b81bd037e13341e987ef0c3a146c57e4065907e052c0c48a3d102a11740f89171141a0e4c34f865500163f4c57787fd14322bf405580a7240601940338fdd16c62c0457085b109e2101423583d083e31ff452e8b5b128a41ec23791bc831320fc3fe814b102a2de457f869d03122b4422e87cb22ea493481841898ffa052c26d8a5d16b625344a588c511fa275c0b4881f07ba205a0a5c83f152a0ad451e81970ca6002c03a814b22222b420a5c83f152a0ad45fe87fd089a2afc0a58aff0d3a1dc42ed881c829720fc54a82b517fa205451e818914ba1a7c32a887b15c20d7c0058fd30be6065c329899b13321aac50c89fb24a62bf40f8887502962aaa15ac83f152a2054005839508c6117456887cb25da28344cd8999102a13a452e80b715fe1a7417940b78d3e19747e985f30d5617749298791039a275405b90110dbe203c3dc8d2b03920ad428044e9a5da28343fe84e8872b20fc54a899b09f21a7c89887c50a2e2bfc34e9031128a41ec43e90e7237a2bbc57084650729145e41f8a9509f24bb4506899b1332286457e851715de14fc1ca8465086246f40b389571602239423a453f8a2e2bbc4cd899915c231ec86280f903da059a28bca0d03e616a227cd2ed141a1ff452e84e996de2d6a26ec46f21f5136e0d182270d3e28b2243c231217a027c34f8897090d134e0f98778890f197434f818304b213a2235c46509a510ce328857e87572a3c1f18a90874f2b741f18aec87432d2473a83891c550e7e72f8d4f024e335a1c8c80509f10ca666a84db1a990bce5b7903084cb12142458ade841349ac34740cb8946032a0c2c7cb25c503164ad88c314c5021626e868c80170994042800b107e20ec1c880c50cba0ca40d182f3044e11741048fc118ca06040bd8d2913362664232810b0bc62f5a062c83f001609941c881a5010a20ec4cd8999147a2bfc34e80c522e21a7c1d38a0d030a113455f87710cd625144a6907b11be479c8de855f0f32119458085d125fa04248eb83a0830b002c41f8085107609941c880c5034a2bbc8b88a0d0d3e0e9c32a8aff0d3a28f43fe86ab16c62b841d083ab073e305c1e9818517922bf443a8aaa87a706bc2f989991336466426e868d160216b48ce43a18ca61ff48088b810f8a0e84200881b20862aaa062c7fd018a29742f18b5b22fe320a1c8c00b107e0da641d8b068653089c63942658bba20ec41f800b010a2de41c88b07018a34a432a86a1133228f411a89fb04ca212c0f889cc84cb002c41f883b0bba02145bc8391160e031432a8a3d0d4208d450c8afd10ea2aac4f5865322e228344cc845f15de09845b18ae1080a4e84908827f08de1ce43d391bd12aa255c47e88e50fe611d43e28b01236a042428b4235947a194c4cc85dd1a521ff422e8ad103e20fe43e583291601078e1b48444818b1ff452e86450f921a6c5ad8647129a252c39c88c511fa17fc40b84cd07ba14d453e8739099a14d457e91d515550216005883f107603140f18b07046a2a5434f865d04ca44c40c187c5074202140f3819322522bbc2268abf15c22bfc245869d27ed09965688aff0f961a7460c41e3952a2c1c0d28bfd15fe113455f87710bb619aa0d2cad1147a17bc57f40c5907620fc005839103c6197485e86a104ca25e458380c52262060c1d0808503ce064c0d28a9522522bbc4cc901d18f6059c07c40c5907620fc005839103c642f45838ad1152a28343e585a928ba0312132c1e3046b19745838209152a29743fe865d0c062d6c0b48945010a439c570420995a229741e9860307ba0f8c0b481e7034e2b820f1ca95147a062452e85dd160e34a411a81e30caa27ac4fd85f30ca61a84355819710f608241328cff15562b84202835f0d0e07c40a543918bba1714187c7a30b39052e0c8814b08ca27fa0a5c14b0ffa46f4885866912a9099650c8afc84134f1c57741e38ca6118c5688a9501ce0fe43e594091f9a065c0a68169126603d44798b8083132c1c3fe8b5b128a2e8454a40c5928a34d2005c83b107e062410483910cba494c355846b0bc617a42e887b10d7a002c63981a305e6485c22e84631f8246b48bb81f9085e10cc2438419144603141888ced04ca5074187400b80162a640f18a970d3a193c8ed8a8f0306202c898446b8cba34a4362867b03c631cc179916302d211943018cb715b1078e0058a9d21da180c23981691522069c0f143918cba494c58b83910bc6174458889ef16390e461c88aa125da11aa1c8c65d0d8a1a446948b2118e60bcc56e81692491082641d883f03120e442eb8c6d0412178c2e8912f148228fc4f78a42841334a465f865307fe100c5898ccb174e174c0a88b1901ea)) (q (ReplayFast.packedGroup 6 0x7521b2c8111b550d6e5f58a6486a7088c4e043358dd61f8a14fc28f053d0b1624987a8856f156c1624277852a379a0bec277056d02be0578455001605f4582845915920cdc2278b6d15f10c2e2a085c31fc245148c942f38616242215cc6410c9a29120bec0af0572113c0be8459157a0cdc19a417d857202bc22c817d1fb211dc40290fb1c7a254c332869321d64d4c563417d85720bcc8c2864b05721adc3318cfb015e11640be8a34866b23a415c42f388ee0ae60578455089e2bbc22c817d157d0ad609a8e88846b16d451240af815e002c11a8b22831311e40c44267868a23a211ac00b108202bc2238453159605f457d41a585120f420cac79101ce178460a40af837a114c057800b159202bc0ca84470349065622380af032a07c60058af8832b02bc0ca81f10822089406780910ffa47a45ad41f188a6002c56481f10016111c57c41f18016291c50a800b09060ce482d8ff903da0fb457584bf211d065622980af00162b240ca8447015e06960058af909a62a7a0cac453015e002c5648447015e002c0ca8af881ab068c5c39162815f002c11a80ae816f02dc54a40afa1b202bc84a8a92815f02bc25181bc815f002c11a81bd03e202bc11280d4815f114c0f887fd21b21a5c0d28abd1476282c4219057014e1dc44848af311ae21cc50c86a5015e2bc20d2c45303e2436434b822906ba265455e8a3b04ce2b7c1f684891ff20cd455481a5096e45f2133c9950452124c782814b211a2bd426f858b15e107c600581f1046b111c42041f1a1b22bbc0dfc0910ffa401a0dec00b1081025e0718096834b0254133419b8f421ed20ccc2eb08bd025e2f38096832b08a41758421096e1dca0c4c8b922ce36920bfca49278e2a820bec4830ef205e6332907c829708a427d4133a10a0d7487a412f9fce2d82085c493080e16943d441098c82462206ac1a3243d033e0d19106819b380c7ab85fd1eb903166b68d7f064e35a203ec3eb0da21cfc03e893b11220ae205bc201184102be03d85bb036d02ae08381c30c72087a053c73d1085026e3e68a5c80eb449c1dd40678ffa201457d405fa1d6017a032c3f31d09017e402842a805f069c20681e48017017c41d802f107e002c032806700ea029c04d912f146244ac51b409b889a026a053d2ed013a027c85e89ed015d026e3fe809b225e28c204dc47919f60e9203ac06700ca017c017800b04564bac8b8807522a2319c56c8477254632dc31f925280eb113403a8cbf0126022c0d192a106c2421423290ed11a901d61ff840315d211dc56380c519c5019e032805f107600bc41f806715424bb46528a4880cf4bac2e9917115da2c7459083e708e62fd44aa895b11fa230c87884a915ba0cdc2c8406580be108441d802f00ca019c50b8a49194a066c0fc889515da1b0435f8495035e0354033802f107601945248a17194a017c210819b15da449c07a849507fe26dc4d9800b00ea0dd4226835b1cc20d1425888bd117e21cc4338735037a04bc0ca8199019a033c42788a1120611dc79d406780ce019602f883b005e019450b809b15da45dc6378aa0813700bc41d8065142e0f9c239809b15ba4f04550822716f22c5c5a9833f163a12a42e888bd1a5223f48788b20813700bc23983e71076019450b89b9136a017c0058075089a0d847308345095222e445f886721ce2a8411381a316f246b458b80f501a22d4c0998b1d0b6e042c04d8b1080cb017c41d802f107e002c03291770156118c28a847721da042496f8c6f13022a3c05b80a682132b648228a9c8157017c0329177107600bc22683b317550196017806522a244b2053d2ff1531019602f802f089a01948ba84db08ca029c05540658ffa41b45d2405f907600bc02f8afb100a11b40328cfb1491019641d805f137226d441f845d001601949768093011608c4550817f22fa05e424c4065805e20ec02f8afb107e117400581091642136c0328aa08213329c4ad88c312a63fa4236880520da2bb4203806515422de440f8b1702d244d44498ab701462c42032cf6d142d017e02f8065107e20ec22f802f00161ff4084822b0ba645c43598cbd08de100c8de8b191626256c46e88c3161a44d40508ab282130194033c83b005e44bc635405f907e20ec22f806500ce17a402f82eb08ba00bc00587fd02120e4c6948141027a44bc3398969146228ec23c81f3145e440c89490eb07ba0ff40c9842b24a20b649be83110fd21fac1a941098ffa13bc65e847919f5019602f883b107e1174017800b0cba069c203806509b6089c5bc8179178e11bc02191bd21da256c4d489a71626230c62e913514262acc5a9808f24be2c62032c83b107e1174017800b00ca4bb404e809f217a121c057ca8b17e62a741fe8b8480cb00bc0328a9318de282a032c7fd107620fc22e802f194e11b44a9895912b643b4875906510fe230c59b818320a22db4332842b124a280418b926880bf017c0178065225e28e2032c9df005d017e032802f107e11a441d845d0cba136c11380ab014e17a402f40aba1da2ba2053c3e7237a43b44ad8a1311864262032c83b107e1174017800b00ca277c5488a39286a2b7a033c83b005e44bc065406588d20194976848721da2a72032c9df152231bc504402f907e00bc1b4405f8d8a19ec057402f907e20544cd8189147a00bc56881a500be) (ReplayFast.packedGroup 6 0x4cc24945a594aa28c22cdd305260e06ac1ea458b91fa2022274c6a50ae9043e008802702c2043a249ca8f0cea2b6a23dcad30e9a2b5207bc0f701f62a6a1d3c65920324c4c86f85748483170c5b3402f907a00ba04cc65300fb0fe4951402f815e20fc01784490132292457d8add00fa12f423d849307f2120c1204099889201f40178b2315f6285c4dc89b50c9611ec5c490470cb22c4404885bb09062fe203ec02f00fa112426f407d874e00bc03e84bd0b1619644da89b9142e2bb457d93ad22b208940d1921712ae041491f81e5013223942748b108b1700bc63f93ac89d305ec23a802924ba2c721d3c02f01222b7459183a72235137e2d68afa87530ea41744133959a122c547402f907e00ba082c08f11e900be057810500fa12f409989b1135a2b6c10f8aeb08922be40178a470ca610ae1fc9266805f124c0d782251712349c9748659005e02440b48602843f0f8c2e08af918fe13a45234133820a1a5c2248133044a137a099c449097a10ac0828493035e1a5c03e908f043e349c84692e90266137e8a185b688d74f844f34133a1022d2c04887fd005e05a460f402fa10204cc017442b820a01f425e842b0b52137c112846a89bf1a5c2cd91330b4911ae34b81a3247e11ac5668acf15a6192c23f85bb25e111ae3e587d712560f8c4a68ae3213e3d82215cc7f069f3c2c1a7848915990d3e4218177121228e447e8fcc820b0bac0828a9f135626bc56d87fd0f96112457c848503e623649f78a4712a62554875906511fa10a4215909314fe20641a787570d3a02443b78b1509be2c3c32787f30de61cec8124105889211ac082858a89f3425450043ab875613e22d4ca150b5228221c9caeb153e2be496c8ada820b041424683928b53282c69e8a0680fb12fc03e433d867a285a2c5ca9f15422a3c2afd1331525105e2e98a0a867b28544fe85cb140d01f6057800b00fa11242eb407d907e0cf425e8417089201f425e846b080218fa28ac5dd159d11ae5058a01142e4e0c50a407d80fa292452380af07d328dc1fb8514867b20fc19e8ab5067a01f45198ab725ee2a9a19ec449067a157c575433d80fa12f423583e880fb20fc03e84bd067a105e24980af082d035606a8af889db0fdc951439395f23c2c57d433d867a0e4c23dcaa12506285a1c9c39321b22a7a1c9c1f3270616a450a433d88922be4549909515f5035656783f70b21033e322915e80fb20fc224807d156a2adc5538aa91a7a02bc552407d89da112425e807d15be2bac54881a30d5e2bb434b864b132228244c980cf01aa0794232816927d64c7c52c8ae50b7602441c98ae2819f1a5c32f879d15c501f61f584ed097a033c5508a17180a1abc19e807d0cd22c42067c4bd089213b433583eb019e11ec23292b1067a09e43ff86590cdd11ee23d858a819f28042ed8a0708f6033c337d1f3012119ae1f58a0b15260cf413c86af00fa2bc4334c65f0ffd13b6224820109da002c06d44ed907e080405784ed0c8f0fdc1f58acc8c7f0cf472e461b9362265c4c98d3d137117fe51993c7151517be327915e84e7314413945dda2ae2a3a2a0c5410c96178c2ee907115d9178e32585dd20e24b6455045dd951e50a456945db942e28548388a0a8baf2a945548ab722662ad22e9c9fd278e28022c5c28f0b15170623f92990c364a8a2dbca3b0b962b3a2d6caed15ba0f8452445a5959a28dc32690dc8b372bec56f8177159d164657d92c1159d162e19e82791df2166c9cc8bbd065b3c4c7a7832d1b7d0fa61f489fc8abf2bb486c8ade8a832a7c5918aeb15f23efc56d453f84f22a42296caa5156a2abc9fa8aac87d3285c1f48a088227044c198451b8dae0dba28bc287050a1b7c00c836e8a2b1a5c51b864b2096410227dcaa1149229dc57643e987d212244548955237913be2778aa089f3192c95144efa29e2922276c4ed153e2c8c59484ee89db192c27684f91522462455044f98c9613e448488fd0fee39443e5886b15d913e632586b7108619943318b7115d913c65538177156d13be575900b153d13b65668a8f10d6281a274c6532401137e9a789e32872429a26dce2b06f238b2054c0190151134e1c28dd0863f196447f831f26650e4e9398392895307e40d18223210a23dc678894713762cac014809d06c210621cac0fb13850e4e32f83930bb21a9426b90a7072a15f4a399347160501be84e817b013e4aa45f381a3044633c432c908513ea2b9c2438a6f078a01ba243c029113609a2239c22316e911ae19e83eb1cb9118e0458659128e079437186ed0a021fb40ea427b801a00641d7406f8d5e2ef413d806e88470324347413388462204a08410b844a124c974840b2102068c0858133058a105c0f08049009e277216ec75720260b72149c5f3052504062ea84630c7206a40804463820e42144a0413d827a08fa053c697014d0e562658394872727cc1c9435b85fa0d6a230c0af0eb1042e114810a88bf29a43fd42c584520b1201fc2fd007d1176057875a88b702bc48f44599fb2170222ac0af2385114e057904c889b02bc2304407815e118a202c0af08b5100e057845c87cf15dc6004373815e0dca1e9c0af1ffd0eee8e784ec875f19bc0c343a58daa2672046c08d2345030606085a0825304a4514439592f227121c9c97913d10d5e2fc835686d30a8c41141d58086))) (q (q (ReplayFast.packedGroup 6 0x94c1a18095149201e41fa80f716fe149c2608d0281ef024c04a80efa0ea13ba04ac02501262b2c50b8ab706862b74129840b012a00941fb911b16fe2cc40484095804a2b2c56e8ab704a62eb41fb8e2c812706fc0578025012a024c55e91331571024e04a8093004a42545464093804a31fc0494095902a009404a844c814f16340774095812a12fc83a4095897e009407b917b012a10242478815014e052408586270c5250442c2836307321c1415f817f0d4a091c13287b118c1029e2478409004a196482a89d1014e48f207bc4bf01ee0254204848f102a0094082812f2832420419785090f261f1c21e8435100e447ca08926b05ca29bc0d286d5281e0c144bd412f8f5a0b5c05080670ede1a5c0974105820a0cbc2848793087a10d4a088b02820b1ec43d187ad0b3a0b4416b8281032903de25f848f012a10240d38e490cb24154840802501ee1f6c0d3865903ca060408285df102a4d3c3e3802881ef196491e9291034e06d484088150f621e8c984859d11d646a42ba867701de13e4123907f0b4203dc6d38d2f025636b20d2c5f30d4a0394a3d4149a2f610ec21e84350292504430a818d1f6a0b92097c12f28d506560ca8247086a1d840e2911f28221e5c6618c52832b42042f986a50f121dfc62d88eb1ff61d4c0ca8e48814f1c1435283d1086a091a03ec50900fa1e4a04ac4bd097e123c0128095129209b499583d3282232d490c4095840a02542479081004a06ac9a081a5014e1e4c21a80bd07a224044a841a5840a0254012848f035620940538793043e10d43f581a4814f1dbc05341ab891e009428487530f6210d40a78bb307a1025e32c923d034e17cc21a892d07a218cc2734095891e205401286a50412213424785f3012e188c313862928222da4496821f0872025204bc6a50bc2123c84085f3004a390404b86350c7606c40d5859b0ca2503ca3983a30ea5025e72086a50bc2123c84085f3004a392480d8bc1030e43840b083d50c661fac4b788eb02d61e4c04b87b4841317848408815034e196467885df0f3e2eb49a780290ca2053c0618752840b12fc10240a78ffa029a102c20504120a72102c8150d6208dc102833d07d210041a18e5c841312fc40a8208853b009432c894901de205491e81a703ca123c01282470a1210d43b087b1223e0f443cb8cc324450a6e1e9921884131a9424790810be600940d38659175a472c9a78e490412278c98490a68413123c0d38e49247a07948408025244a4f9c5a086330fd60f448fb88eb052e110c220820884cb12fc49681350ae5087e25f892d0f25081651985cb1549065631a83a282ff4794434410ba2f6042c33c867b029218540c68a511f6a05848584149a81e0e6498e929f0889042e8bd8684812f10d461a83d0812b15a43a940939572172c51a407d817a47da033c64d0c9228fa017c8e312550096057883f004a2b6c012802f107e20f4591402f805e1124012883f043e10ac57c402f805e019c012883f00fa042c523407d80ce009441f814915d5019e41f802500ce087c54f848d00f9019e0338025107e291a033c449012600bc4378169004a20fc3018393173a4152012c83d00ce2b7434b8067005e12f43fe8025159a1124567851504520b148478097032a120c14e402580ce009451b864d012600bc53b8a8f0452040456b8449159e11fc84485af0b5611ea033c025005e20f4224809515f6019c102817f045204048478b1d032a1e6c4b28b1682ff20f40bf4205889220f404a802509bd02560178449012612f4102855f0452099416280e3012a098c4ee4265804a11242db864b08d64a8c1fc8a3a840b112401287cb0d2e1234102829a804b00bc1178093013a2a1c41e8265172600942e7886f02d211245678ad315ba263c56a829d245a1194242809113ea2a3a14ecad315aa192c3fe93dc84cb00bc41e8449012608bc25e809d004a173c543826515f62c4458b89b90c961a549fa85b501224f3c1488aa084cb00bc049886f02d21ff413290550cb21f3c0484265805e20f4049822f013a2a1c0128449107e186c13285b7005e20f4049822f097a02742e7886f02d20eac52c8291012109963fe869704ca0a7496c83e30b210a765718ae50c964f7214dca3b23d2424a148c1a32471024e41f8093107a2c8c55a8adb07ee087c951848308922be210fc02f0ca6193c5238025161d052641e821f164503567848f4905220a6c14e8edf1a362fb47c74093805e12f40a48b65089220f404984ef08c603541ae834e88c717fc554434f88d6124a0a4c83d012611241a784de812700bc25e822f089205240d380930cb244243cf817b096e2dca049c02f02921124012883d0122118c25b809288c713b41ae852c8127069c017822f097a039c0ce8a5f0126022c81d84eb16e6007ca1b435d890603520a4c449005e009411784bd0292196423192b106ba1282231c02f107a0094231898f131a2b345528acf13ea0fac2f144638cb200bc012822f107a12f430d85410d5e04040d192171a4e118a2a0c0db0c8e150406a4149889216dc017883d004a08bc25e809109da039c29c819d14be052406d809320762d3448b45b78906122456f435d8202068c1ae9217210a118a1d5caa107562a3a276c52d09da2b74569908b15a913b632084ed0f9a2c4468b8b168b5b12342418a928b53) (ReplayFast.packedGroup 6 0x23bc6d44109936204240fe899b1b4626e2084c9b1040601e404881091325080e0fe89b8837f00940c884cb0992167c0df41fd907a07f441d89b083fb00540138023003a2354349864b13363edc71e8909132e23f4879844f131d071e2ad8b12838b146470783811ea907060128077097e14220dfc02500ee005436c840f015e09d20dbc5c70af906d675a8ec1070237920d8c49b0736397a0d5c307230d067e2a1875f0af5065e2468477167d03f632584671d420d3445c88c11162427c07e86b680f7193403d85bb19b6242447e88d710e606dc3fb419587f21f2c4a141938c964bc208ac80503e612149f7895312aa43ac7f488fd0f0e49e4878410591e2252c86940fb900a2e6a065c485072243ea03bc077157e11dc0654077819601dc07d8a8d0452428c24480ca81f71234065c0cb107e2b2441e80fa819701dc55f81051592398406586450d3617a408a91f323b60ffc1fe8ab9146a2a8c32e82310825045603b81051592032c7308abf217a28d41ff91f2820b2afc89e83f3032d03f63328663085103ee7858aca817f1a5c9f44077940a067c56480bf157601e455f80770476041456389731f6d02fe03b819f1592192c50280bf151a08ec84b8115120a51ac5bd40bf833e2b2403b8105158e3edc48788c3140a1e1407e4077833e2b2432580fb0b0e28140ca8ac30d2a16e49918905121241ec47e887303562afc03c8abb22b24a6c55e8a8d18fe430451a8193217602fc7de871509e61bd403b8489263647320d5c19f159228140ca8ac30b72192c9918905232e2af40d5945d151906ae0cf8ac9140a41d45258aba832b06542518407140a067c56481ab1582336c48285bb01f61aa43c68d250c020134525919728ba491455d8abd224e2a320d5c19f094603ec42086a90f1a0c2a0cac19f159203ec55f8079157606ac56081c70b86417456587a30f4e0904244819522b647cc51a83eb1c722a8a0d5c19f15922afc50285bb16f62afc03c8abb0c964c3c48488fd16b2065a0cfcb2f1cc2032c322869b23b6065e0578ab8826347e473440fd957e0894082813081f72b1450280fb0f3603f456485b321a2120207eca05032e28d43cd80fb1cc21ff407e85b114c2089c1198a8d157e11e45338fcf040d03f673087fd140a065c51a819f14c2089c54680fd0c3a147a0cfca050f3603ec4fc419781f61e6c0d58ac9032e2a340cf89f914c208b455f8bc308ee0ffc41a41ab8b66193486890c6833f198c3fe8e61072a2b220cbc79b0406065c564851f0ffa39820c1c07b19b616ec1794105815e2b243258a051572060c56186b9121223f44398105044a01e451a8abb038205dc85d924302d22b2c88a8ac0820b2b24502818315861ae448788c3047e041455c8abf07e62aec5e184a683072ae45028ac90d4a060c55f823f13a2067ca268abc833f25e45028183157e0fcc4c4898b033e2aec89385df01ea4c845628bc30b660694258419f83f219643258a050d5e17cc0bb8acb101a31c41498b030a7a2b142d986bb120a242447088fd24861f1430984e9214e073c0e6856115823584398811b22d5060e1128079146a2aec85d87371581032e56380cb0306067c1158a04833f34a42f480cb1409060e0c18c69165d060e5468b2f158e032c5028231146a2b1c730920f284a25543e288730a924042065c0cb151a067c597822714c2193c281869f0346472c730865516f22b0c592869d0306476c55c419f946a398441f8abf07fe45a2065cb2f01963db455e40cb9cc2483c4aa887312b221fc0d5847912b6230ca378aa312ae239482282010362064c0cf81191cc2205432a869f0d5617cc4c480cb13162ae455d8361030631e447f835f063e09645e78ac108ea07f44b793b3158906c67e88e60835711e40cb93b52201069645c88c111c2427c937419581222afa0c4d07506e105fe3f586df07b20f5c216941e825f19642f981a70fd61b8c37086d3026e3f64353812f081610341d3817f233218f427f88270c2615d40bd902f0052151437186e10d4e17cc410882901761a3c80e80c7062210120bfc8271fb21a9c097840d074e102c09b8613108a05ec0e988290e360ec40bf8c1118262ee4614832f0e0629b20c0c30324ed05fe37186e10e660a0c1e283bf005206040bf9363064105fe340867f06221114202412f8fd61b8c3708137034e19647ec86a70be604bc1e3873305060a0439686af074e311c413861302f600a4414817f030302f405c833282ff05fc0c08451093a2dca0c0c405125e2a8a0bfc02508ae2a8a097c7eb034e0f6436f8fd907ae10b4a0f812e8293052408e81251b2105266e3812b1a6504de0c0812f904e184a085c48d1529041603c8405015e2ae403c8abf1586041454688f712ea2812082c079157e03de0c48b54812f134c6ec4079907a01e204ac37f1c5901e603c8025089901e641e809300f22e8c2778079091e024c205822f02b6111c84080950c224154437809115ba50442df89b916220d8c1d793f517822c5a04ac079088e024c04b809115ba025455b4097804a2b2c205822f088e2eb424781ab034e17cc32c809716fa2d143c981370f46139c19840efa6560a6a03cc0af107a01e204ac3f7223501e603c8095097e024c07740958126285c25f809318fe2a849488b111b82336a03cc09315ba285c0128acb156e)) (q (ReplayFast.packedGroup 6 0x68600a8a52833b005452b4195802a1d220b3c01502cd061600a874682ef00549c4415b802a25420a5c01518b9050e00a91fc820b00549a240eb802a42d206dc01522f902fe00a8936815700543774029802a00a204cc0ab107e2c8c41f801b148e2b6c2448098815720fc00d8a4715b600540558203107e1f2c7e68aeb126a419440c876f0bc202fc54f82290296423c0728c14817f123404c40ab907e2c8a049c093004e009405780ab09221132055c015003601e405f8203045202ac8be80db15ba137c5248b1d24f6430497780910c5203d435284e31fa61224330835b1621036e00d8079017e036c0bb8a3681b71ff411492e9004a006c03c80bf07da11348038943218202443e28629177d02fe51c8aed0b962b32049c01b012601e42d240938126453c25d80791521024e00d807909f5009e58b8027107e2c52013c0270ffa06540578ad4804f290400dc01b107e024c04e85cf015e009c03c8ada8127006c04991eb044e18440488079172a056c4378169161e2c8c08288fa8127006c1ba80ea81173d5428e837b1c1d006e00d883f011602440c280af156a024c6338aa507c62a9a045c08b015e07f2045c015045e02fc04584bd171d022e00a80bf0d4a25e432c85e1107e20f400d822f033a053c04581430822102c0e990ab145651cc0ac80db203a4dec0c884b30889050e11780bf033a022c2f0814f12f2009403b81430ea6005406181a10321061641e801b156d02fe05f883f003608bc012877d012202bc2964143845e00940578bac817f20fc41e801b017e10441ee802500ee2adc55a8aaf154a1a5c3b8864b030902fe00a883f107a006c1178025130a1df455b8ab5155e0a445568079151616d43248aa7091602fa084c0250a1201da077c0150865006e41e8025089a006c03c840b02b6069c41f883d051e08bc0128077088e123c5d68e4915b62c8c58782530e7e0fdc3e58ed908a63b7a00dc0af004a09941c8801b0172474468e84bd09a9006e00a80ef003a099425b802500ee006c147883d072208bc3be810906be0e4c401886506de131441282030286084c0ea901d0ea2111438486791eaa15d417941d5802a006c077801d04ca12dc1c8828f02120d7c3958025107a08bc3be880310ca0dbc39488250406084c0a8901d097a111461583610cf2075432c8bf68727318c3364109804a20940844391851e08bc2f0839302a22ef41c9826501de006c4868015040620f411784bd07222e3c3f04393851e006c0458265013e0424077835f07261d443848390872703bc00d808b04ca04241af883d24960e4600a8203107a08bc0128077097a1eb45c782f31ea90d7e25e891684cb03bc00d835e81df006c147822f004a03bc03b41438f66050c486401b802a080c41e828f045e009425e8bad00360d841c889170f6609940a781530186068487a4265802a2e3c1324391804a0a3c5dd43618fc2191c179828f26c2315c06a42f381221f34179435f804a01dc117875286bb061c0c5805125950d6e31c8629231d025e04b835b07061fc21adce83071238b21a7c34f12ce136a1a7cdd71bb20ddc6e84097812e377a1a1c3191ec90cf618c8f9286430c7c61d8ca106fe322218fc31f0b2a313218fc377070a3252187c4bf05cf0094173430b861636541bf8d8886170ddc1c28d8c860f31f48c08c0685e702bc04887c915b90b9e3a9807685cb21b42f68daf06ee0de41724295814a2fc202dc05b1e520ddc790405b870a0dfc78e403180620a5402d42e59bc60bbc69b42db8d320a7417882f706a10b165da8e5c853f0e04741429385260a741bc835b1be90a7636d8d6e85270b8c17882f706f235ea142c2850d310a0634c828306f20a0213dc27b05263d8c1c08f90853702bc173429384f60e1c1bc8f76850b0a0c1bd8f5d1b420bbc79b42839e7a362c1778f1e85030b8c6fd427b9c4a38341bd8e1484cb0c1440081e084b30e1c7aa424f870a0e2470a424d985e312c1788c328483310c622868e844f0094113423d9862395c5e8423785f20bfc7ae837f1e7908ce1198b9906fe0bec6bd42339b420bec6c3401d804a007403b4231864622243d7855d1b2a0dfc6af422d9d923bb41bd8ed6844f115c03b42258ce221b210fcef105fa359a103c78f00ed080e10181fd1331080e101898d040e082634b864b23b5081e4da8207131a080c4c083f3049a093ca268995101a07e422284652279081e4c680f7040508161f993a48407002c4d641fd897e009403b824d04921e4c25e824904961eb4168829f1309070e306857c837f114403b41b7861a1a2c33d917b176d064600a824d24fd042612580270509006e00d808b002e0782075c415013a1a1c013c22f004a1054437809d002e009c8aa93ed1715005e00a801704f5009e16a8b8d059d008e8ac895321d611fc0128077069a0b6a00ec4570899005601180af104e007401186a7098e005401385f10e3d008e0de8023001626c2011c9b900f2009437386d91326008c075879713461a5c325802500ee06440df85a70b9a175435a899f12c2241c85d88db047a25aa075c01d0322131c2658108804700740c880150992008c9a080eb269e070c4b58a771305042635281b6803b04240c8801d0ba20c3a00ec1090b8a1b640c885d10b3a1e643d384f5040600540138023003a267c4d188d523ce) (q (ReplayFast.packedGroup 6 0xaf67048deb06fe3872138c2711dda3b241c08dec84e309c47ba837d1c4504767318d51023a36b2141cf971dc20dfc7b4427186fe0e2470542418d1e0904648837f196108d651385b90469099e580806515350986057822988561b540c042199d4a37841c08e9c83e333146734133870e2f4a032c06501ef513400e406581ee08a410c800b02662ad4206801d07e607c48958b23037e0cdc6378a1500ca451c04e8b1f0e72116416b41338676007410c800b07e608a46378911142a451c58d87390e7e125c58740f78266007400580f715d508ae657801c83e308640f84229a0d6002c523821981ee00720f6c3410039059e3af871107a504ce00e83df27810076057801d00162b6a00ec22b04c2009422b801d0036086200ec2610452007403c802508ae02bc101826715ba04cc503869724ea431468a861915b207b42dc8ad702ce2b52133c079015e2b32130c01d00f2009422b80af18fe2b7456692f7146d007600e822b845602bc568422b815e098456e822b2259098611580af22062b3c124c1bf08ee239a115c0af0456281c13380af0456281c44f8acf037e0ecc56e422b87fa02bc55283ff146e454411583dd0946080c47b8223255212bc1d5801515a605a456c922d08f62b52115c3fd07fe02bc8a88a37154a11dc1158a07095a0cdc05782291e162b74251800b037e2b3c83e9197123a1a542d380f515aa039c1c9422b815e128c005811904764a445698ab119b508a60578a8e8433002c42080af001601e42d441fd8a0e2d7408d8d8283c707f4134802883373d3477f83271e3106161b283a282e32c64521817315ad050e3638f5d05ee361a077cf0f05060bdc6bd40638dba150c0a14027804e018c0778471045605c2077c0630892066c03180270bc20ee4073814d08e2088c1158261057a0b1c0508301037e00940778a3d15a20fe418e40ef81de2b6c5698ad726aa2b3a077c3f3063902265708a3d15a20f84577406380c602bc21940638bc2018c3c6802701de1aa4692857b0a8602bc13a86d30e1a1e845444063804e178412483af045226f40a7815100c6178401380ef0492022410c83f5030a2172031c06305e502262f0814f01be0222077c04b008a0532044c9bd0111009e07786a90d4215340134171804a2102077c0ef02e211240cdc0af203105c60778171002206140fa85f9020e178435783f504e2067c369870d03350616389827107a905c62f0824902060bcc07f802900a60114264857e81df03fc08185e10492131c0b8802900a603ba0b8c249098e17840c287b50e8a1c3405784cb0a8602ac345868905960b240b880ff0206004413a8449091640ec111821503c6009434487d3037e0cd4064845f096b11bc20acf231efe0c647a04185815e06120cec7a10e8a4e2a0c2c5e109821e64263810701fe040c07a8249096a009413181fd0052134c3a287330e5e1054974808d0456088c16a884107ba106c1ed819d08de136c5688b05147a135493d818514b9136e2378b2d095510560738025098e132c29e810701ea1784232821500162a0c20a8841037e135426d8b0f1e062c6a26dc4db0cc22bc47e58a3e89b72bd47e58a4289ab2c1457e86611601134e2f084c1020e1e820f1c02508060c040f144b5820e1784219857f096a10aa265c5e1037210cc2bd44c181fe040c3b287630981131e1ea878d0bc202bc1868411008a054c11584c6804f009c42044c982a608ac114878d108113063578e27049200a417984c0898f08a442044c180a615f225dc6f70a1e1c7428244b38dee144c1b44393829e4ee40a642eb85d60e4a14dc2eb053512c61758b9e836f0bac0db40e985d64cf203bc0e900ed06e60dc8076804b009403b40a785d6029a254c2eb0ef5129e17588a689430bac88b449385d62e2a22cc2eb08b1123617591f688e311c403b448b950e01da243c2eb0f051216175852689030bac457447f85d61f7223dc53900ed0d56175835488f30bac99d447585d61542235c2eb0a61119e175928085c30bac17043a385d60e8a1dcc3b900ed118e17585ea88bb0bac465445185d64af2227c2eb21911136175907e8893297c03b444785d64c72221c2eb19711106175845c88730bac333443385d645ea215c2eb24c906760ce807688530bac45544158e9a01da209d43700ed104617593fc82ef05dc03b440b85d6477a204c2eb2489101e1758ca8880b0bac857440185d634721fac2eb20410fb6175901e87d70bac7eb43e985d63ed2131c26300ed09d6175827486130c2403b4303860601da180c30100ed0b7e16f807681c3038403b426184c201da137c2eb04dd09c6175827084db0bac13643d58f2201da1e9c2eb0f2d03c617580f086230c4403b43c785d611321d7c2eb080d0eae175840481bb037403b40e381c601da1cac79500ed039e0738076872747dc1b985bf0d4a02ea148c54d004d08de57c834d15d504ee09d8ada80fb009403e8076846704d471a405b80b63aa4759837b1d5507ce1bd8e36819707cc0654099897e1e4a049c2370465009e0138093015e026200ac0150521056600a815881d300540744391802a121a1b0c0150951021600a808486bf00542e4435b802a1f521a9c01514e10bce00a8650811b00540464265802a27d2129c015113908be00a83528427005453941fd802a46fa0eac0150a19) (ReplayFast.packedGroup 6 0x20f4103801d078e4c9c00d8405097a03ac21a80f317f504161d0801c81d702bc186809881cb1c3c98487bb0ad212c204cc025097e1d4c04c801b01ca12f425f801d015e00945a288ad012e01240c38161012a0dec00b409981ca026425e84bf003a02bc012830f264e118c2bc8577012e12349948575031903960128227078e026425e87b1097e12dc00e80af0e1e4c2c02387e1249604140e680eb088a1a2c0fd80e50502070c17242818d0211e41a740e5804a006c3a9834f01ca061a04cc099004909a615a8e43064e1e92039c6250c5201ca105c26d04de004428d4041808201240f04021820e08847e181f70041021652d85f30cae4fe410587e9010a06545ed425b89ae429c48a860f0fa6150c055413da24e04f483a424b961e2c7c5408b2280c71b54031417f815e05fa087c01f021d042e23b810a845b006c239422598fe0d8210fc4bd1cb900ce01984b2840b11b41024015844600520d6c1ad04d103ae10180ea80d7092c03541fd85360c020f5c40f06210736220820682932e5c00e41318d5a0d4a094c01b139d004e0078013002204c2092cb190b622c3208fc1491afa36f408f8f42823b04740928d2f0256369a092c125167904861578e631b5a048466c4123824607ac09481fd198106660388a308247048c16541859b1e344c7bd8e331ef1059e1ca857e80d702e40358028825304a428381ea81bf059c06f83dd015e11ac2238407104e0e643f0940f075e0f1c0c2844112f20a840cc848f2821066600e83e307f228e20c2c3dd001e00743bb828082cf06140b387170ede037c203801d015e11ac14982270731059e4138447001e02bca07877681bf061425e8185097e02bc23580df02cd061641383ae82cf0b1473f413f97be15ac64e40df905a037c00584bf108104a62838c8e820b20b422080af0d4a1f8206fc82d08860a3c223802b015e10cc23587df09620ebc2a687a30f6212f45ec8e7b1cf23a0425d8e7c81070bc410f831b1ae5020623b8a9480af0b1c242403f89020d5201bc2eb264d005e00183dd17f60dd401b801700ae00fc0a08e2a80af020c02b8375002e00dc001800b07ba2fec18f822510e202042178e2b089a0a9c2c9408194f202040cc405787ba000c00b805717f502061f691c680af0734715402d86ea293a00bc3dd0006005c1168ce7006e3b445fd831f06ea0c8c01680570e4a0204707830501060ebc1d586a9101a10bc059c43b0309020e00184bf1c55020604180810809020e158854d0aee3b1c38080330a221344468885b016636c422e8e2a80c3134c182405787ba0894438844d029900b61ee8003002e08b46738323025a0ac401b8ed117f60c7c1ba803f092e08944388a79005a015c76392b90c1220a40b340578aaa04a416b8a1a805b29e4016812d0a9a1e341e3843d0aca3b1c380851109a2120c468858710b6020c8e08057058236c201fc48d264e16fc0c680bd214e13a41f38e0e802f000c1ee8375063e2fec01b80170f6221c200bc203007e051400b8061060a1014707808180361182030c0df0ade158c2b882f31c1e057c1f5868e807f123499385bf031a15b4274403787ba00dc24b800307ba0c0c02d832306263a7418b83151b6238ac61c8ec4806f000c1038ecd004a3b4400583dd17f60c8c01b8ecf0fde3b2c1f9803f10a622640308119024e38ac2458ce6807f1d5476886fb17f61dd401f854d0aae3b1c5bb822c80c30d241478299064a3a745d78db0806f000c76887a70fde3b2a001c3dd0006125c0d582071c8e0ddc1c28bfb1e7e00dc37f8025054a3fd4445902b00c2041404087671b89041600581271cea122c68840818dfe0a947fa888b205600dc012800b10c2129406b8e751ede155c0408f7480c31bfc1528ff5111640ac01b811901ae1d9c73a85571b8a04fc7ba400383560ddc1c283dd17f60c0c191805b0006018418b8dc5027239d2030ca6b062e3712001c1ab040e391c1ee830300b60c8c152872517f61bfc0128377070a0c7c1ba82030a9a000c20188150d5221244918887062e096c9ae8dc51ee634440308567020a2084347400387ba15341038e470606016c3ab8323054a1bfc210877505ba248c001888713c906ae1bb838507ba0c7c17c872506460bec1768f771e4206ac269ca791a0e10f42b444818d4e120217cc377070a0f7417c8f3e8997132c1c28377192d132e627837b186d125e18584968993328c1bf8c3c85f30be418544c782820c42260cc11183a0ddc60d44ad9e6635d42ad8f2c856719642ba902f21510ab60d78c5e85533b8c15482b3055a3ae2154ced305523d02251c3c90a2d125e6ae837b1ac9122e0e6823e890715542de4471835e12541ed445783a6073c0a943fd804a100a103c025040e06f201cc50f0dee00e21fac8371cbd07f6092811f1975048e09181fc85972d740968c84832f120c0cb41b5836a0b2c6ff837f1c090b2e1be8884857b0b2c15e4189815e14ec974818906dd0e861d08be51bbd0f86545806515550f7e6748cc90712346a1eac0a50641025674180951cd90ee63df941e876702bc21b816506d50e4e0058334870710b424d4341868237b477683871dad0d061a08e23070a384a1a0c38307123e2a19dc39b09363e5c70d83891dc10cd60e78238863b3dac1bf8f9a85970b2c77483811d890b2e1c4837d1edd))))) (q (q (q (ReplayFast.packedGroup 6 0x329c57c428d80ca002c5868b1f153a09542dd88f7142505ce03f801d03420fcc0328117007e1c2c38487070e1a1b5c36a80af0406002c39c816910820654415857502e60a2c47b81bf16660c3a145c01d07e6002c12a914103da24cc9648af884ab0a2c8c28af683db450487b878682e700740058a9f0a522a7209ec01d001608e404b407f803a06841f98117007e1c2c38487070e1a1bc436b86d5015e080c3d987a7032a1d2c0de81ed03160d0403f87cd02e63e4476f8f491f0a3e4c1718a330aa609541a38c0313fa29040738d9480ff02bc0c5801d07e601940058b0d1566291454e807f22060f7c09e8af683db02bc38f92cb0376189c3148299015e507c5b5892d03d5068638587090dae1b540578203003a002c39c8b050c9607b451e83f9032a1d2c0de8afd155620ac03f87f924f624ec49e8a5d200a427c965913b007a189458081a115fd07b60058b050e161c2400e874b037a2aac41583f70aea446c52e4117807e1c2c36b86d5015e080c00e800b0e7212f414682ef081a06540de81ed15562bf458281170f9a345c2d78aff1a4a2c020f6c3dd081a00740059141126624f449f907b213e230c7db8ab5194e2be40f681be85df12f405782ee851b12f41ee870b0e121b5c36a80af0406002c39c828d032a1d2c0de841f105615d45d887f8851b12f4057893d213e0a34177c74b083d0b9e21a8b6b03d50a3625e803f0e161c2436b86d5015e080c0ca81bd105615d4145c00b161a297458f803d00ca336c5898a9d142623dc1d58448807f02bc01f84bd0e961062079c025097e03ca143c4c9191509e6057845f013a15d4167817d8fa20a3201fc01d0e1a1c2405786d705de3ecc191870b0e0e1bc436a86d304061e9c0ca874b05f20a4c13c801902aa0a2c668803f05ce02a40be8287155651345544287801602a40be8ab5037e0a1a173c01d0526057c008800b020e2102143c4f10039041e224801d015e20ac41081bf04861abc116818b0776428408386251225090e24d839b138d00fe121801d06460ebc1d5851d007e1ebc1718421085e0bec3db89c71daa3b741da84c30e461d541ac42798daa02bc36b8fb305f200741738279075e08c44158a1f0aea4ca213cc01d052602bc36b8fb30da6080c18a8a1f265219640a5828704f10c560058841015e20ac0df83150aea0c6a18ac0af031a104a173c01d0da61b5405786d71f660be4149800b061e0c54420882b037e0c7c2ba82e6863f02bc18dc5bf08250c5600e8293061e0c8c0578a1f26520c0c274805b0cb629ac145838e861f08c428e8725017a30b217cc01d015e009411882f9143e4ca4185c01b09d24c9a17cc025003e1ddc04c42ef8e121c1c38686d7015e00745fd836d086a1d2c04c801d17f610d400582930a3a0bb60df884084f333441f082ed04f22b82176c0650a7d0bae0058ab51556420c55942e7847e0252172c3dd13b60e1c1bd8e0a83cf079ca2c8c5e85c73b7c17d8f9083870e141bd81c285bb0b741c383791e7d0b76702837b1bfd0b2e0a1838705830b8c6fa429d8d320a141a882f10d960a7215ac2b51b1a0de46ca42b5870e0e046c4424f9eba380c1c08f3c8107037c00e824f01060b8c1788855085a0c546cb42af8592113a153c3bf0576082a041c0df049e02bc00e8d770d8e34e41c083871ade1a6421682a704160efc04142a78576020a127c01d05de0bf41ba8f37054e37ec2198f2f0e02114423a8f35273e10cc7978057049e3402153c37508663cbc380838707023c9c78f80571a02093c227820b1e6a0ec41df928f1dea231c39082a3111e4dda127c28f05920aec79a8ef501a3144c39080d10e8108ce011800b024a082484184fd1635030e09a801d015e08cc14b8389006e376a05cc0c3017207aa063c0c720190876038801d00162a7c54e8e3b152100fe406801d015e327c64e8edb104e20ac7c8824f06fe3d8c21a8161086e087421c803f265213a450f40b3885e10d405940b19dce3e646cc8d2101623732150c3c707f90a6e31386370a664632104c20914190a4e1f983f707c62d5a104cb430b7625f207dc00b264e0ebc1d5823b094e31c2068c5131232246c46488590d9a034461140238526008c07d820900f2002c11f907504930a84500420981f627f4104801d0046112c14985cb142d08265048a0d052603ec1f289fc81f703ec0118293015e28342258c7f00f2285c5008a090ffa41dc4a990651ca224aa07dc293003a03ec1048a1681f70a4c124802394160a6c00e8a09004603ec506429b8536282a152d2db21e50a6e14d801d289a2832150c06514190a6e03c829380162852140c01d0bee17e4315862d0c5e18841238455085a0dbc1df800517c60c9c5ea413f827e0a4c1408bcd070e2fa214cd38d07ad0a4e09f8c0d070e32ca140c76f05fa04fc6038387190d091e5e68be907022f720fdcc0d19660e0464941f3805a107c6048ca107023222022c4bf0089073652385ab148506ae24b830b1abd011601280450ec220f41e987130e1e06aa0e1cec3186e005a0d5c025003a0f1c25e843501e7025426081ab03e6005a075c0eb161216ec50840eb8b7216d45074045808a03ac1734045815e03ac0128411008a03cc123815308fe17545e540f3907a0094057841100221c4c25883d3078e1d7424881f920ea20e2075c0af061a) (ReplayFast.packedGroup 6 0xc8c4bf8139059e04ac0f483170632372a095c01d00fe0c845fd81a903a2088c0c284d9079e065c18c8be0821f057c9944031803a08d4413800f005a20a4045402d803a003c11a882700fe0c84410882b017a00b405983aa805b00740078235104e208441580bd007e02bc10181bf0f66090c3e1802d006202ac0959411035500c600e872d07a206aa016c2430f8606fc00e8bfb015e080c24c827d01561cb40bf810f282e00c4016821084fb007403f832104f9090e00e81bf00fe0c84057820304861264129827d8ed61274347820f0129090e31381bf003a02bc101812b04a606ae0798469138d04ae00e8323060606ac03f832117f602bc101876b05be1a3c0af826b04ae052c011846f02560a0a11ac0bd037908c67258e5d06323a0210bc65f0cae062a08bc1170a390846057835d0279081e0b180af0076317c0d3835c83ff03240f5406d842e01b40d041d5803a002c11f8096830b01fc9be849b030906a60578203003a1c940ea418584860e6c0e1801706ee3ba20aec01d001608ec6148c11070a30720a9c01d093a065c6208c99070a32b2091c01d015e0f5201dc01d17f602bc62f82ad034e04f2018c1a319c900b60d481a304ad00561ef8df31bd200c470a400f846202f400582ed015e2fb400a803f203208c401d87b305360c245ec802d23ba00443e0804f001e0a8413980a506e220ac0d386e510ca25dc32f918b0a66152c318868f03fe42741068122805b02bc00a80bd083e00b401d91dd001a4064118830917da00fc00587b3053605340a9800904720844420938d037e0f64139402d802a08c418080bd001608fc00e80af083e00b47258bc51cb9036611f80090299005600580bd0e9e0364118826305920afc01d8309040e0c040578bed003a2104413882b037e1ecc3d3815d002a06140f481ef047e053400484b483df054c14341e987e60fe451e4185a8b207842578585042a048e0918022802b06bc057820302c229440c7895d002a15d432c802304fa07a4321812282bb002c05e8231108206fc3a780d905920afc01d80af02ba05841dc8a51034e24e20aec00b017a08c442081bf1056209c3a780d905920afc0c2815d215106161188309001602f43d980af17da06141648841037e1d3c81d8bd9001608e40a9801d082e0ca415583f3046a2bfa0c2c00b017a02bc5f682c9046221040df874f01b20afca2c815d893a161206cc03b07660b241188309060202bc5f680bd00162104413882b104206fc3d987a7072e0db41b586e5003e036490d81e70cb20784748903b17b2152c2d1815d09360e6c11d801d01e609647088f811ef217f452e415d803a08b410a846901e6061206cc1bf051500ee05e800b108208c40df8821104e02bc01d804f23ba0afc01f81ef040e0c0405e820301b229440c5815d0f4e1d3c145941707ae0e94129428b815e117c234849908290a1e1948022846f469c8b240f387e60f8c57040d9807e02f405782310602081c01d81ef009e477415f8827104206fc3d987a70e9e036400e800b0e7211a40798b0515de2b84325880507c6457a079c0bd007e02bc1188301040e00ec0f7804f23ba0afc4138821037e1ecc3d3874f01b211a40b48251003a002c39c83f3095622ec45e88a511fa0e2c3fc864b046d03660b480af0406007439c81a7282e0f5c1ad8253074a38c4466828b010f29743e68086807702f40de8827017a03cc05782c9083e00ec09b83dd003a002c06c827594ba446c58240d9817a03cc05782c9083e00ec09b8231037e406418487b307ba2fb406c82590046440c57b8aa9068e360212cc06502a6088c8818a9281b31ce407983dd015e0b2480c8231061202f420f8bd9037e00ec09b80cf102a1ecc015820706022fb406c801d0016440c57b8af90f9a1a4c710855524ad03663d980d9016a0962067caf3162611b440280ce84b3155c25640d981b2218c42987390f661e9c364855b0aae3d4c79683191f410366128873901a603642ad85570f663d4c0938cea81e70a3400e8231040e09d4150882704f60c043678757061203cc40a80af007e1e9c15782bf0e5a40643a883f30a060a1c15b82591f090abe00e83f3003a0a1c12c8f0906563e4a14cca95164e2972146c01d04620c0413a82a1104e1b3c103827b061203cc40a87b30f4e0a3416e82e507ee04ac2ab834912421b22146c01d050e096419e8f4884b30e0412c428786863ce213ac231017a002c17642599c020c6470b4231817a00fc00e80af055e0ebc1d5847504ea10ac06f8829001e0604684821f84f603cc17e82dd07f5060606f8181003902f601f801d015e009425e822705421eb405e843502d611d421580df03031a6404182ca82d7089c15084350131045e12c8518817b1eb401280bd08a6037c37281170302026208bc02501be070205ec7ad097a12fc012803f003a02bc05e8475085609ec07982fd05ba087a079c2b5134902f600e84bd01e501fe2658286807f0074057870d0e0e1c2401f811700fe009411384b70542026421a8bfb046250441828725017a05ac616801b031506862cb8500812b02540e18e3706ee132c00b4173815e0b9ca0f407f82e601fc00e81a107e6045c01f870b0e121c1c38686d70daa02bc101800b0e721ecc0ca8341037a1c7c14687cd22823d241718933127a06fc83d909f1f6e)) (q (ReplayFast.packedGroup 6 0x189c018803702d2115c0e7821d259610e421d84310a6d00de00e849f057900c600e800b00620cd40da808100ca36e409c809310e208641da8ae0806301c423b8489167100a6057841b08320eac014849b073602bc20d801d005b0af40e789be8053080c1168223025206b40af81771505005e057841b0c6e18cc1ee801d0016005c0118469003e00a40e7827101d616ec2d987e7161500a600e8499137d007e57c8b0f100a17ba00bc1bf002e0e8c0f54017803a02bc0058037264e06d413887e704120d140114015817a002c41388408023005c00887bd08a5004605e800b1082005c00780bd015e0074414882b104200545a783b30022007c0b09017037e10d43d3851d03d60a4c22f8b91009202742ba8429087201ac199401f9052005c007801d003e06fc21a8116803f004400b8015001e02f439c83b3003a02bc00580f308d215641c1822d011212ac45e88fd27461fe43258a468023005c00a83b3015e2d3c410882b001e02f401f801d00b600a480b836b06da317c0ea861300221b7c3df802d09d61ecc1a0801f004603cc018812d07be076c04b40319d6e258c700401f8022007c00e863d06ae34942cb80ed004603cc08f402d83aa00b401d4029817a003c02d8821105200c400b4015904220a400b800f017a005402d8029006306fc21a801d015e045c01b81ea805300c43a78031001e048c05e83ab002a016c410882b1052005c0578203003a002c02a86e506ce1ecc031808f0052010411f813705d20c4403b8b91068203ac57c944d1609023e05d80c680b71abc0ae404180c602bc101804100b600a2031c0af04fe0b3c0478b5103a9016e00e80af001a04dc0f481d523c62dac0f74041875602bc031804103160752020c04100b5018e0578203031e00a45a381d480ab00c40078123017a0eac00a8017007e02bc00e941f06e20754309801f002205942758097104220ac414800f017a00fc057820327021a3c3d987450156067c3b580ed062100c600a882b1052005c00780bd007e0074057800b0f661e9c018816106ce07541a0861300aa1d448c680a90e561cb40f094050476119410a85a304120fcc1194055817a003c00b8829105600c40b081d502c6048c0578203001606540168a5b03ca00ec11d83cb08f900c609183ab015e0dc436f86e50f7e21940168207006200ec02a8fed270214842ba85bf1722016e174831080ab010c295854e80773fbc0f2852327020722018c0af00760752016c0af042e197c0ea4015905620a400b800f017a02bc101805b00c6027c1d581230f66005436f86e50f7e21941b3802d00621abc15685210076035429780dd01c6015206ec0af055a0eac101801d025603741c884a3020d0356357863d015a148c0bb8311029a01540c8403b842e095a018c0af027a085c108401580c6027c3d3800f024602f41d5805b104220ac00b803f003a02bca0f83710076007c0088165002a00c44c3861300ca1d44275872d0892056c1f08a9d0f9a03520adc6af02a61a3a00ac017013e02bc1b88165003e006400780630f660074a0f8341017a00ec3d381230756016c08c8821105620a440a803f0406002c39c813d0d5e056c34783a9271a11bc188855901ce0f2c0a987510a4202ac281871f14b600540b88175019e07342d5816d0495054e36e872b227e152a04fc05b1052005c007809e80c7016c4148017001e018c04fcb33037d018e02d8821105620a400b800f017a02bc101801d0756048ca0c8063013e04f401d86af02a6056c0bb8213018f031c188415b8d5e007c0b283a90622131c3934153859e0f24083c46f0ab1018e05e800f00b620a400b87b30756027416783c9015e00740a98559095e065a02dc82b1052005c00780bd007e02bc101801d0e72016c3a787b30e8a506408383ab0246054c0ad809d0c26249c90d862302e60dc4055816500c647b41f9808682e75064372836702ee04aa0adc1e90039054ea0c820302c2507c04f81770dca0274095cb350621041e0578203003a06fc21a89f106c6045c0f5817317220bcc159409f96d6507c0c6940b0621016e05e801d015e0fcc5278031904220ac4148017001e02f401f80af040600743d987a7006206fc21a843713e2045c0f58373172215d40978439015619f43b64031815e080c00e8739075600b44328751231a0dc4396812f002250142758449093a08bc043402d82460eac0d380af130e085c87c92a9013e0ee48c5802d062205344288c9b07b100b605781a7130e0ee40b092a90756080c5c8817702a612e200bc00f017a00fc0578203003a002c11a8829104e20ac410832100fe00b401881bf064607ac39280bb0f661e9c083817f01ce04ac0ad937f11f2016c0e1801707e6293c1bb809f1dda33bc1588b5e80b70074191805b030a007424e8197138d0616057801d17f64aa40dd938d06263342095c12b003905fe00e8a030645056e129815b07ae1f0c39680aa820f08d43d38821003a003c413832100fe20ac016882903d602ec0188bfb017a00fc05782030e8a041c7d78e3101561f0c129801d037e04ae24c81aa820f1d143a782350f4e209c00e802d001e20a40f58725006206fc5fd8821105602f401f80af0406039c262812b01561f0c3138253259609e4994815f020d04ae0f5801d00b61b9447c809501ce0074190807f0176) (q (ReplayFast.packedGroup 6 0x306a038c4350f4901be11383ab001a0bfc1288829104e0522036c437075501ae035806d1eee0df4712406d87120dfc706406b9dde37bc1c08ecc80cf02bc0fc90e10aea0e72006c00d044e20a4410882b104e00740578e97184e309471a838906fe376c7398067052e02ec5c8803308020eac3028a1c80cf089c21a83aa806702bc5c8857516d50036414882b104e003c0578433001a3a5474780671cfe0b1c15d8e6719ba390c19c803280cf3a5c0578433003a0e1c1bd8ddb1ce6013c0b0882e80c715fc2cc87b480b734646968387199901360c684590b7d0036414800f009a003474a404d815e03a42428e671aa6049c66e400d809a02bc07484511052209c00e800d086a082c216805b077e09a202dc69900ab04cc74b400d9052209c00e80af090a11440108433007e144c13786f10da609b4015800d05120da4721404d844e0eaa01fcfa51c3e0e047b840219a5a33341c08d0e8033176400c401f803e282c00586a50cae19645788a3b15f242ec03d8adf07fe01e4577401f8d4a20f4577878d075601940dc80e71526009c0ff40198cae096c26b874309ed005e00e83f31555005681680d680233aec77582f11d5d003e05e8011002e005400783bd08b610b41d9822d0705003e00a87ad002e00441ee800f017a02bc39c8019054220ac410801f08360ecc1168020803f02bc05283ab003e00fc357808f01920a5417440419166109201fc2d907ba002c0168065153e2a4c3259160805b2bbc0658a94803f0efc1e083dd03d6007c010c197001600840328d431609008654f91ab1525007e1d580e301ce02bc101801d0016008406d846f098e088c09c8b6b017e31540398b25010e007c01880ce803300543d68017001e02f421a81eb003206f40df85370216449c09c907480331eb40078017086a005400880bd015e002c20d92a1108206fc0858536802b0154020802d0f5a1e9c3d98017002a004400780bd007e002c420882b104200640df8435086e27dc0f5840909524c9c026893104bd006635780af014a0ab400c805b10ca107c2fa81dd0311016e1df83b10756008c00582cd081a08fc542846f1d1238fc7178e8b19ae1bec13b4019815e0ab405286af0832106c1d9836d06d61d14605821b0f7e00640d081ca80ab005c00880bd077a10b424c40418f5a1ecc00b80150022003c05e80af008210641668383001608ec1248a851082208402a81bf086a0cbc0614055803a02bc80b81b107360cec0968cd68083002c05e823b005a1eb43d387b3002e0044007803f037a0f041df83bd105601043c981bf032e0fd2020c023001608ec057843507560294181833101720104356860100aa0b3459d85f480ab002c11d82ab073e03ac5f78a9e8083002c11d93690046099c15585b10b662c3a016c7ad0f4e005c008800f017a00fc057874f0e86107c20c81a70cbe06f41df83c310562084020918b005a002c11d8112805b02bc3a784190786107c0d3865f231602bc3a78419083e1abc1e1865f015a0ef4016868f086e07dc02a8111140611bc196405583ee02bc21b86e905d1010605782030bf217dc22a8ba8805b0ef41e1865f0d061a2c0568c0b01720442014cae115de4b6454a40178052005400780bd003a002c3d6801704760e840208841037e00b2020c5090f8e1232016c01d032e12744df40178f6600b401480150022003c00e8017039e07640da8271008204b4011404183e233146888389198d005e05e802d005202bc01186af0f5a1ecc00b80150022003c01f8203003a26841d081d3007610643a7874501561fb409080b9008200348e781d6808300740058841105620840118121022247b403689bf201e11a201dc40d140500b60148017002a004400780bd007e02bc101801d0016107c11f841b05860b341d081bb031a1ecc3d38745037a02ac4158821005a41d4011812108de04444df8547018100b6086833080531eb43d387b3002e005400883dd001e02f401f800b0e7221044158821005200b401d800b016d00ee00582390332042c11b402d807e02f40078011002a005c3d987a70f5a002c420882b104200a41ee80af04061ce401681bf0076074c22b81cf00920dcc46780f106be01040328267153e192c92a404180e22a5201dc1bf003a06d43098337006f00740058274805b02f401f800f0022005400b87b30f4e1eb4005884110562084014801d032e1274016402987ba02bc101801d00161ce4014874f083e106484e806f11ee05a401b8af9156a0fbc5824037803a07b4325894f15ed00a635783dd015e080c39c8029083e106c1618745015600dc0fc849508e218b41b24037801611bc6a1801e8063019c00e8b832646274c482928d147500a61ee80af0406088c11781a3210a00a43a8937f083223dc1d582e9062204bc39c800b015e11bc00f83ab0346088c84286af003a11ec0a98087019e2e0c138810f048100a611180af04061034166874515060544055810300520eac11681f502ed00a635780af040600740df92a1085e383c7aa8ba91c620e041aa8518802f0054008800f017a00fc0578203003a002c39c85f70dca1eb4420882b10421ecc3d387c30c4e18dc129841908360b0c166874f002e00a40df80312542089494e88a308ca10bc07a8f55006e1f3458f4037803a1f344094031837e005c057841b0c66) (ReplayFast.packedGroup 6 0x6bc1ed863703c606b407f80be801b05a4414801d104e09ec42a824f03b200840938023104e05a4414801d04f607641ee8223001a209c0b48613000a06fc113800b002601940198a9f0736420a006c01d104e20a40b4827b07ba02bc2069019007e209c0b48613000a06fc1138449006e019412c85e717e5001e41480050622089c413801d000e361478c8f5d048a02d41c38f47001a004401c83bd070500e64138829003a3d741c38f47000a06fc1138f4d07360efc0cd4011905200744138f5d070e3d1c0ec8d0b02d2184c0d98035001e3d6c00281bf044e02bc11180111e9a00e41df840d1dfe406415180cd00662aaa01cc005037e089c2344011877a1fd410a827302aa370c147811b00b231644af8846801b209c0b482271056002c11c823f009220a400e88271eba0e1c7a38227015e107c20e82bb077a066a003c829000a0c44113882b104e003c00e800b000e0034008823f047205a401c8049804e444a01cc119006a05a40ba83f31e4e3e447c680b501a6217c813802728563e0c01c928f1f12051c02d401182d200140df8827015e184c00890192076197c05181e68023209c0b48613001e00444ec804914ba089c4148827001e00743e68afd1e6e3eac7d2850f06323ea43d58fac8093209c0b486131052007401983f3233500ce00281bf003a513457b4011904e05a43098005037e20a4007801d0016004403283f300923e447c18f8d0bfa00e48cb8af68023089c4148827003a297455587cd07ee3e42006c829000a0c440038035069605a41288227104e007400583dd001a1c7c0088033009a29740258b04809b209c0b4871f003a002c032804900962acc54e83470446008a025cfb7120e22943e6838c80932ad454f834704462852019c82702d21c7c1ee8005037e089c00e800b081a004c01984690956420c45e858b15d500ce00e800b15d22c7c07e8af68027089c01b401182d220a40028311000e00d40068013015e089c20d8005037e02bc05283bd0021004e11380af083d00461138005001608e4357823f10520c44410882b001e0b1c008814d041a018a008c005037e089c41487ab08de3e7418c8f2a801b001411388291056209c007800b00a61c640008239047e009c5104001815e406415d82c7051e06cc309903b2856140c0008f371a023bd479a81270dea0da2000c54d016a00041898cf88003049c42b8000800f02bc00281bf1052209c00e8da11aee0e1c6c9800d04e60aec003400d905200744138da1070e364c1df8007862635aa002c06b001a089c41488211056209c00e80af0756001400381eb006600440e280490726073c22e8187224e116c7e14011904e20ac4108829044e01ac007800d000a001c0198f5503d60eac00e80af00da10b402685190712013c309804b003a0e240f580110bfa004c54e806514b9004e0ee83dd0016302c11180f5081203ec99380230026142c52e8b1f024a2c640d293bc809f01ac4138829000e02bc00681eb10562084113800500660eac0058239047e04e4039404d839e2daa019cf5503d6007408b808b0a3a01b401983850097093421c4007844e0eac035800d105220844158827003a02bc2198007009a013c033804b00ea01dc0e7806e80ef02bc1d5801d14a205842228a7500ad01d600e80af00160e4c11c806f88b2242c02bc06f0509012e057800709261b4c413882b0866089c1d5804f009a019c250800f1052003403580051042002c2468401006605140a0850b0af6111403a85350cfa0e4c11c82d508b207441e6817c800f02bc219800f104e20ac4148227001a01ac00288210016001c074842b00961b5403a823b047205140a0805710ee02ec24381b70a1620a4007819d0f6901d602586af0176121c013846680af089c413871f07ba02a2003c0af08660eac0438083030210b40a18057054e066c06286fb05ee3c547788f1719fa0a8c0684005875602bc002807704a2001c03a8083013e320203ac0af000e17dc31083ab003a002c074804b08ba01fc17881fb085a2d3c03a823b124e08e203fc04b08ba02bc07480070bee18841d5801d0016301c6438387070231dc63a80570a762d3c03a9459047101de002801d03d63d541b98519071231241788c3080d7089c4148827003a02bc03583ab086a01dc1b98007012608f203bc227001a01ac410882b104e02bc03b83ab086a007405986af072601fa035c0af00d60b84035807104a220a44158827003a0274055809f03f502ae057806b003a209c4148071013a087c219871f044e208441583dd01521abc05940a9803a002c01b8065153e446c54e409d815e08a4035c227105220844158827003a0eac21a81b500d60bec4418879016501ce893841a80df0b6c34c829d06f60bf40a1400d844e0eac04e806f001a20a4415882700e6027e34185f3003a02bc11e84330b06001c09f828105fa0c1c0e38c7c80e702740068829015e04d4039850900ef0fa403b4087803a020c0a180ef07020b02039c073086a20844158827003a021c059409d844e0eac4158821001a01bc09a809d181e3044059409d801a098409a408798362ffc1c08c28810339b414f8dd880ef01343bb4073826a0032038c43503f901be00682f5044e20a41d58071001a0bd441487a500de089c1d588211056209c128801d07420dcc0598c2906fe)))) (q (q (ReplayFast.packedGroup 6 0xf741e2800705d610341698037047e062c05087d9002a04640fd824700620032003c827000a06fc0008301024602bc05285f9044e003c00e828f121a164c0ec81f2800700140df8227000e0024001846f051e00140008301044e209c007801d015e0aa401a841e8007001c413882b104220a41138005037e000418081af002608340fb846f1f92000c75c8db3064a3b9a001c007000a20ac41081bf0002002400880af003a089c237882706021abc41481af00261a2c0fb82e9052a0af42c98fc9041a0c0c40a800f0016000c18e89c70df200d47f590e1023200ac02880b123621c744468853116e1e043a08f950a26347a009c6af003a02bc11080b908de0324174868f052a3234655837f187d004635785f903ea108a004c6af000a000418081bf105220844158827015e0024091895d011e07d41d440098012001c00281bf044e002c1ee8013047e10340088aaa8027001c0d7800500020c0411380af0406003c111841f011a0b4a004c007000a00041808227001e02bc147890d122e076420f4007835e1abc0028001060206fc11388211056209c4f0821b0d160074057846f05d20a544df4001803e089c0008ae1000a06fc1138aef00162c1400e846902f2432a000c0090052004c00f8005000206fc1138829104220ac4138006801300a400982230031001e00586af160a283400385750cb2288c010856d0ace493c4ac86a315f9001e0058b05003a29740038037001224a41fb80170b7605a4a2a8afc8053089c00f8005002600040df882b104e007401481a7152a06fc577800b160a02bc101829922ae24742f985750c26196434a8aff01ce038427080f904d604c2004c00b15de2c1452e86930011006600281bf044e007c5778013015e080c00080e301b6201423280e715fe002c582822f1fb62c02009c01f044e002c582801f044e28f41138005037e007c0008829001e002c3268aef100a004c11f814501ce2bfc34a86b700662412009c00500020c2400f8227037e004c5778805015e080c00c80e301ce036c57f84651fb6040458040198002007c1138005061200740098a0d0d5e208441580af040607a401b807b15fa195c00c8a22802700140df822715de209c00e800b04722a540098b490c3d00e600e83f10b11009e01383ad0039007e00f8026806b073c1e283bf0579009e00281bf002b002c07b8af8800300140df8227105220ac0578203003a002c188800100ca009c57c8a9f08da00d41f9820521f6255447e90f1163e0e9c19f8015004500d6002800b037e2be4402846d19f6291a013c001003f00741f988d2802b1964132822325761262000c001105200141888015000a06fc1138aef04a220140058b05105220ac413800f003a007c0138a5d0f0e3f8c47685a7006741ec45a402780162c1432581bf15de02bc101801d0c260e9c206802112ae2564472909f006616b454a802d093a009c48e944f0fde0c5c7a840338cb205ec0a58a0d14f61ae4580860115fd009e5778a95005a127448e83171e81008626e8aee803f2bbc00e80f308d22b8487d834d21aa254a00ac001105200141888013000a089c51e81bf15de002c5828827003a02bc93d8a5d002a1c7c965821715fa11bc87d8959213e00f457f842702cd0056002822700162c1400e8a3d24f629740df8aef100a02bc04481af0406133400a8aff207a0214580846f1fb5004e0028227147a06fc577800b160a007454a81e91fa9000641480050622089c4158827003a05a4000801302ea185c88984cd002b209c8538227003a002c5828a3d03d22bf40c18a0d004e02da009c01d015e002c009813b02da00140df8a3b0bf60ae4152801c802705a400281bf1056209c00e944d15ee444c00f90a8800305a400281bf044e209c3098001002600cc1138005037e209c0b486130002004c00e800b002a2be45758645252e43ca00ac01d0002089c00281bf104e05a4309801308d20fcc8414013803a002c52e87cd08d22c145778ae122ba1392000c829000a0c4441381690c2606fc11380af0406007400580010026008c52e8b0515de045454a8027045e11bc57f91b71601004e000882702d2184c52e8005044e209c0b48613000206fc00e800b160a2bbc349803707ee2aaca2a8afd0b7600262378192800320a40028311104e05a430981bf044e00740058009000200cc0098af9156a0d1c1024013803a0fcc7db890f118608ac008d103155100064148005062202bc4138227037e05a43098009203201940118001153a427412a4001905200141888001104e089c0df81690c26002400e816f000a20a418880af2032008c224801d07e6209c40a800f00161f340088d9b1af2367c37e8fc71246409c0098aaf0e7e1342009c553099e36742f3805d161d0046006855b0aae3d647d18f310f560c647d3400d802a1b22004c06500161034a2a903b04aa002401184af08922a7c549810b0bc9002600e83f30f9a0cfc7a4400781360072000c82702d20024309800710520014188800f003a354c74b8e67006a0e1c73f80011d1e17f40198a5c8013001c41480050622089c413801d015e395474b8e67070e39fc20f82bb0626390a003c169105200141888007001a089c002800b047241a411f8829003a209c13d824f015e080c20f841b058e0aec1318011001203643d589708023) (ReplayFast.packedGroup 4 0x5e00e809125ce2a82008c00f0006009406f84bd0012097400e8057097e00443da840b002b053c009c11d004500460058a9f000200742d38aa10f9600ba006cc7f0541002600184bd097e0094000801d015e00443d1801301be0c3400480710a4a08c41c38dd5001a374a009c09726160d3a008c003097a12fc012801d002205ac1a74011803a037c0048071026a01543c5400d86323772004c0810012377c1bc8e7480130dec1c38dd6800f001c00482fd058a352c1bd8d56801339cc74b837b1cfd001e73589c91cb9001600082a0800706f4000c00300020b6400281bf044e007c0164003800a089c0df800105b2000c0038469004d001e234801d15de2b841a6804122b1000e00280010602209c00e8003000e002421f83c5012900260008003000a0c041138827001e02bc004828f121a245c1de841f015e080c00e81d303be06d40ac803a801300040d78003000a06fc00383b70192119418082d9044e20a4410882b104e003c00580090f6a169c0088aa91556003455a4011881a0b42006cca70326254c332805e8013002c0048aab156a2aa401c8a3280131abc05782d105a60ef4082804302ae1602003c005037e000400180c908ca1abc1818301044e20a4410882b104e2054007801d015e002c428820f0d1e1f9431580a50246)) (q (ReplayFast.packedGroup 3 0x12fc25e80450f6229e400582a1087a10d400d8789004a02bc00e8009012a130402387e10c16181c7f880e50a1601a4009400b80061ec404c84bd097e000400482a1086a0074057818b0be6002c2608060801700942268014800b000c25e84b7097e0004007801d015e0024002801100164ba400690750b1e287c16b80170f6229340f740178002000c008800b001202bc25b800d097e4ba450f81088017002c54f8001003a449455040118006002425b84bf004a0004057800b09261b5c00b80111f6601e454f4017a5d2003452840118006009406f80af086600240b480010016004454f8017061600942028291014d) (q (ReplayFast.packedGroup 1 0x4c9c0c684e90b7d002e012801b05221012003c0df003a48640388006800b00140018099097e000400481c100fa0a4418240058006001410080990002) (ReplayFast.packedGroup 0 0x3097a12fc0128001015e001421980df00120974003800b091a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32768 : (runProg 6 (evenMask 217) (s32768,get4 s32768 0) p32768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h63 h64 h78 h87 h88 h94 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s32768 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 (R u45 Z3117 45) 63),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,(R (R Z4751 u14 14) u78 78),Z724,Z724⟩,⟨(R u60 Z1433 60),Z6174,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2177,(R Z7228 u88 88),Z2177,Z2177⟩⟩,⟨⟨Z162,Z3467,Z162,Z162⟩,⟨Z971,Z5024,Z971,Z971⟩,⟨(R u23 Z1586 23),(R Z6478 u88 88),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2321 109),(R Z7359 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z330,Z3737,Z330,Z330⟩,⟨(R u94 Z1126 94),(R (R Z5150 u14 14) u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1833,Z6814,Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z7510 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z500,(R (R Z4122 u14 14) u78 78),Z500,Z500⟩,⟨Z1317,Z5588,Z1317,Z1317⟩,⟨Z1993,(R Z6975 u88 88),Z1993,Z1993⟩,⟨(R u120 Z2764 120),Z7746,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u94 Z3188 94) 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z776,Z4805,Z776,Z776⟩,⟨Z1466,(R Z6269 u16 16),Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z7279,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z186,Z3560,Z186,Z186⟩,⟨Z998,(R (R Z5071 u14 14) u78 78),Z998,Z998⟩,⟨(R (R Z1624 u87 87) u127 127),Z6562,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2357 109),Z7405,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z359,Z3811,Z359,Z359⟩,⟨(R u23 Z1156 23),(R (R Z5181 u14 14) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1866,Z6860,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z7586,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4158 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 Z1346 94),Z5691,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2046,Z7032,Z2046,Z2046⟩,⟨(R (R Z2839 u87 87) u127 127),Z7820,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4913 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1509,Z6320,Z1509,Z1509⟩,⟨(R u43 Z2243 43),(R Z7315 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3618,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1023,(R (R Z5093 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u128 Z1670 128),(R Z6736 u88 88),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u128 Z2480 128),(R Z7432 u88 88),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z390,Z3866,Z390,Z390⟩,⟨Z1212,Z5260,Z1212,Z1212⟩,⟨(R u109 Z1918 109),Z6913,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2651 u56 56),(R Z7644 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z588 u16 16),Z4210,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1389,(R Z5984 u88 88),Z1389,Z1389⟩,⟨(R Z2075 u56 56),(R Z7112 u88 88),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z920,Z4957,Z920,Z920⟩,⟨(R u94 (R Z1570 u78 78) 94),Z6410,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u45 Z2299 45),(R (R Z7336 u16 16) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z283,Z3680,Z283,Z283⟩,⟨(R Z1089 u87 87),(R (R Z5128 u14 14) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1774,(R Z6777 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z7462,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3980 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1286,Z5375,Z1286,Z1286⟩,⟨Z1970,Z6940,Z1970,Z1970⟩,⟨(R u113 Z2714 113),Z7691,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z612,Z4492,Z612,Z612⟩,⟨Z1416,Z6064,Z1416,Z1416⟩,⟨(R u120 Z2091 120),Z7188,(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3137 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z749 u16 16) u47 47),(R (R Z4756 u14 14) u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1444,Z6194,Z1444,Z1444⟩,⟨Z2199,Z7240,Z2199,Z2199⟩⟩,⟨⟨Z167,Z3493,Z167,Z167⟩,⟨(R Z985 u87 87),Z5049,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u63 (R u23 Z1590 23) 63),Z6494,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u109 Z2325 109),(R Z7373 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z341,Z3760,Z341,Z341⟩,⟨(R u94 Z1138 94),(R (R Z5157 u14 14) u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1843,(R Z6824 u88 88),Z1843,Z1843⟩,⟨(R u113 Z2550 113),Z7529,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4130 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,Z5608,Z1327,Z1327⟩,⟨Z2006,Z6982,Z2006,Z2006⟩,⟨(R u120 Z2772 120),Z7755,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u94 Z3199 94) 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,Z4868,Z811,Z811⟩,⟨(R Z1489 u30 30),(R Z6288 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2230 107),(R (R Z7295 u16 16) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z190,Z3575,Z190,Z190⟩,⟨Z1002,(R (R Z5077 u14 14) u78 78),Z1002,Z1002⟩,⟨(R (R Z1647 u30 30) u64 64),Z6620,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2363 109),Z7412,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z366,Z3823,Z366,Z366⟩,⟨(R u23 Z1160 23),Z5203,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1877,Z6871,Z1877,Z1877⟩,⟨(R u113 Z2603 113),Z7595,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4168 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 Z1351 94),Z5756,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2050,(R Z7058 u16 16),Z2050,Z2050⟩,⟨(R u120 Z2872 120),Z7838,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3322,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4919 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u94 Z1547 94),Z6334,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u43 Z2247 43),(R Z7321 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1030,(R (R Z5097 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6754,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),Z7438,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3875,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1227 u56 56),Z5290,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 Z1931 109),(R (R Z6920 u16 16) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2666 120),(R Z7650 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z596,Z4266,Z596,Z596⟩,⟨Z1397,Z6008,Z1397,Z1397⟩,⟨Z2079,Z7132,Z2079,Z2079⟩,(R u60 Z2958 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3399,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z924,Z4979,Z924,Z924⟩,⟨(R u23 Z1574 23),Z6426,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2308 45),(R (R Z7340 u16 16) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z292,Z3690,Z292,Z292⟩,⟨(R Z1094 u87 87),(R (R Z5132 u14 14) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1780,Z6783,Z1780,Z1780⟩,⟨(R u113 Z2517 113),Z7466,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z459,(R (R Z4050 u14 14) u78 78),Z459,Z459⟩,⟨Z1299,Z5431,Z1299,Z1299⟩,⟨Z1979,(R Z6947 u88 88),Z1979,Z1979⟩,⟨(R u113 Z2725 113),Z7706,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z616,Z4568,Z616,Z616⟩,⟨Z1421,Z6094,Z1421,Z1421⟩,⟨(R u120 Z2095 120),Z7192,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3151 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z755,(R (R Z4760 u14 14) u78 78),Z755,Z755⟩,⟨Z1451,(R Z6236 u16 16),Z1451,Z1451⟩,⟨Z2203,Z7249,Z2203,Z2203⟩⟩,⟨⟨Z176,Z3512,Z176,Z176⟩,⟨Z990,(R (R Z5061 u14 14) u78 78),Z990,Z990⟩,⟨Z1601,Z6510,Z1601,Z1601⟩,⟨Z2329,(R Z7380 u16 16),Z2329,Z2329⟩⟩,⟨⟨(R Z349 u87 87),Z3765,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1144 u88 88),(R (R Z5163 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1850,Z6837,Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z7568 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4142 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 Z1338 94),Z5626,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R Z2021 u47 47),Z6995,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u120 Z2776 120),Z7764,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z821,(R (R Z4904 u14 14) u78 78),Z821,Z821⟩,⟨(R u94 Z1495 94),(R Z6302 u88 88),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u107 Z2235 107),(R Z7301 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1006,(R (R Z5081 u14 14) u78 78),Z1006,Z1006⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6666,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2435,Z7419,Z2435,Z2435⟩⟩,⟨⟨(R Z375 u16 16),Z3854,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1167 23),Z5239,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1884,(R Z6889 u88 88),Z1884,Z1884⟩,⟨(R u113 Z2613 113),Z7616,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4172 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,Z5802,Z1360,Z1360⟩,⟨Z2056,Z7071,Z2056,Z2056⟩,(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z4943,Z883,Z883⟩,⟨(R u94 Z1554 94),Z6350,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u43 Z2251 43),(R Z7326 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z263,Z3641,Z263,Z263⟩,⟨(R Z1037 u88 88),(R (R Z5117 u14 14) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1754,(R Z6766 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z7442,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3881,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1275,Z5344,Z1275,Z1275⟩,⟨Z1950,(R Z6926 u16 16),Z1950,Z1950⟩,⟨(R Z2678 u124 124),(R Z7665 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z604,Z4338,Z604,Z604⟩,⟨Z1407,Z6042,Z1407,Z1407⟩,⟨(R u120 Z2083 120),(R Z7173 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2971⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3432,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z932,Z4985,Z932,Z932⟩,⟨Z1578,Z6440,Z1578,Z1578⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7347 u16 16),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨(R Z298 u78 78),Z3710,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1099,(R (R Z5139 u14 14) u78 78),Z1099,Z1099⟩,⟨(R u43 Z1789 43),(R Z6794 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z7489 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R Z480 u14 14),Z4076,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1305,Z5437,Z1305,Z1305⟩,⟨Z1985,Z6961,Z1985,Z1985⟩,⟨Z2754,Z7714,Z2754,Z2754⟩⟩,⟨⟨(R u45 Z633 45),Z4592,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1425,Z6118,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7200,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3180 u30 30) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z772,Z4790,Z772,Z772⟩,⟨(R Z1461 u124 124),(R (R Z6248 u16 16) u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u43 Z2212 43),Z7255,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z181,Z3551,Z181,Z181⟩,⟨Z994,(R (R Z5065 u14 14) u78 78),Z994,Z994⟩,⟨(R (R Z1620 u87 87) u127 127),Z6540,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R Z7395 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z353,Z3794,Z353,Z353⟩,⟨(R u23 Z1152 23),(R (R Z5172 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1859,Z6844,Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z7574 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4150 u14 14) u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1342,Z5653,Z1342,Z1342⟩,⟨Z2038,Z7013,Z2038,Z2038⟩,⟨Z2787,Z7809,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 (R (R Z3237 u47 47) u59 59) 63),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z826 u78 78),(R (R Z4909 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u94 Z1499 94),Z6309,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2239 107),(R Z7307 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1014,(R (R Z5089 u14 14) u78 78),Z1014,Z1014⟩,⟨(R u128 Z1661 128),(R Z6715 u16 16),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z7426 u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z381,Z3861,Z381,Z381⟩,⟨(R u23 Z1204 23),Z5248,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1888,Z6904,Z1888,Z1888⟩,⟨Z2628,(R Z7633 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z579,(R (R Z4184 u14 14) u78 78),Z579,Z579⟩,⟨(R Z1384 u59 59),(R Z5968 u16 16),(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨Z2064,Z7092,Z2064,Z2064⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z905,Z4950,Z905,Z905⟩,⟨(R u94 Z1563 94),Z6372,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u107 Z2272 107),(R Z7330 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z272 u14 14),Z3656,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1042,(R (R Z5121 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1769,(R Z6773 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2509 113),Z7448,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,Z5361,Z1280,Z1280⟩,⟨Z1961,Z6933,Z1961,Z1961⟩,⟨(R u49 Z2694 49),(R Z7671 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z608,Z4445,Z608,Z608⟩,⟨Z1411,Z6052,Z1411,Z1411⟩,⟨(R u120 Z2087 120),(R Z7178 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z2991⟩⟩,⟨⟨⟨Z158,Z3462,Z158,Z158⟩,⟨(R u23 Z941 23),Z5000,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u63 Z1582 63),(R Z6456 u88 88),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2316 109),(R Z7355 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z309,Z3718,Z309,Z309⟩,⟨Z1107,(R (R Z5143 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u107 Z1819 107),Z6802,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R Z7504 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z488,Z4102,Z488,Z488⟩,⟨Z1310,Z5473,Z1310,Z1310⟩,⟨Z1989,Z6969,Z1989,Z1989⟩,⟨Z2759,Z7741,Z2759,Z2759⟩⟩,⟨⟨(R u109 Z660 109),Z4688,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u60 Z1429 60),Z6152,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7217,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 (R u45 Z3119 45) 63),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R (R Z4752 u14 14) u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1434,Z6176,Z1434,Z1434⟩,⟨Z2178,(R Z7234 u88 88),Z2178,Z2178⟩⟩,⟨⟨Z164,Z3488,Z164,Z164⟩,⟨Z982,Z5027,Z982,Z982⟩,⟨(R u63 (R u23 Z1587 23) 63),(R Z6480 u88 88),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u109 Z2322 109),(R Z7360 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,⟨(R u94 Z1129 94),(R (R Z5151 u14 14) u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1837,(R Z6819 u88 88),Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z7512,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z501,(R (R Z4124 u14 14) u78 78),Z501,Z501⟩,⟨Z1321,Z5592,Z1321,Z1321⟩,⟨Z1994,(R Z6976 u88 88),Z1994,Z1994⟩,⟨Z2768,Z7750,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u94 Z3193 94),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z808,Z4811,Z808,Z808⟩,⟨Z1477,(R Z6276 u16 16),Z1477,Z1477⟩,⟨(R u107 Z2227 107),Z7281,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z187,Z3561,Z187,Z187⟩,⟨Z999,(R (R Z5073 u14 14) u78 78),Z999,Z999⟩,⟨Z1625,Z6564,Z1625,Z1625⟩,⟨(R u109 Z2358 109),Z7406,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z360,Z3813,Z360,Z360⟩,⟨(R u23 Z1157 23),(R (R Z5185 u14 14) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1873,Z6863,Z1873,Z1873⟩,⟨(R u49 Z2588 49),Z7589,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4160 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1347,Z5741,Z1347,Z1347⟩,⟨Z2047,(R Z7054 u16 16),Z2047,Z2047⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7821,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4914 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1510,Z6326,Z1510,Z1510⟩,⟨(R u43 Z2244 43),(R Z7316 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1024,(R (R Z5094 u14 14) u78 78),Z1024,Z1024⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6742,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 Z2481 128),Z7434,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z392,Z3868,Z392,Z392⟩,⟨Z1213,Z5261,Z1213,Z1213⟩,⟨(R u109 Z1924 109),Z6915,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2660 120),(R Z7646 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4236,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1390,Z5997,Z1390,Z1390⟩,⟨Z2076,(R Z7114 u88 88),Z2076,Z2076⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z921,Z4960,Z921,Z921⟩,⟨(R u94 (R Z1571 u78 78) 94),Z6418,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u45 Z2300 45),(R (R Z7337 u16 16) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z285,Z3683,Z285,Z285⟩,⟨(R Z1090 u87 87),(R (R Z5129 u14 14) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1775,Z6779,Z1775,Z1775⟩,⟨(R u113 Z2514 113),Z7463,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3988,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,Z5377,Z1292,Z1292⟩,⟨Z1973,Z6942,Z1973,Z1973⟩,⟨(R u113 Z2718 113),Z7693,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z613,Z4494,Z613,Z613⟩,⟨(R u60 Z1417 60),Z6070,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u120 Z2092 120),Z7189,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3139 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z750 u47 47),(R (R Z4757 u14 14) u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1445,Z6204,Z1445,Z1445⟩,⟨Z2200,Z7242,Z2200,Z2200⟩⟩,⟨⟨Z172,Z3495,Z172,Z172⟩,⟨Z986,(R (R Z5057 u14 14) u78 78),Z986,Z986⟩,⟨(R u63 Z1591 63),Z6496,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2326 109),(R Z7374 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z344,Z3762,Z344,Z344⟩,⟨(R u94 Z1139 94),(R (R Z5158 u14 14) u78 78),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1844,(R Z6825 u88 88),Z1844,Z1844⟩,⟨(R u113 Z2551 113),Z7555,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4132 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1328 u30 30),Z5609,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2017 u47 47),Z6988,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u120 Z2773 120),Z7757,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u94 Z3200 94) 128),Z35,Z35⟩,⟨Z812,Z4874,Z812,Z812⟩,⟨(R Z1490 u30 30),Z6296,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2232 107),(R Z7296 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z192,Z3578,Z192,Z192⟩,⟨Z1003,(R (R Z5078 u14 14) u78 78),Z1003,Z1003⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6622,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7413,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z369,Z3830,Z369,Z369⟩,⟨(R u23 Z1161 23),Z5206,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1879,Z6872,Z1879,Z1879⟩,⟨(R u113 Z2604 113),Z7608,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4169 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u94 Z1352 94),Z5759,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2051,(R Z7060 u16 16),Z2051,Z2051⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7844,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4939,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u94 Z1549 94),Z6336,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7322 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z244,Z3635,Z244,Z244⟩,⟨Z1031,(R (R Z5100 u14 14) u78 78),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6758,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),Z7439,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z401,Z3876,Z401,Z401⟩,⟨Z1254,Z5296,Z1254,Z1254⟩,⟨Z1939,(R Z6921 u16 16),Z1939,Z1939⟩,⟨(R u120 Z2667 120),(R Z7661 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z597,Z4274,Z597,Z597⟩,⟨Z1399,Z6032,Z1399,Z1399⟩,⟨Z2080,Z7134,Z2080,Z2080⟩,(R u60 Z2959 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z928,Z4981,Z928,Z928⟩,⟨Z1575,Z6430,Z1575,Z1575⟩,⟨(R u45 Z2309 45),(R (R Z7341 u16 16) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3694,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1095,(R (R Z5133 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1781,Z6787,Z1781,Z1781⟩,⟨(R u113 Z2518 113),Z7470,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z463,(R (R Z4052 u14 14) u78 78),Z463,Z463⟩,⟨Z1301,Z5433,Z1301,Z1301⟩,⟨Z1981,Z6955,Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z7707,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z617,Z4570,Z617,Z617⟩,⟨(R u60 Z1422 60),(R Z6108 u16 16),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2097,Z7194,Z2097,Z2097⟩,(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3153 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z756,(R (R Z4762 u14 14) u78 78),Z756,Z756⟩,⟨Z1453,(R Z6240 u16 16),Z1453,Z1453⟩,⟨Z2204,Z7251,Z2204,Z2204⟩⟩,⟨⟨Z178,Z3517,Z178,Z178⟩,⟨Z991,(R (R Z5062 u14 14) u78 78),Z991,Z991⟩,⟨Z1604,Z6518,Z1604,Z1604⟩,⟨(R u45 Z2330 45),(R Z7386 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z350 u87 87),Z3771,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1149 23),(R (R Z5166 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1853,Z6840,Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z7570 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,(R (R Z4144 u14 14) u78 78),Z512,Z512⟩,⟨(R u94 Z1339 94),Z5630,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R Z2022 u47 47),Z6997,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2777,Z7766,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z822,(R (R Z4905 u14 14) u78 78),Z822,Z822⟩,⟨(R u94 Z1496 94),(R Z6304 u88 88),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u107 Z2236 107),(R Z7302 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u1 Z199 1),Z3591,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1007,(R (R Z5082 u14 14) u78 78),Z1007,Z1007⟩,⟨(R u94 Z1652 94),Z6694,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7421,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z376,Z3858,Z376,Z376⟩,⟨(R u23 Z1168 23),Z5240,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1885,Z6891,Z1885,Z1885⟩,⟨(R u113 Z2614 113),Z7619,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z565,(R (R Z4181 u14 14) u78 78),Z565,Z565⟩,⟨Z1362,Z5826,Z1362,Z1362⟩,⟨Z2058,Z7074,Z2058,Z2058⟩,(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3328,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,Z4944,Z894,Z894⟩,⟨(R u94 Z1556 94),Z6352,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7327 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨(R Z268 u14 14),Z3649,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1038 u88 88),(R (R Z5118 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1755,(R (R Z6767 u16 16) u88 88),Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z7445,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3882,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1276,Z5346,Z1276,Z1276⟩,⟨Z1955,(R Z6928 u16 16),Z1955,Z1955⟩,⟨Z2681,(R Z7667 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z605,Z4430,Z605,Z605⟩,⟨Z1408,Z6044,Z1408,Z1408⟩,⟨Z2084,(R Z7175 u16 16),Z2084,Z2084⟩,Z2978⟩⟩,⟨⟨⟨Z139,Z3434,Z139,Z139⟩,⟨Z933,Z4986,Z933,Z933⟩,⟨(R u63 Z1579 63),Z6442,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2313 109),(R Z7349 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3712,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1101,(R (R Z5140 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1807,Z6796,Z1807,Z1807⟩,⟨(R u49 Z2523 49),Z7491,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z483,Z4078,Z483,Z483⟩,⟨Z1306,Z5438,Z1306,Z1306⟩,⟨Z1986,Z6963,Z1986,Z1986⟩,⟨(R Z2756 u56 56),Z7716,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4596,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u60 Z1426 60),Z6120,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7205,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3181 u30 30) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z773,Z4791,Z773,Z773⟩,⟨(R Z1462 u124 124),(R Z6252 u16 16),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2214 43),Z7266,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z182,Z3553,Z182,Z182⟩,⟨Z995,(R (R Z5066 u14 14) u78 78),Z995,Z995⟩,⟨(R Z1621 u127 127),Z6552,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2335 45),(R Z7399 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨(R u23 Z1153 23),(R (R Z5173 u14 14) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1861,Z6846,Z1861,Z1861⟩,⟨Z2575,(R Z7576 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4152 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1343,Z5664,Z1343,Z1343⟩,⟨Z2041,Z7020,Z2041,Z2041⟩,⟨(R u63 (R u23 Z2807 23) 63),Z7810,(R u63 (R u23 Z2807 23) 63),(R u63 (R u23 Z2807 23) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R u120 Z3304 120) 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z827 u78 78),(R (R Z4910 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u94 Z1500 94),Z6310,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2240 107),(R (R Z7308 u16 16) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3615,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1017,(R (R Z5090 u14 14) u78 78),Z1017,Z1017⟩,⟨(R u94 Z1663 94),(R Z6719 u88 88),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7427 u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z383,Z3862,Z383,Z383⟩,⟨(R u23 Z1206 23),Z5253,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1889,(R Z6905 u88 88),Z1889,Z1889⟩,⟨(R u60 Z2636 60),(R Z7635 u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z581,Z4190,Z581,Z581⟩,⟨(R Z1385 u59 59),Z5972,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2067,Z7097,Z2067,Z2067⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z906,Z4953,Z906,Z906⟩,⟨(R u94 (R Z1566 u78 78) 94),(R Z6402 u88 88),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u107 Z2273 107),(R (R Z7332 u16 16) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R Z273 u14 14),Z3672,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1044 23),(R (R Z5122 u14 14) u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1770,(R Z6774 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z7449,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3886,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1281,Z5363,Z1281,Z1281⟩,⟨Z1962,(R Z6934 u88 88),Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z7678 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z609,Z4448,Z609,Z609⟩,⟨Z1412,(R Z6056 u88 88),Z1412,Z1412⟩,⟨Z2088,(R Z7184 u16 16),Z2088,Z2088⟩,Z2992⟩⟩,⟨⟨⟨Z159,Z3463,Z159,Z159⟩,⟨(R u23 Z954 23),Z5010,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u23 Z1583 23),(R Z6464 u88 88),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2317 109),(R Z7356 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3719,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1108,(R (R Z5146 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u107 Z1827 107),Z6804,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z7506 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z489,Z4113,Z489,Z489⟩,⟨Z1311,Z5475,Z1311,Z1311⟩,⟨Z1990,(R Z6971 u88 88),Z1990,Z1990⟩,⟨(R Z2760 u56 56),Z7742,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4702,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1430,Z6156,Z1430,Z1430⟩,⟨Z2155,Z7223,Z2155,Z2155⟩,(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 (R u45 Z3121 45) 63),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z4753 u14 14) u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1441,Z6182,Z1441,Z1441⟩,⟨Z2196,(R Z7236 u88 88),Z2196,Z2196⟩⟩,⟨⟨Z165,Z3489,Z165,Z165⟩,⟨(R Z983 u87 87),Z5040,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u63 Z1588 63),(R Z6484 u88 88),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2323 109),(R Z7370 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,⟨(R u94 Z1130 94),(R (R Z5152 u14 14) u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1838,(R Z6821 u88 88),Z1838,Z1838⟩,⟨(R u49 Z2532 49),Z7523,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z505,(R (R Z4126 u14 14) u78 78),Z505,Z505⟩,⟨Z1322,Z5593,Z1322,Z1322⟩,⟨Z1995,(R Z6978 u88 88),Z1995,Z1995⟩,⟨Z2770,Z7752,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3195 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,Z4859,Z809,Z809⟩,⟨(R Z1487 u30 30),(R Z6278 u16 16),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2228 107),Z7288,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z188,Z3564,Z188,Z188⟩,⟨Z1000,(R (R Z5075 u14 14) u78 78),Z1000,Z1000⟩,⟨Z1630,Z6608,Z1630,Z1630⟩,⟨(R u109 Z2360 109),Z7409,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z363,Z3816,Z363,Z363⟩,⟨(R u23 Z1158 23),Z5197,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1875,Z6869,Z1875,Z1875⟩,⟨(R u49 Z2591 49),Z7592,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4164 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1349,Z5754,Z1349,Z1349⟩,⟨Z2048,(R Z7055 u16 16),Z2048,Z2048⟩,⟨(R u120 Z2869 120),Z7828,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4915 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1518,Z6328,Z1518,Z1518⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7317 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1025,(R (R Z5095 u14 14) u78 78),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6749,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2483,Z7436,Z2483,Z2483⟩⟩,⟨⟨Z394,Z3873,Z394,Z394⟩,⟨Z1215,Z5262,Z1215,Z1215⟩,⟨(R u109 Z1925 109),(R Z6917 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2661 120),(R Z7647 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4246,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1391,Z6000,Z1391,Z1391⟩,⟨Z2077,Z7126,Z2077,Z2077⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,Z4961,Z922,Z922⟩,⟨Z1572,Z6420,Z1572,Z1572⟩,⟨(R u45 Z2301 45),(R (R Z7338 u16 16) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z286,Z3684,Z286,Z286⟩,⟨(R Z1091 u87 87),(R (R Z5130 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1778,(R Z6781 u88 88),Z1778,Z1778⟩,⟨(R u113 Z2515 113),Z7464,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4032,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,Z5384,Z1293,Z1293⟩,⟨Z1975,Z6944,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z7694,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z614,Z4508,Z614,Z614⟩,⟨Z1419,Z6072,Z1419,Z1419⟩,⟨Z2093,(R Z7190 u88 88),Z2093,Z2093⟩,Z2997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3141 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z752,(R (R Z4758 u14 14) u78 78),Z752,Z752⟩,⟨Z1447,Z6218,Z1447,Z1447⟩,⟨Z2201,Z7244,Z2201,Z2201⟩⟩,⟨⟨Z173,Z3496,Z173,Z173⟩,⟨(R Z988 u87 87),(R (R Z5058 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u63 (R u23 Z1592 23) 63),Z6502,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u109 Z2327 109),(R Z7375 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3763,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1140,(R (R Z5159 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1847,Z6833,Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z7561,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z509,(R (R Z4138 u14 14) u78 78),Z509,Z509⟩,⟨(R Z1329 u30 30),Z5610,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2018 u47 47),Z6990,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u120 Z2774 120),Z7759,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u94 Z3202 94),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z813,Z4881,Z813,Z813⟩,⟨(R u94 Z1493 94),Z6298,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2233 107),(R Z7297 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z193,Z3579,Z193,Z193⟩,⟨Z1004,(R (R Z5079 u14 14) u78 78),Z1004,Z1004⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6624,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7415,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z372,Z3847,Z372,Z372⟩,⟨(R u23 Z1164 23),Z5211,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1882,Z6879,Z1882,Z1882⟩,⟨(R u113 Z2605 113),Z7612,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4170 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1353,Z5762,Z1353,Z1353⟩,⟨Z2053,(R Z7062 u16 16),Z2053,Z2053⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7849,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4940,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u94 Z1550 94),Z6342,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u43 Z2249 43),(R Z7324 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z250,Z3637,Z250,Z250⟩,⟨Z1035,(R (R Z5115 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1731,Z6760,Z1731,Z1731⟩,⟨(R u49 Z2496 49),Z7440,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3878,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1255,Z5305,Z1255,Z1255⟩,⟨Z1943,(R Z6922 u16 16),Z1943,Z1943⟩,⟨Z2670,(R Z7663 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z602,Z4280,Z602,Z602⟩,⟨Z1403,Z6034,Z1403,Z1403⟩,⟨(R u120 Z2081 120),Z7149,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z930,Z4982,Z930,Z930⟩,⟨(R u63 Z1576 63),Z6434,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2310 45),(R Z7343 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3707,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1096,(R (R Z5136 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1782,Z6788,Z1782,Z1782⟩,⟨(R u113 Z2519 113),Z7477,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z475,Z4060,Z475,Z475⟩,⟨Z1302,Z5434,Z1302,Z1302⟩,⟨Z1982,(R Z6959 u88 88),Z1982,Z1982⟩,⟨Z2731,Z7709,Z2731,Z2731⟩⟩,⟨⟨Z618,Z4572,Z618,Z618⟩,⟨(R u60 Z1423 60),Z6112,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2102,Z7196,Z2102,Z2102⟩,(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R (R Z4763 u14 14) u78 78),Z758,Z758⟩,⟨Z1456,(R Z6242 u16 16),Z1456,Z1456⟩,⟨Z2205,Z7253,Z2205,Z2205⟩⟩,⟨⟨Z179,Z3521,Z179,Z179⟩,⟨Z992,(R (R Z5063 u14 14) u78 78),Z992,Z992⟩,⟨Z1610,Z6526,Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z7388 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z351 u87 87),Z3774,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1150 23),(R (R Z5167 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1856,Z6842,Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z7571 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4146 u14 14) u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 Z1340 94),Z5638,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2032,Z6999,Z2032,Z2032⟩,⟨Z2780,Z7799,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z824 u78 78),(R (R Z4906 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u94 Z1497 94),Z6306,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2237 107),(R Z7303 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3595,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1008,(R (R Z5083 u14 14) u78 78),Z1008,Z1008⟩,⟨(R u94 Z1654 94),Z6696,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7423 u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R Z377 u16 16),Z3859,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1202 23),Z5242,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1886,Z6895,Z1886,Z1886⟩,⟨(R u113 Z2616 113),Z7623,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z568,(R (R Z4182 u14 14) u78 78),Z568,Z568⟩,⟨Z1371,Z5855,Z1371,Z1371⟩,⟨Z2060,Z7085,Z2060,Z2060⟩,(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨⟨Z87,Z3351,Z87,Z87⟩,⟨Z897,Z4945,Z897,Z897⟩,⟨(R u94 Z1558 94),(R Z6356 u88 88),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u107 Z2269 107),(R Z7328 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z270,Z3653,Z270,Z270⟩,⟨(R Z1040 u88 88),(R (R Z5119 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1756,(R Z6769 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z7446,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1278,Z5350,Z1278,Z1278⟩,⟨Z1956,(R Z6929 u16 16),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z7668 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z606,Z4432,Z606,Z606⟩,⟨Z1409,Z6046,Z1409,Z1409⟩,⟨(R u120 Z2085 120),(R (R Z7176 u16 16) u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2982⟩⟩,⟨⟨⟨Z141,Z3437,Z141,Z141⟩,⟨Z934,Z4989,Z934,Z934⟩,⟨(R u23 Z1580 23),(R Z6450 u88 88),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2314 109),(R Z7351 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z300,Z3713,Z300,Z300⟩,⟨Z1102,(R (R Z5141 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u107 Z1815 107),Z6800,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),Z7497,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z484 u14 14),Z4084,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1307,Z5445,Z1307,Z1307⟩,⟨Z1987,Z6965,Z1987,Z1987⟩,⟨(R Z2757 u56 56),Z7721,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u109 Z657 109),Z4616,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1427,(R Z6124 u88 88),Z1427,Z1427⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7215 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3182 u30 30) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z774,Z4800,Z774,Z774⟩,⟨(R Z1463 u124 124),(R Z6256 u16 16),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u43 Z2223 43),Z7270,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z184,Z3557,Z184,Z184⟩,⟨Z996,(R (R Z5067 u14 14) u78 78),Z996,Z996⟩,⟨(R (R Z1622 u87 87) u127 127),Z6554,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2337 45),Z7400,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z356,Z3800,Z356,Z356⟩,⟨(R u23 Z1154 23),(R (R Z5176 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1862,Z6857,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z7578,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4154 u14 14) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u94 Z1344 94),Z5666,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2043,Z7025,Z2043,Z2043⟩,⟨(R u120 Z2816 120),Z7812,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R u120 Z3305 120) 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z828,(R (R Z4911 u14 14) u78 78),Z828,Z828⟩,⟨(R u94 Z1501 94),Z6312,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2241 107),(R Z7310 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1018,(R (R Z5091 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u128 (R u94 Z1664 94) 128),Z6725,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u128 Z2475 128),(R Z7429 u88 88),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z384,Z3863,Z384,Z384⟩,⟨(R u23 Z1207 23),Z5256,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1890,Z6906,Z1890,Z1890⟩,⟨(R u60 Z2642 60),(R Z7639 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4206,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1387,Z5976,Z1387,Z1387⟩,⟨(R Z2072 u56 56),(R Z7108 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3373,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z907,Z4954,Z907,Z907⟩,⟨(R u94 (R Z1568 u78 78) 94),(R Z6404 u88 88),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u107 Z2275 107),(R (R Z7333 u16 16) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z276,Z3675,Z276,Z276⟩,⟨Z1067,(R (R Z5125 u14 14) u78 78),Z1067,Z1067⟩,⟨Z1771,(R Z6775 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2511 113),Z7450,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3976,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1283,Z5371,Z1283,Z1283⟩,⟨Z1964,Z6935,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R Z7683 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z610,Z4464,Z610,Z610⟩,⟨Z1413,Z6058,Z1413,Z1413⟩,⟨(R u120 Z2089 120),(R Z7185 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨Z160,Z3464,Z160,Z160⟩,⟨Z960,Z5012,Z960,Z960⟩,⟨Z1584,(R Z6466 u88 88),Z1584,Z1584⟩,⟨(R u109 Z2319 109),(R Z7357 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3721,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1111,(R (R Z5148 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u107 Z1828 107),(R Z6806 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z7507 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z495,Z4115,Z495,Z495⟩,⟨Z1315,Z5479,Z1315,Z1315⟩,⟨Z1991,(R Z6972 u88 88),Z1991,Z1991⟩,⟨(R u120 Z2762 120),Z7743,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4733 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u60 Z1431 60),Z6160,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2175,Z7225,Z2175,Z2175⟩,(R u63 (R u45 Z3108 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3124 45),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R (R Z4755 u14 14) u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1442,(R Z6186 u88 88),Z1442,Z1442⟩,⟨Z2197,Z7238,Z2197,Z2197⟩⟩,⟨⟨Z166,Z3491,Z166,Z166⟩,⟨(R Z984 u87 87),Z5042,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u23 Z1589 23),(R Z6486 u88 88),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2324 109),(R Z7372 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z335,Z3759,Z335,Z335⟩,⟨Z1131,(R (R Z5155 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1840,(R Z6823 u88 88),Z1840,Z1840⟩,⟨(R u113 Z2549 113),Z7526,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4128 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1323,Z5598,Z1323,Z1323⟩,⟨Z1996,(R Z6980 u88 88),Z1996,Z1996⟩,⟨(R u120 Z2771 120),Z7754,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u94 Z3197 94) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,Z4863,Z810,Z810⟩,⟨(R Z1488 u30 30),(R Z6280 u16 16),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2229 107),(R Z7294 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z189,Z3572,Z189,Z189⟩,⟨Z1001,(R (R Z5076 u14 14) u78 78),Z1001,Z1001⟩,⟨(R (R Z1646 u16 16) u30 30),Z6616,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2361 109),(R Z7411 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z365,Z3817,Z365,Z365⟩,⟨(R u23 Z1159 23),Z5198,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1876,Z6870,Z1876,Z1876⟩,⟨(R u113 Z2602 113),Z7593,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4166 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u94 Z1350 94),Z5755,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2049,(R (R Z7056 u16 16) u88 88),Z2049,Z2049⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7830,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4916 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u94 Z1546 94),Z6332,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u43 Z2246 43),(R (R Z7320 u16 16) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3632,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1029,(R (R Z5096 u14 14) u78 78),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6753,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),Z7437,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z397,Z3874,Z397,Z397⟩,⟨Z1218,Z5263,Z1218,Z1218⟩,⟨(R u109 Z1930 109),(R Z6919 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,(R Z7648 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z593,Z4262,Z593,Z593⟩,⟨Z1395,Z6006,Z1395,Z1395⟩,⟨(R u120 Z2078 120),Z7131,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u60 Z2947 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z923,Z4964,Z923,Z923⟩,⟨Z1573,Z6422,Z1573,Z1573⟩,⟨(R u45 Z2307 45),(R (R Z7339 u16 16) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z289,Z3688,Z289,Z289⟩,⟨Z1093,(R (R Z5131 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1779,Z6782,Z1779,Z1779⟩,⟨(R u113 Z2516 113),Z7465,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,⟨Z1296,Z5391,Z1296,Z1296⟩,⟨Z1976,Z6946,Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z7695,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z615,Z4562,Z615,Z615⟩,⟨(R u60 Z1420 60),Z6088,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u120 Z2094 120),Z7191,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3150 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z753,(R (R Z4759 u14 14) u78 78),Z753,Z753⟩,⟨Z1450,(R Z6234 u16 16),Z1450,Z1450⟩,⟨Z2202,Z7246,Z2202,Z2202⟩⟩,⟨⟨Z175,Z3498,Z175,Z175⟩,⟨Z989,(R (R Z5060 u14 14) u78 78),Z989,Z989⟩,⟨Z1599,Z6504,Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R Z7379 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z348,Z3764,Z348,Z348⟩,⟨(R u94 Z1141 94),(R (R Z5160 u14 14) u78 78),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1849,Z6835,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R Z7567 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4140 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u94 Z1334 94),Z5611,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R Z2020 u47 47),Z6993,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u120 Z2775 120),Z7761,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u94 Z3204 94),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z820,Z4892,Z820,Z820⟩,⟨(R u94 Z1494 94),Z6300,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2234 107),(R Z7299 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z194,Z3581,Z194,Z194⟩,⟨Z1005,(R (R Z5080 u14 14) u78 78),Z1005,Z1005⟩,⟨(R (R Z1650 u16 16) u64 64),Z6648,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7416,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3848,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1166 23),Z5213,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1883,(R Z6885 u16 16),Z1883,Z1883⟩,⟨(R u113 Z2612 113),Z7614,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4171 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1357,Z5769,Z1357,Z1357⟩,⟨Z2054,(R Z7065 u16 16),Z2054,Z2054⟩,(R u120 Z2878 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4942,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 Z1552 94),Z6344,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7325 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z259,Z3639,Z259,Z259⟩,⟨(R Z1036 u88 88),(R (R Z5116 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1742,Z6762,Z1742,Z1742⟩,⟨(R u49 Z2499 49),Z7441,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3880,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1261,Z5342,Z1261,Z1261⟩,⟨Z1949,(R Z6924 u16 16),Z1949,Z1949⟩,⟨(R u120 Z2673 120),(R Z7664 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z603,Z4306,Z603,Z603⟩,⟨Z1404,(R Z6040 u16 16),Z1404,Z1404⟩,⟨Z2082,Z7167,Z2082,Z2082⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3418,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z931,Z4983,Z931,Z931⟩,⟨(R u23 Z1577 23),Z6438,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2311 45),(R Z7345 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3708,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1098,(R (R Z5138 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1784,Z6791,Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z7484,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,⟨Z1304,Z5435,Z1304,Z1304⟩,⟨Z1984,Z6960,Z1984,Z1984⟩,⟨Z2734,Z7710,Z2734,Z2734⟩⟩,⟨⟨(R u45 Z631 45),Z4584,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1424,Z6116,Z1424,Z1424⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7198,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3179 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z764,(R (R Z4766 u14 14) u78 78),Z764,Z764⟩,⟨Z1460,(R Z6244 u16 16),Z1460,Z1460⟩,⟨Z2206,Z7254,Z2206,Z2206⟩⟩,⟨⟨Z180,Z3546,Z180,Z180⟩,⟨Z993,(R (R Z5064 u14 14) u78 78),Z993,Z993⟩,⟨(R Z1619 u87 87),Z6528,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2332 45),(R Z7393 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3793,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1151 23),(R (R Z5170 u14 14) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1858,Z6843,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z7573 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4148 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1341,Z5641,Z1341,Z1341⟩,⟨Z2035,Z7012,Z2035,Z2035⟩,⟨Z2785,Z7806,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z825 u78 78),(R (R Z4908 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u94 Z1498 94),Z6308,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2238 107),(R Z7305 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1009,(R (R Z5086 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u128 (R u94 Z1655 94) 128),Z6713,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7424 u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z380,Z3860,Z380,Z380⟩,⟨(R u23 Z1203 23),Z5247,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1887,Z6902,Z1887,Z1887⟩,⟨(R u113 Z2617 113),Z7628,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z573,(R (R Z4183 u14 14) u78 78),Z573,Z573⟩,⟨(R Z1383 u59 59),Z5960,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2062,Z7091,Z2062,Z2062⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z904,Z4946,Z904,Z904⟩,⟨(R u94 Z1560 94),Z6364,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u107 Z2270 107),(R Z7329 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z271 u14 14),Z3654,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1041 u88 88),(R (R Z5120 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1768,(R Z6771 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z7447,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3884,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1279,Z5353,Z1279,Z1279⟩,⟨Z1959,(R Z6930 u16 16),Z1959,Z1959⟩,⟨(R u49 Z2688 49),(R Z7669 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z607,Z4437,Z607,Z607⟩,⟨Z1410,Z6050,Z1410,Z1410⟩,⟨Z2086,(R Z7177 u16 16),Z2086,Z2086⟩,Z2989⟩⟩,⟨⟨⟨Z146,Z3460,Z146,Z146⟩,⟨Z936,Z4992,Z936,Z936⟩,⟨(R u63 (R u23 Z1581 23) 63),(R Z6454 u88 88),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 Z2315 109),(R Z7354 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u23 Z308 23),Z3716,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1105,(R (R Z5142 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u107 Z1818 107),Z6801,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z7502 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z485 u14 14),Z4100,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1309,Z5455,Z1309,Z1309⟩,⟨Z1988,Z6967,Z1988,Z1988⟩,⟨(R Z2758 u56 56),Z7728,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u109 Z659 109),Z4624,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u60 Z1428 60),Z6140,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7216,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3184 u30 30) u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z775,Z4803,Z775,Z775⟩,⟨(R Z1465 u124 124),(R Z6264 u16 16),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),Z7274,(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩⟩,⟨⟨Z185,Z3559,Z185,Z185⟩,⟨Z997,(R (R Z5068 u14 14) u78 78),Z997,Z997⟩,⟨(R (R Z1623 u87 87) u127 127),Z6556,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2356 109),Z7401,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z357,Z3810,Z357,Z357⟩,⟨(R u23 Z1155 23),(R (R Z5178 u14 14) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1863,Z6859,Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z7584,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4156 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 Z1345 94),Z5678,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2044,Z7029,Z2044,Z2044⟩,⟨(R u120 Z2819 120),Z7819,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 (R u120 Z3310 120) 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z829 u78 78),(R (R Z4912 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1503,Z6318,Z1503,Z1503⟩,⟨Z2242,(R Z7312 u16 16),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z227 65),Z3617,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1019,(R (R Z5092 u14 14) u78 78),Z1019,Z1019⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z6732 u16 16),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u128 Z2477 128),(R Z7430 u88 88),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z388,Z3864,Z388,Z388⟩,⟨(R u23 Z1209 23),Z5258,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u45 Z1892 45),Z6907,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2648 60),(R Z7641 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4208,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1388,Z5978,Z1388,Z1388⟩,⟨(R Z2074 u56 56),(R Z7110 u88 88),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z908,Z4955,Z908,Z908⟩,⟨(R u94 (R Z1569 u78 78) 94),Z6406,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u107 Z2277 107),(R (R Z7335 u16 16) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z277,Z3677,Z277,Z277⟩,⟨Z1078,(R (R Z5127 u14 14) u78 78),Z1078,Z1078⟩,⟨Z1772,(R Z6776 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2512 113),Z7451,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3979 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1284,Z5374,Z1284,Z1284⟩,⟨Z1967,Z6936,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z7689,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z611,Z4476,Z611,Z611⟩,⟨Z1414,Z6062,Z1414,Z1414⟩,⟨Z2090,(R Z7186 u16 16),Z2090,Z2090⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨Z161,Z3465,Z161,Z161⟩,⟨Z970,Z5023,Z970,Z970⟩,⟨(R u63 Z1585 63),(R Z6476 u88 88),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2320 109),(R Z7358 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z328,Z3722,Z328,Z328⟩,⟨Z1114,(R (R Z5149 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u107 Z1830 107),Z6812,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R Z7508 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,⟨Z1316,Z5494,Z1316,Z1316⟩,⟨Z1992,(R Z6974 u88 88),Z1992,Z1992⟩,⟨(R u120 Z2763 120),Z7745,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z665 u78 78),Z4736,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u60 Z1432 60),(R Z6172 u16 16),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2176,(R Z7227 u88 88),Z2176,Z2176⟩,(R u45 Z3115 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32768 ok32768)
