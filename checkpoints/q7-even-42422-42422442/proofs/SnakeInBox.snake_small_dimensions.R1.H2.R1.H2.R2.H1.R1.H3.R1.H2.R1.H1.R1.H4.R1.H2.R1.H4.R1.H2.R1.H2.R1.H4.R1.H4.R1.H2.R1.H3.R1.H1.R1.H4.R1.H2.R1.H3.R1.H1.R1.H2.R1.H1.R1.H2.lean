import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s35637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 127555697705008) (lf 57349)) (node (lf 303139) (lf 6198817661073102192664) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 122606956314666) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 801728704132038670) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001325703) (lf 774708755769425936) (lf 140750240546878) (lf 92919001325703)) (node (lf 15772000427) (lf 6346436652957855711262) (lf 15772000427) (lf 15772000427)) (node (lf 61028197556295) (lf 639585917098639368) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676909) (lf 9002812830075578630164) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175837705) (lf 864783491928686632) (lf 26939175837705) (lf 26939175837705)) (node (lf 133053122240674) (lf 7822284270745919422504) (lf 133053122240674) (lf 133053122240674)) (node (lf 974937) (lf 1044936277747367944) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 13959954492) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 5829855753602429288464) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592311) (lf 1080963974181027894) (lf 4362592311) (lf 4362592311)) (node (lf 193520556802136) (lf 882795691481792524) (lf 193520556802136) (lf 193520556802136)) (node (lf 3440927) (lf 1062963872275464228) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3162467) (lf 114362363183152) (lf 1597587)) (node (lf 8412490009117514285188) (lf 7822176175558769311768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119311039013061) (lf 1044957720103157796) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789404873) (lf 1044913185855242254) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399558) (lf 89619862323216) (lf 1062953972912341052) (lf 7379454317793767399558)) (node (lf 59926672416805) (lf 8264916051025648255006) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085573325) (lf 101165808287752) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 1153049057888632852) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 1080958479508570156) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 1008898683561574440) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827015) (lf 8781505937789120135176) (lf 1827015) (lf 1827015)) (node (lf 17181917420) (lf 1071986464424575084) (lf 17181917420) (lf 17181917420))) (node (node (lf 1302683) (lf 7600770206279531741200) (lf 1302683) (lf 1302683)) (node (lf 175926223028272) (lf 8265096213702441074752) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 140748897206284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 9002812839971183280166) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 1062950679075455026) (lf 13221666949)) (node (lf 15503515783) (lf 7822239225953552613400) (lf 15503515783) (lf 15503515783)) (node (lf 5302231115) (lf 17181696048) (lf 5302231115) (lf 5302231115)) (node (lf 7181262891) (lf 1098992667818098702) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017446539126980612) (lf 1008889885857701912) (lf 140753326932028) (lf 81000834017446539126980612)) (node (lf 12819193999) (lf 8855301933377975222302) (lf 12819193999) (lf 12819193999)) (node (lf 123709085524113) (lf 936838891573641224) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363537) (lf 91270202916902) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 918839888039215168) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7822320301741961707564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 78068546912268) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 882795691481890852) (lf 3227907) (lf 3227907))) (node (node (lf 10551816850382935736334) (lf 7379472327789397770256) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 8855392030659290234956) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 104465953177612) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 101166478655530) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 1153049059901898802) (lf 11208417415)) (node (lf 92919941079177) (lf 900803496411463704) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 17181696208) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 936838892378947604) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113809185431687) (lf 900809546275553310) (lf 1062977069367787624) (lf 113809185431687)) (node (lf 62126769446957) (lf 8855446048566051340318) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 101164196954120) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 134151156957232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 1008918477656555596) (lf 12282159239) (lf 12282159239)) (node (lf 4093992987) (lf 7600923349557583544374) (lf 4093992987) (lf 4093992987)) (node (lf 2056415) (lf 93469226123276) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 1071957877390688292) (lf 3293453) (lf 3293453))) (node (node (lf 88521357598865) (lf 864770301345923088) (lf 88521357598865) (lf 88521357598865)) (node (lf 8412670172896167502018) (lf 122604673695752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 140750239547404) (lf 15906676933) (lf 15906676933)) (node (lf 3490121) (lf 1062942977796046890) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 17181376560) (lf 1106053)) (node (lf 1351843) (lf 7379409281792660979736) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 122608298491966) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 140748226936846) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92918464454789) (lf 864780748316999696) (lf 127557308973160) (lf 92918464454789)) (node (lf 26941055131685) (lf 7527028273677414498334) (lf 26941055131685) (lf 26941055131685)) (node (lf 1504262753983447054) (lf 7010402333927667777544) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1957999) (lf 1062950677062189076) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992841) (lf 107213658980392) (lf 88520417992841) (lf 88520417992841)) (node (lf 4094058517) (lf 7527172394363048755240) (lf 4094058517) (lf 4094058517)) (node (lf 974919) (lf 140749837500424) (lf 974919) (lf 974919)) (node (lf 1693419988264583256) (lf 114361961283646) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 119309428072601) (lf 7379382255796850196496) (lf 119309428072601) (lf 119309428072601)) (node (lf 516127) (lf 8265042170506912530496) (lf 516127) (lf 516127)) (node (lf 23623114840) (lf 1071946878649925644) (lf 23623114840) (lf 23623114840)) (node (lf 3178789) (lf 9003056033251550101540) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 129756331606064) (lf 1409359877)) (node (lf 10846928731713944436742) (lf 6715389545532692463640) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119310502109321) (lf 122607895887910) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388457) (lf 855785093800116238) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885804043) (lf 774702701744513048) (lf 1062957271447273532) (lf 2885804043)) (node (lf 33538124849165) (lf 7379517371482252951582) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595529) (lf 114359947821064) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 747687708834709540) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677893637) (lf 864791194952532022) (lf 1677893637) (lf 1677893637)) (node (lf 135802102669491) (lf 7600878308063751618604) (lf 135802102669491) (lf 135802102669491)) (node (lf 1630359) (lf 1153029265873731592) (lf 1630359) (lf 1630359)) (node (lf 25636552766) (lf 7231871364596804927524) (lf 25636552766) (lf 25636552766))) (node (node (lf 10671579275) (lf 711647914015047696) (lf 10671579275) (lf 10671579275)) (node (lf 141300197744801) (lf 1008911877701107776) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876163) (lf 104457765781516) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 1044936279760633894) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006706695) (lf 3441009) (lf 855781789896507442) (lf 1006706695)) (node (lf 22542605918217) (lf 7379562404179991855128) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 122608298688574) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 738678309751390228) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 756691601501478942) (lf 1153029269497610302) (lf 1171471)) (node (lf 16040583335) (lf 8855337962174994251806) (lf 16040583335) (lf 16040583335)) (node (lf 8265082710607389065360) (lf 747672308155727880) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419314385) (lf 93469226270762) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691192343) (lf 954870336271843392) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 8265060173910305767468) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368537) (lf 114358738862092) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 1098968476816900132) (lf 3350935) (lf 3350935))) (node (node (lf 88521357582479) (lf 8855211853688846254096) (lf 88521357582479) (lf 88521357582479)) (node (lf 55530505183301) (lf 1080976068808933452) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258149) (lf 134152767569932) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 1044928579018031146) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13745036271623) (lf 3383707) (lf 107764488110140) (lf 13745036271623)) (node (lf 101716168319113) (lf 8855355973274968883224) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601153036) (lf 765686706262343688) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177963) (lf 765693303735009300) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671480971) (lf 954852741804097566) (lf 1071986467645800556) (lf 10671480971)) (node (lf 62125695639569) (lf 7084324435803647606824) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762974708232082422267924) (lf 1044909887320358920) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528306045013) (lf 855781796473192498) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573011789929414664) (lf 112163273244748) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3422904347) (lf 864791192066850870) (lf 3422904347) (lf 3422904347)) (node (lf 1728667) (lf 104464342564876) (lf 1728667) (lf 1728667)) (node (lf 3293455) (lf 114360215633956) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454623) (lf 7822338300747308433424) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 116012436488200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 129756331606028) (lf 15369543845) (lf 15369543845)) (node (lf 3440973) (lf 140751448391722) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 127550328635440) (lf 1597573)) (node (lf 1351717) (lf 8264852997332330070040) (lf 1351717) (lf 1351717)) (node (lf 12101460469257547055112) (lf 1004393987374891044) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66527500738601) (lf 936838891976294414) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 92919001391241) (lf 900827137522073616) (lf 1062977067757174888) (lf 92919001391241)) (node (lf 33538124898341) (lf 8855193846986918133790) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967695) (lf 1152999579059339272) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960527) (lf 114359141892116) (lf 7449960527) (lf 7449960527))) (node (node (lf 87970662170760) (lf 864785690951942188) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852154901) (lf 7600977385056530694184) (lf 7852154901) (lf 7852154901)) (node (lf 1777875) (lf 1044909887320457224) (lf 1777875) (lf 1777875)) (node (lf 2056435) (lf 1062957274937262148) (lf 2056435) (lf 2056435))) (node (node (lf 7969822190145161576596) (lf 8855121781696298680336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575583) (lf 7822338327135587500096) (lf 12953575583) (lf 12953575583)) (node (lf 141302345375905) (lf 93461709930508) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326245) (lf 1153055656032239652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 1062977062656868400) (lf 4630618117)) (node (lf 12282306727) (lf 7600833261072361553944) (lf 12282306727) (lf 12282306727)) (node (lf 128107132035209) (lf 14966784048) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461608) (lf 114358739238926) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476885643) (lf 864780748853870616) (lf 129756331606076) (lf 11476885643)) (node (lf 130303739125925) (lf 8264961087021922041886) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595473) (lf 1098966279136378888) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657386792662171696) (lf 101166076919844) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10268876947) (lf 954870335600754742) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 7379562415175108132908) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 1098992667415445512) (lf 6510288981) (lf 6510288981)) (node (lf 17248952545) (lf 765702099828031524) (lf 17248952545) (lf 17248952545))) (node (node (lf 1310874) (lf 7527028265980833103888) (lf 1310874) (lf 1310874)) (node (lf 1153027620231119008) (lf 927851482454802504) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892547) (lf 129749620228108) (lf 1892547) (lf 1892547)) (node (lf 3309873) (lf 1044926379994873894) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 1098976173398392882) (lf 4765048839)) (node (lf 57727112241161) (lf 8265006119719660945432) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 127558315606120) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 855771900063236116) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794827) (lf 774708756708950046) (lf 1153049060707205182) (lf 43432789794827)) (node (lf 130854635782310) (lf 8855355976573503766558) (lf 130854635782310) (lf 130854635782310)) (node (lf 8855446076609772716176) (lf 8560036922513145774088) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1153054011731804368) (lf 12349341744) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10268893331) (lf 1080971125838446656) (lf 10268893331) (lf 10268893331)) (node (lf 105565532897448) (lf 927836089292013612) (lf 105565532897448) (lf 105565532897448)) (node (lf 1008925627771322520) (lf 81367081844748) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178761) (lf 7010564478907416199204) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104918) (lf 8264961079325340647440) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 8855446078252865290324) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 13959135244) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 828760199379959850) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 130854232637500) (lf 40133852274697)) (node (lf 828755251310133384) (lf 8855364980474223640600) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130305886871749) (lf 855758700151930888) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 81367887380500) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124955783) (lf 1080953531370700830) (lf 1153051262549065832) (lf 113810124955783)) (node (lf 11216124826914660876304) (lf 774711502937882664) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134704470204565) (lf 828760197098258440) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 104465953980478) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261056275853246472) (lf 1008922875703066708) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 532541) (lf 8265060179407863906358) (lf 532541) (lf 532541)) (node (lf 1126021966727823514) (lf 130852622024716) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3375385) (lf 140748494700580) (lf 3375385) (lf 3375385))) (node (node (lf 12953329809) (lf 7822347307946563190800) (lf 12953329809) (lf 12953329809)) (node (lf 6912860231) (lf 116009482878988) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 1062977062656868364) (lf 7047274535) (lf 7047274535)) (node (lf 3440975) (lf 114361155076144) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 17180360752) (lf 1597575)) (node (lf 125905692598437) (lf 7084306412609045069848) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614661) (lf 122607895871524) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 78069352497166) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6198790635083801870468) (lf 1008885487811190800) (lf 140753327554668) (lf 6198790635083801870468)) (node (lf 59927477723179) (lf 7379472335485979164702) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297806) (lf 738678308946083848) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 140747420958740) (lf 16175194347) (lf 16175194347))) (node (node (lf 114359947894920) (lf 918841537910636588) (lf 114359947894920) (lf 114359947894920)) (node (lf 7852040213) (lf 918826691014000680) (lf 7852040213) (lf 7852040213)) (node (lf 1777815) (lf 7231979435594699227144) (lf 1777815) (lf 1777815)) (node (lf 16846332141) (lf 17181573280) (lf 16846332141) (lf 16846332141))) (node (node (lf 1269787) (lf 6715326490739862650896) (lf 1269787) (lf 1269787)) (node (lf 35738356260913) (lf 7822347334334842257472) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564843680) (lf 882798990016725004) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309863) (lf 1044926379994775590) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 140753863868464) (lf 10000343173)) (node (lf 127005875314855) (lf 774702706844860440) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262138234951729288) (lf 127557509644336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992018976014504) (lf 1153025967741452302) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42332338626565) (lf 918841536568459288) (lf 1071984262045827132) (lf 42332338626565)) (node (lf 15839109284) (lf 7527136360068471586846) (lf 15839109284) (lf 15839109284)) (node (lf 132506252353741) (lf 828752500516749320) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363565) (lf 114360216453156) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295441557) (lf 900825483422728227) (lf 14295441557) (lf 14295441557)) (node (lf 105015642742935) (lf 8265006130714777223212) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 1153051256106614792) (lf 6510288969) (lf 6510288969)) (node (lf 141303352131776) (lf 801730896981262372) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1288046537603203086) (lf 8855193839290336739344) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 565315) (lf 1008916275747618888) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 855781789896425484) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 936856485773213734) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 8781505960878864318514) (lf 13355786375)) (node (lf 57727649128457) (lf 7600959361861928157208) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710789) (lf 17181597756) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722662989) (lf 6567779561946705330196) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 87420906365067) (lf 819741998096760862) (lf 1153055657777070142) (lf 87420906365067)) (node (lf 35737416605737) (lf 927828392710619166) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 765686707470549000) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 13959954480) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 1008916280780783688) (lf 10671546515) (lf 10671546515)) (node (lf 4228358195) (lf 1008900882584829996) (lf 4228358195) (lf 4228358195)) (node (lf 679963) (lf 114359141564428) (lf 679963) (lf 679963)) (node (lf 3326217) (lf 101166076100644) (lf 3326217) (lf 3326217))) (node (node (lf 10805829785) (lf 7600923328666862616592) (lf 10805829785) (lf 10805829785)) (node (lf 125907571875973) (lf 950349690455752712) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 134148203708428) (lf 16443580645) (lf 16443580645)) (node (lf 3375433) (lf 1098979475557613610) (lf 3375433) (lf 3375433)))) (node (node (node (lf 79791760605864921497911300) (lf 878285499884830736) (lf 114361961480254) (lf 79791760605864921497911300)) (node (lf 1044936279962452104) (lf 954846691940007960) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 129756332400842) (lf 140746615259144) (lf 129756332400842) (lf 129756332400842)) (node (lf 16175177933) (lf 828760197903564820) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 86869472206878) (lf 1187857) (lf 1187857)) (node (lf 450611) (lf 819747499211669544) (lf 450611) (lf 450611)) (node (lf 9002984002601856041108) (lf 101164197052424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 130854233047150) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462601) (lf 1080987068958376032) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592311) (lf 8855392018564662329398) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 765702099425329164) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 1153025969217847332) (lf 3490073) (lf 3490073))) (node (node (lf 123705863905425) (lf 8855391997673941401616) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503794375) (lf 14965669900) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 140753863868428) (lf 15638257863) (lf 15638257863)) (node (lf 3375445) (lf 12348522544) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 129754720993328) (lf 90117)) (node (lf 319523) (lf 6346391613663047041048) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 14161281072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 101165808336910) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370119) (lf 774698305241579536) (lf 114362364133444) (lf 110511187370119)) (node (lf 129204227498123) (lf 6715371534432717832222) (lf 129204227498123) (lf 129204227498123)) (node (lf 1504262753983479878) (lf 6567680476157833232392) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 130307497500845) (lf 1153019371074240532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1224988445433233416) (lf 878307491728326696) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1089971177395601554) (lf 8265006128515753967656) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 1062950676256882696) (lf 729111) (lf 729111)) (node (lf 135805928259766) (lf 129753110380604) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119307280490633) (lf 6198790635077291409424) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 7527172407557188288576) (lf 4362592287) (lf 4362592287)) (node (lf 193520556802136) (lf 114360215437324) (lf 193520556802136) (lf 193520556802136)) (node (lf 3473695) (lf 1071971071530221604) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 1062957271447273520) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 8264898033328603856920) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035269) (lf 1062972118612672548) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 140747018207246) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793767399556) (lf 79172890812432) (lf 1098982770468175932) (lf 7379454317793767399556)) (node (lf 33538393350157) (lf 8855211861385427648542) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178595533) (lf 87970057519112) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080995317913796814) (lf 1153051256911921172) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013723795) (lf 1080971124496269356) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 7084369473998944649260) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023647) (lf 1153025967338799112) (lf 2023647) (lf 2023647)) (node (lf 16779215084) (lf 140753864228980) (lf 16779215084) (lf 16779215084))) (node (node (lf 1269907) (lf 7822131135164449013776) (lf 1269907) (lf 1269907)) (node (lf 175926223011888) (lf 8855392024062220468288) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892581) (lf 97859890708492) (lf 1892581) (lf 1892581)) (node (lf 3195179) (lf 101166210318374) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 1071957878330212402) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 8264961083723387158552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181279307) (lf 122607492366386) (lf 7181279307) (lf 7181279307)) (node (lf 13355938164705535279146) (lf 140751448162318) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9887797121270329483274) (lf 1008913529116033048) (lf 140753461166140) (lf 9887797121270329483274)) (node (lf 16040583339) (lf 864777997927317534) (lf 16040583339) (lf 16040583339)) (node (lf 132505178546321) (lf 8560027915313891016712) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347177) (lf 140748629737510) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910035) (lf 918841539252813888) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651826838) (lf 8855337969871575646252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 801718802353078284) (lf 8120901657) (lf 8120901657)) (node (lf 3252619) (lf 114360215535652) (lf 3252619) (lf 3252619))) (node (node (lf 88521357615255) (lf 7527046280379342618640) (lf 88521357615255) (lf 88521357615255)) (node (lf 1663171) (lf 954875279242330188) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 13960151052) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 93462515286058) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 1153052358436831282) (lf 13356032135)) (node (lf 128104447402149) (lf 7600977376260437671960) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601153092) (lf 639585914816921608) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429734148749316948012) (lf 8560027921910960783380) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10671497359) (lf 900827138461597726) (lf 1071984268622545000) (lf 10671497359)) (node (lf 62125695672337) (lf 1008893186003435550) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 74770817613832) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 17181179952) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 1008918479804039244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228276267) (lf 7822284278442500816950) (lf 4228276267) (lf 4228276267)) (node (lf 1826971) (lf 10737811468) (lf 1826971) (lf 1826971)) (node (lf 3326221) (lf 1098979475154960420) (lf 3326221) (lf 3326221))) (node (node (lf 123705863954585) (lf 7527172381168909221904) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 101164197240840) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1062957271447273484) (lf 15906676901) (lf 15906676901)) (node (lf 3539273) (lf 1098971775351881770) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 104457765879856) (lf 1138821)) (node (lf 1368227) (lf 7526983234382605828120) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 14161674400) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 6125057700878335901710) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 110510650499205) (lf 864770297789153296) (lf 129756332228716) (lf 110510650499205)) (node (lf 33538393350187) (lf 7600815249972386922526) (lf 33538393350187) (lf 33538393350187)) (node (lf 12322920480632667160590) (lf 936826796945555464) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211051) (lf 1098979474081218580) (lf 7584211051) (lf 7584211051))) (node (node (lf 114908697059465) (lf 819749701120606252) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852236851) (lf 8265042157312772997160) (lf 7852236851) (lf 7852236851)) (node (lf 581655) (lf 855758700152324104) (lf 581655) (lf 581655)) (node (lf 13872496543863466164312) (lf 1098982773421408318) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 119309428007049) (lf 7526956208386795044880) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 8855337980866691924032) (lf 4228309023) (lf 4228309023)) (node (lf 141302345441489) (lf 140748494503948) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195173) (lf 1153049058962374692) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 130855843250224) (lf 2483101701)) (node (lf 10847144912192706764834) (lf 7084324427007554584600) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595131529) (lf 1044957720237375526) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 114361558482958) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403045515) (lf 774708756306296856) (lf 1071964470836232252) (lf 10403045515)) (node (lf 59927477723173) (lf 7527091324072197799966) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858284177) (lf 1044923083607834632) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913457) (lf 765702107344224292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46730922074117) (lf 878307492667850806) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015777091751) (lf 7822239236948668891180) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023575) (lf 1044949471886901256) (lf 2023575) (lf 2023575)) (node (lf 25636487230) (lf 936839992964333604) (lf 25636487230) (lf 25636487230))) (node (node (lf 10805797013) (lf 6346436645261274316816) (lf 10805797013) (lf 10805797013)) (node (lf 141300197695649) (lf 1080969471739166784) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876131) (lf 107756703318028) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 1062950678270148646) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 114361155158066) (lf 2617319431)) (node (lf 57727112241189) (lf 7527136356769936703512) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 13960151123) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 801728704534691860) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204103) (lf 756694358199435294) (lf 1062963874020294718) (lf 17043571204103)) (node (lf 16040386703) (lf 900806794946347038) (lf 16040386703) (lf 16040386703)) (node (lf 8855378520966094717072) (lf 828753600028393480) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153054011731837160) (lf 855777398426681386) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2080563219) (lf 1008911880586788928) (lf 2080563219) (lf 2080563219)) (node (lf 101717107875993) (lf 8855355984270085161004) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272265) (lf 1071934784021839884) (lf 15101272265) (lf 15101272265)) (node (lf 3482023) (lf 140748494602276) (lf 3482023) (lf 3482023))) (node (node (lf 105014166282383) (lf 774698308798349328) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 8265096221399022469198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 17181376524) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 1062942977795948586) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852209159) (lf 3408255) (lf 13960151100) (lf 40133852209159)) (node (lf 128105521160357) (lf 918817894920978456) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285601103884) (lf 74770012012552) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057873069) (lf 828755799856988180) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124955787) (lf 954870333990141982) (lf 140753327751276) (lf 113810124955787)) (node (lf 62126769446929) (lf 7379472340983537303592) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704738771141) (lf 1062924286098276360) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131109) (lf 1098976176351641650) (lf 8121131109) (lf 8121131109))) (node (node (lf 1261056275853262868) (lf 954876383787122766) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1414164371881738266) (lf 8855337975369133785142) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 2056395) (lf 13959954444) (lf 2056395) (lf 2056395)) (node (lf 3375377) (lf 1044925280483246116) (lf 3375377) (lf 3375377))) (node (node (lf 10805780625) (lf 8265060158517142978576) (lf 10805780625) (lf 10805780625)) (node (lf 1630279) (lf 122609506254856) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 130855843250188) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457357) (lf 101167015542832) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 129749620326448) (lf 1138823)) (node (lf 3020234789) (lf 8855148807692109463576) (lf 3020234789) (lf 3020234789)) (node (lf 99135754527523827993837576) (lf 116009482977316) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642313) (lf 8781388847497343172622) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110511187435657) (lf 918813493921603600) (lf 140753059119208) (lf 110511187435657)) (node (lf 24741897609229) (lf 756691606870229022) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 666607514862911496) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449927759) (lf 1044916484390223892) (lf 7449927759) (lf 7449927759))) (node (node (lf 114358941237384) (lf 878307491996762156) (lf 114358941237384) (lf 114358941237384)) (node (lf 4093943829) (lf 7822338313941447966760) (lf 4093943829) (lf 4093943829)) (node (lf 1827033) (lf 1062924286098374664) (lf 1827033) (lf 1827033)) (node (lf 2056427) (lf 140750643003460) (lf 2056427) (lf 2056427))) (node (node (lf 7969822186296669536392) (lf 684626316250775568) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 8265060184905422045248) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564909264) (lf 801734195516096524) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162407) (lf 101166210220070) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 140753058463792) (lf 2483200005)) (node (lf 11342766215) (lf 7822194189957278826520) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443769540) (lf 14160461872) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 1062927584633257998) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624500363) (lf 878307490654584856) (lf 130855843250236) (lf 13624500363)) (node (lf 11611226276) (lf 8855256897381701435422) (lf 11611226276) (lf 11611226276)) (node (lf 123709085556937) (lf 140748226887688) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662138928) (lf 90170691387428) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117108257235091) (lf 1008906383028650038) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669479) (lf 7527136367765052981292) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 140751448113160) (lf 5973385289) (lf 5973385289)) (node (lf 17248952513) (lf 828755800930730020) (lf 17248952513) (lf 17248952513))) (node (node (lf 1261716) (lf 7600815242275805528080) (lf 1261716) (lf 1261716)) (node (lf 140750441922720) (lf 8265096218100487585864) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892515) (lf 134148203610124) (lf 1892515) (lf 1892515)) (node (lf 3326257) (lf 1062940778772791334) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 140749434224690) (lf 9597689991)) (node (lf 26940786647049) (lf 8855301930079440338968) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772246155) (lf 129757338239036) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 114359947919380) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961376916589078724614) (lf 878296495940796446) (lf 9003074061943710777406) (lf 9961376916589078724614)) (node (lf 130853293572238) (lf 918821193455861790) (lf 130853293572238) (lf 130853293572238)) (node (lf 696403) (lf 1153012773199069192) (lf 696403) (lf 696403)) (node (lf 1153054011597586640) (lf 10737909808) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10671562903) (lf 107215269593152) (lf 10671562903) (lf 10671562903)) (node (lf 105565532897432) (lf 8265096202707324796972) (lf 105565532897432) (lf 105565532897432)) (node (lf 761931) (lf 101165002031116) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 936846590034198564) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843104910) (lf 819734305072136208) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 1008922872817385556) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 127550328635404) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 1153019372550635562) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 134152767569980) (lf 40134926016521)) (node (lf 1044936279962468516) (lf 927825094175735832) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323589) (lf 882780298318807048) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177957) (lf 855765297221992468) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706439) (lf 1080971123556745246) (lf 1153052362060709992) (lf 13892706439)) (node (lf 11216124835161333628944) (lf 7084369471799921393704) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1098997070630109380) (lf 7010564463514253410312) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 134706416615636) (lf 13960151200) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88520954929301) (lf 1008922877850550356) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362575917) (lf 8855355989767643299894) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 134151156957196) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 8560145024297365651492) (lf 3408153) (lf 3408153))) (node (node (lf 15100813457) (lf 8855364976076177129488) (lf 15100813457) (lf 15100813457)) (node (lf 5302181895) (lf 122606552645644) (lf 5302181895) (lf 5302181895)) (node (lf 7449927719) (lf 140753058463756) (lf 7449927719) (lf 7449927719)) (node (lf 3457359) (lf 1044932977064558640) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1062953972912341040) (lf 1204363)) (node (lf 125905692565637) (lf 7379454317788934766616) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 116009483075620) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 855761998687109134) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7379382255801213173892) (lf 1008913528579162128) (lf 140753864425588) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 7527046288075924013086) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 747685508200841224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 1153025968144105492) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 927836092177694764) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 927833890268758056) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 936853185225015304) (lf 1728711) (lf 1728711)) (node (lf 17248985325) (lf 1062977066146562152) (lf 17248985325) (lf 17248985325))) (node (node (lf 2080595987) (lf 7084261372214724771856) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047702576) (lf 8265069192104676802624) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876645) (lf 1044928579017981964) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 1062940778772693030) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 101167015624754) (lf 11074084997)) (node (lf 127004935774343) (lf 7084369463003828371480) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443769480) (lf 127558314950704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 8781532962685419290638) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217707533) (lf 927848735823216664) (lf 140753058463804) (lf 42334217707533)) (node (lf 12819194023) (lf 7600923336363444011038) (lf 12819194023) (lf 12819194023)) (node (lf 123709085556881) (lf 738665109706276872) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107217) (lf 1071946882005975076) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108257235077) (lf 900825489529700416) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 8855301941074556616748) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967257) (lf 87970459795468) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 101166076002340) (lf 3162371) (lf 3162371))) (node (node (lf 1288063580369010710) (lf 756683910288834576) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 581699) (lf 1080973869785677896) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1098976173398310924) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 1153029267886997542) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134610055) (lf 3473785) (lf 9002866889763781591090) (lf 10134610055)) (node (lf 10920688686960707141640) (lf 7822320290746845429784) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 42336231399437) (lf 17181696060) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 828752501322055700) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956875) (lf 878301993499017246) (lf 1071971073677705284) (lf 9731956875)) (node (lf 26941055115281) (lf 8265096195010743402526) (lf 26941055115281) (lf 26941055115281)) (node (lf 1990867) (lf 936842190108573704) (lf 1990867) (lf 1990867)) (node (lf 16846348531) (lf 127554087092272) (lf 16846348531) (lf 16846348531))) (node (node (lf 12282159251) (lf 109964249989192) (lf 12282159251) (lf 12282159251)) (node (lf 4228358187) (lf 1080958476622889004) (lf 4228358187) (lf 4228358187)) (node (lf 614427) (lf 1098959680723648524) (lf 614427) (lf 614427)) (node (lf 3178765) (lf 114361558663204) (lf 3178765) (lf 3178765))) (node (node (lf 10805829777) (lf 7822284257551779889168) (lf 10805829777) (lf 10805829777)) (node (lf 125908377247941) (lf 1004392885984198664) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 17180360716) (lf 15638241477) (lf 15638241477)) (node (lf 3408201) (lf 882798990016872490) (lf 3408201) (lf 3408201)))) (node (node (node (lf 84122371432583) (lf 711647910458277904) (lf 1044939579503476798) (lf 84122371432583)) (node (lf 1400875) (lf 8855446045267516456984) (lf 1400875) (lf 1400875)) (node (lf 129756131049668) (lf 720654014831771656) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175177901) (lf 801722101559345172) (lf 16175177901) (lf 16175177901))) (node (node (lf 9346855575561) (lf 107212987891742) (lf 9346855575561) (lf 9346855575561)) (node (lf 942131) (lf 7379562412976084877352) (lf 942131) (lf 942131)) (node (lf 1098995421161226388) (lf 855785093397463048) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974963) (lf 134152767930484) (lf 974963) (lf 974963))) (node (node (lf 88520954912905) (lf 123156242038880) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362592287) (lf 954863184614424630) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 90163174998028) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 936856485638996004) (lf 3522841) (lf 3522841))) (node (node (lf 123708011454617) (lf 954842293893496848) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512007) (lf 14160461836) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 936830095883141134) (lf 15638257831) (lf 15638257831)) (node (lf 3391829) (lf 104465953177648) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 130854232637488) (lf 90119)) (node (lf 352291) (lf 6715326495137909162008) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 14966587452) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 87970460172302) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261111943) (lf 819734301515366416) (lf 1071964475802632260) (lf 110512261111943)) (node (lf 1053936882281627786) (lf 7084306415907579953182) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1504245711217672206) (lf 828740405888663560) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 15906480301) (lf 101165002358804) (lf 15906480301) (lf 15906480301))) (node (node (lf 1225005488064806920) (lf 927848736896958504) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 133052920774802) (lf 8855301938875533361192) (lf 133052920774802) (lf 133052920774802)) (node (lf 680007) (lf 1071957875511640072) (lf 680007) (lf 680007)) (node (lf 13872496543863466164312) (lf 134151156957244) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 119309428007061) (lf 6346364587667236257808) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 7600959383852160712768) (lf 4228309023) (lf 4228309023)) (node (lf 193520556802136) (lf 1044925280483049484) (lf 193520556802136) (lf 193520556802136)) (node (lf 3490079) (lf 1098992669294493732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3228003) (lf 140750642249776) (lf 1089541)) (node (lf 1026915284114751620) (lf 8855193843688383250456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 1099000915631702052) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 1153019370671587342) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1006739467) (lf 107212048367632) (lf 140750239547452) (lf 1006739467)) (node (lf 59927477755949) (lf 774706005379743774) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858316945) (lf 855771899257929736) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 1153052356423565332) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 94568939716652) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 7379517379178834346028) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 936856483759947784) (lf 1826967) (lf 1826967)) (node (lf 17181868268) (lf 747687701318516772) (lf 17181868268) (lf 17181868268))) (node (node (lf 1269899) (lf 8264852992934283558928) (lf 1269899) (lf 1269899)) (node (lf 106115691389089) (lf 954868682172563520) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925349) (lf 12348424204) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 855785095410728998) (lf 3244331) (lf 3244331)))) (node (node (node (lf 882795696851320965) (lf 3211631) (lf 1098979476094484530) (lf 882795696851320965)) (node (lf 1384489) (lf 8855256894083166552088) (lf 1384489) (lf 1384489)) (node (lf 5167996939) (lf 1099000916571226162) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 8781695092272004923406) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270128132100) (lf 1080971123154092056) (lf 140753863868476) (lf 9887797121270128132100)) (node (lf 16040419471) (lf 7822320294045380313118) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353681) (lf 8781388844198808289288) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 93469226172458) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080579607) (lf 927848738507571264) (lf 2080579607) (lf 2080579607)) (node (lf 9076653868811560468630) (lf 900814491527741484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 78069352218636) (lf 15101272277) (lf 15101272277)) (node (lf 3293443) (lf 1044925280483147812) (lf 3293443) (lf 3293443))) (node (node (lf 88521357615247) (lf 7600833256674315042832) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 8855446073854818779212) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 129754720993292) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 882798990016774186) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 1153055656971763762) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 7822338305145354944536) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249052438445024641036) (lf 87970057125896) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429720636300764741676) (lf 9002749779680795328532) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113810124972175) (lf 918841536971112478) (lf 1099005866386817128) (lf 113810124972175)) (node (lf 35737416572945) (lf 1080950780041494558) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762089264516544363790356) (lf 855758700152225800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306159701) (lf 101167016443954) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1253401) (lf 1080976073842098252) (lf 1253401) (lf 1253401)) (node (lf 4228276251) (lf 8265006136212335362102) (lf 4228276251) (lf 4228276251)) (node (lf 1728715) (lf 12349341708) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 140749837729828) (lf 3162383) (lf 3162383))) (node (node (lf 106113677910161) (lf 7822320286348798918672) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412634141899923931268) (lf 122607895642120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1098986069003108364) (lf 16443547845) (lf 16443547845)) (node (lf 3375437) (lf 140748897353770) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 107756703416368) (lf 1204357)) (node (lf 1400995) (lf 7600770210677578252312) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 14966980768) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 738668407435853838) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92919001325701) (lf 878307490117713936) (lf 134154378739828) (lf 92919001325701)) (node (lf 26941055131661) (lf 7822176178857304195102) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858300615) (lf 8781289765007005958152) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856929871) (lf 140749837598740) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114909770817679) (lf 864785690750451747) (lf 114909770817679) (lf 114909770817679)) (node (lf 3422855189) (lf 8855337967672552390696) (lf 3422855189) (lf 3422855189)) (node (lf 974871) (lf 882780298319200264) (lf 974871) (lf 974871)) (node (lf 1693419988264484952) (lf 140750240350270) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6789122479188201341064) (lf 7822104113566684741648) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575607) (lf 900825486644019264) (lf 12953575607) (lf 12953575607)) (node (lf 123709622460577) (lf 91263491948556) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227941) (lf 1153051257985663012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 134154378182704) (lf 4630585349)) (node (lf 10847144904496058220550) (lf 7379472332187444281368) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668971721) (lf 122606955397162) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789159081) (lf 1062950676659535886) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 774702703288090648) (lf 140750642249788) (lf 11476787339)) (node (lf 59926403915789) (lf 7600878300367170224158) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353743) (lf 1062937482117349384) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 90170691289124) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704458261) (lf 918841538581725238) (lf 5704458261) (lf 5704458261)) (node (lf 105015777091735) (lf 8264961094718503436332) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002143725928598) (lf 1062963870396416008) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 210014640652350) (lf 8560036937906308562980) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10738679956) (lf 7084306408210998558736) (lf 10738679956) (lf 10738679956)) (node (lf 106115624272032) (lf 7822338331533634011208) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925351) (lf 13959036940) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 855775192826740774) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 1044932977064640562) (lf 4764803079)) (node (lf 26940786663433) (lf 7600923333064909127704) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 14966980792) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 101165808386068) (lf 16846282987) (lf 16846282987))) (node (node (lf 43431850270727) (lf 756691603313459230) (lf 140751448555582) (lf 43431850270727)) (node (lf 16040583311) (lf 7822338308443889827870) (lf 16040583311) (lf 16040583311)) (node (lf 8855446076609906966672) (lf 747672308961034248) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919587536) (lf 1062942981286101034) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080563207) (lf 1008913531800387648) (lf 2080563207) (lf 2080563207)) (node (lf 106115288604825) (lf 918828890037256236) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272217) (lf 140747017928716) (lf 15101272217) (lf 15101272217)) (node (lf 3514795) (lf 828760198977306660) (lf 3514795) (lf 3514795))) (node (node (lf 105014032031887) (lf 7084369458605781860368) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 1008919574282502222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 104457765879820) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 1098971775351783466) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 127555697705020) (lf 13745036271621)) (node (lf 128104447385737) (lf 7822347312344609701912) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 101164196659208) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 765693304540315668) (lf 15906726093) (lf 15906726093))) (node (node (lf 13892706443) (lf 1008895937332641822) (lf 140753461969006) (lf 13892706443)) (node (lf 11215908654132547092496) (lf 7822194198753371848744) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311307415701) (lf 1098953083654111240) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131093) (lf 140749435043890) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330573011789929414664) (lf 1008919579315667022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1414164371881672730) (lf 900819989085880374) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 1663131) (lf 127554087092236) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 1062939679261163556) (lf 3522833) (lf 3522833))) (node (node (lf 12953329817) (lf 8855355968876922372112) (lf 12953329817) (lf 12953329817)) (node (lf 5302198343) (lf 1044951121154342920) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 134154378182668) (lf 7449944167) (lf 7449944167)) (node (lf 3359055) (lf 97860561813552) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 130849266171952) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 711652312061558808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532535098123534344) (lf 122606552743972) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642281) (lf 7231871352502177021966) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261177481) (lf 918841536031588368) (lf 1071986466035187820) (lf 110512261177481)) (node (lf 59926403964965) (lf 6715389548831227346974) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 7010429355525432049672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666995278) (lf 1062930883168141332) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114359947894926) (lf 900827139401121836) (lf 114359947894926) (lf 114359947894926)) (node (lf 7852236837) (lf 8265060171711282511912) (lf 7852236837) (lf 7852236837)) (node (lf 1777863) (lf 1071931485487333384) (lf 1777863) (lf 1777863)) (node (lf 17249034485) (lf 127557308776552) (lf 17249034485) (lf 17249034485))) (node (node (lf 7969822190145161576584) (lf 6198817656675055681552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105565935550622) (lf 8855355995265201438784) (lf 105565935550622) (lf 105565935550622)) (node (lf 1013431976446263456) (lf 101166478606348) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211559) (lf 91263492030502) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 140753326932016) (lf 4630683653)) (node (lf 15503532199) (lf 8264916047727113371672) (lf 15503532199) (lf 15503532199)) (node (lf 7969930299079227113608) (lf 14965768240) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 140747018305550) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 909820593553129611) (lf 900827138058944536) (lf 17181573180) (lf 909820593553129611)) (node (lf 15839109290) (lf 819742001653530654) (lf 15839109290) (lf 15839109290)) (node (lf 132505178579145) (lf 6125057697579801018376) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792527921200) (lf 855774099891798052) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14295408787) (lf 1008913531129298998) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322675) (lf 7600923344060025405484) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901717) (lf 8781695088973470040072) (lf 8120901717) (lf 8120901717)) (node (lf 17248821441) (lf 765702100633337892) (lf 17248821441) (lf 17248821441))) (node (node (lf 1310868) (lf 7822176171160722800656) (lf 1310868) (lf 1310868)) (node (lf 140750441873568) (lf 8855392028460266979400) (lf 140750441873568) (lf 140750441873568)) (node (lf 1990891) (lf 17180262412) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 140748628918310) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 8560145031993947045938) (lf 10134560903)) (node (lf 57727649128485) (lf 864774699392434200) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 134155384815676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 140748226986004) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 819741997224189982) (lf 1153051259730493502) (lf 9961593089371192508422)) (node (lf 130854635782286) (lf 8265069173412979130398) (lf 130854635782286) (lf 130854635782286)) (node (lf 680003) (lf 765686706665242632) (lf 680003) (lf 680003)) (node (lf 7852679219) (lf 104464342564912) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 918844288233209928) (lf 10268893319) (lf 10268893319)) (node (lf 101717040758936) (lf 8855392013067104190508) (lf 101717040758936) (lf 101717040758936)) (node (lf 761883) (lf 81367887151116) (lf 761883) (lf 761883)) (node (lf 3227913) (lf 9002812838871671652388) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627843072142) (lf 7379562399781945344016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 1080980466855444564) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 129749620326412) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 101166478753834) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926082057) (lf 107215269134371) (lf 17181376572) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 8265096191712208519192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062963875027697860) (lf 114358336192520) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823949) (lf 114359141793812) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892837519) (lf 86869471944734) (lf 1153055660595642472) (lf 13892837519)) (node (lf 91882494649641645356941328) (lf 7822239234749645635624) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 972894631594852500) (lf 936846588155150344) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 127555698163816) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 1080980471888609364) (lf 101715094462613) (lf 101715094462613)) (node (lf 499757) (lf 918834387595395126) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 17181179916) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 8707718976887310499876) (lf 3424537) (lf 3424537))) (node (node (lf 15101075617) (lf 927820696129224720) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 122606955347980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 140753326931980) (lf 16040927463) (lf 16040927463)) (node (lf 3490127) (lf 1098976173398310960) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1098982770468175920) (lf 1335435)) (node (lf 774711505958748292) (lf 7527028270378879615000) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 110514274869385) (lf 122606552842276) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820840) (lf 882783596853985294) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7379454313395251101828) (lf 1080943082922860560) (lf 882809985133166652) (lf 7379454313395251101828)) (node (lf 33538393350181) (lf 7600833264370896437278) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092016033906830) (lf 765699906710355976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 1071971070456479764) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 927848737165393964) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 8265096200508301541416) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023635) (lf 8560145008904202862600) (lf 2023635) (lf 2023635)) (node (lf 140754267570412) (lf 1071984265401319528) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 253979) (lf 7379409277394614468624) (lf 253979) (lf 253979)) (node (lf 175926223028284) (lf 8855365002464456196160) (lf 175926223028284) (lf 175926223028284)) (node (lf 876647) (lf 1062942977795899404) (lf 876647) (lf 876647)) (node (lf 3424553) (lf 140748628820006) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 855785096216035378) (lf 13221568645)) (node (lf 12282290311) (lf 7379517368183718068248) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443753096) (lf 129757338239024) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 1153029266276384782) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652990688889487364) (lf 1008889885857439768) (lf 1071986461069115452) (lf 9887652990688889487364)) (node (lf 11476983951) (lf 7822284265248361283614) (lf 11476983951) (lf 11476983951)) (node (lf 132505178579089) (lf 7010501413119470108680) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363561) (lf 1098968479770247204) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 900825483422752832) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 864785694508711980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 738668406630367244) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 90163980402724) (lf 3187075) (lf 3187075))) (node (node (lf 1288063580369010702) (lf 6715389541134645952528) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 614467) (lf 7822347340931912024140) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 140749434142732) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 140751448358950) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 1153025970157371442) (lf 11208351879)) (node (lf 10920940892388331913224) (lf 8265042148516679974936) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 59929625468997) (lf 140751649882174) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429734148749317144652) (lf 738671706776043540) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 87420906365063) (lf 864780749256523806) (lf 140751448604740) (lf 87420906365063)) (node (lf 62125695672361) (lf 8855392005370522796062) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728659) (lf 1153014972222357512) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 129753110380592) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 954875282128011340) (lf 10671546503) (lf 10671546503)) (node (lf 4228358171) (lf 7379562420672666271798) (lf 4228358171) (lf 4228358171)) (node (lf 1558296054108602394) (lf 90170691190796) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3195149) (lf 1044936279626416164) (lf 3195149) (lf 3195149))) (node (node (lf 12953329823) (lf 8265006115321614434320) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 1004393985495842824) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 114361960480780) (lf 15638241445) (lf 15638241445)) (node (lf 3424585) (lf 114360618287146) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92918464454791) (lf 878288798419763216) (lf 1062953978012991550) (lf 92918464454791)) (node (lf 10994736873683535806474) (lf 1008889887468552216) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 129756332400836) (lf 6051171642093026263048) (lf 129756332400836) (lf 129756332400836)) (node (lf 132507057627309) (lf 7010564470111323176980) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175854093) (lf 864783491727163427) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945163411) (lf 7527136365566029725736) (lf 133602945163411) (lf 133602945163411)) (node (lf 729171) (lf 882806691161735176) (lf 729171) (lf 729171)) (node (lf 974903) (lf 17181376672) (lf 974903) (lf 974903))) (node (node (lf 101715631349909) (lf 123158389522528) (lf 101715631349909) (lf 101715631349909)) (node (lf 532543) (lf 8855446061760190873654) (lf 532543) (lf 532543)) (node (lf 1826975) (lf 101166075904012) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 8781532974780047196196) (lf 3359007) (lf 3359007))) (node (node (lf 123708011454609) (lf 1008885489422041104) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 14965768204) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 738678309348737038) (lf 16577847527) (lf 16577847527)) (node (lf 3473749) (lf 107764488110128) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 134152767569968) (lf 77978150488493595035746308)) (node (lf 417827) (lf 7084261376612771282968) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 116011228725310) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 114359947870222) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432581) (lf 878301992559493136) (lf 140750643200068) (lf 84122371432581)) (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 1504262753983479822) (lf 639585917903945736) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 8855504637150434525356) (lf 114361558532116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225005488064790536) (lf 1008913530189774888) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 4094058533) (lf 864783495485456424) (lf 4094058533) (lf 4094058533)) (node (lf 679959) (lf 1098979473275912200) (lf 679959) (lf 679959)) (node (lf 1693419988264583272) (lf 17181179964) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715631349897) (lf 7084234350616960499728) (lf 101715631349897) (lf 101715631349897)) (node (lf 516151) (lf 7822320312737077985344) (lf 516151) (lf 516151)) (node (lf 23623114844) (lf 1062939679260966924) (lf 23623114844) (lf 23623114844)) (node (lf 3522847) (lf 140751448342564) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3309923) (lf 127557308317744) (lf 872488965)) (node (lf 1368103) (lf 756688308335345688) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 122606686961702) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388489) (lf 101164599705614) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 878288798956634136) (lf 114362363183164) (lf 2885787659)) (node (lf 59926672416781) (lf 7084369466302363254814) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573321) (lf 882793497022201864) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 1153055654958497812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677893651) (lf 107213927415852) (lf 1677893651) (lf 1677893651)) (node (lf 101717107957911) (lf 7527091331768779194412) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023623) (lf 8560172030501967134728) (lf 2023623) (lf 2023623)) (node (lf 25636552814) (lf 828753601907441700) (lf 25636552814) (lf 25636552814))) (node (node (lf 10671579283) (lf 8855148803294062952464) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744825) (lf 8855446067257749012544) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 4026925068) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3375473) (lf 140749837844530) (lf 1105927)) (node (lf 26940786663461) (lf 819738703118647320) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181295691) (lf 140751649783858) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 1153049057485979662) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797121270329483268) (lf 107212585238552) (lf 936856487383826494) (lf 9887797121270329483268)) (node (lf 12819161231) (lf 8265042151815214858270) (lf 12819161231) (lf 12819161231)) (node (lf 8855446076609906966728) (lf 1153011673687425032) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419347153) (lf 801734202898137130) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1677910023) (lf 954868685058244672) (lf 1677910023) (lf 1677910023)) (node (lf 106115288719529) (lf 7600977387255553949740) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368585) (lf 855761998686830604) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 1062939679261065252) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282395) (lf 7822194185559232315408) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412161093) (lf 1008918474770874444) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 130854232637452) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 114360618188842) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3359103) (lf 104465953177660) (lf 1122313)) (node (lf 128104447402121) (lf 8265060162915189489688) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124496039062568972) (lf 738665108095467528) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13429734148748914294828) (lf 1153011674492731412) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 13892722831) (lf 927848736225869854) (lf 140753059315816) (lf 13892722831)) (node (lf 62126769446953) (lf 6715389554328785485864) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 114358336487432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131123) (lf 97867272781874) (lf 8121131123) (lf 8121131123))) (node (node (lf 1261021641035644936) (lf 112161125761100) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4228210715) (lf 8855301946572114755638) (lf 4228210715) (lf 4228210715)) (node (lf 2056403) (lf 10737909772) (lf 2056403) (lf 2056403)) (node (lf 3211535) (lf 855774093315112996) (lf 3211535) (lf 3211535))) (node (node (lf 123705863954577) (lf 900799098364952592) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670170696942895236) (lf 855758701561626632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 140750642249740) (lf 16443547813) (lf 16443547813)) (node (lf 3391821) (lf 1153025969620500522) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 13959135280) (lf 1335429)) (node (lf 1466531) (lf 7822131139562495524888) (lf 1466531) (lf 1466531)) (node (lf 12101532535098123534404) (lf 17181179987) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500738633) (lf 7231862345302922264590) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 110512261111941) (lf 900799095143686160) (lf 17181573304) (lf 110512261111941)) (node (lf 59926672416811) (lf 8264898036627138740254) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858300559) (lf 9002650693891923230728) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 855765297222090772) (lf 7584211023) (lf 7584211023))) (node (node (lf 114909770817673) (lf 864785697394393132) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852154917) (lf 900812292504485928) (lf 7852154917) (lf 7852154917)) (node (lf 12618104419557378146326) (lf 114358336585736) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1693419988130267224) (lf 114362363936836) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7969714099905612644488) (lf 8264825971336519286800) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691372703) (lf 7600977398250670227520) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345441441) (lf 140748628738060) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309861) (lf 1153052357497307172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 17181573168) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 7527046284777389129752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311039013001) (lf 122606955495466) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461640) (lf 882783596854083598) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 878296495538143256) (lf 127557308317756) (lf 13624270987)) (node (lf 59927477723149) (lf 7822239229252087496734) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085573265) (lf 1071944681372106760) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657386792662171752) (lf 801730904363253796) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182981044251920580612) (lf 927848737836482614) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505339063) (lf 819749698234925100) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1071971069651173384) (lf 1777753) (lf 1777753)) (node (lf 210014640652350) (lf 1153012775078117412) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10738679956) (lf 7379454313390888255504) (lf 10738679956) (lf 10738679956)) (node (lf 140750441922744) (lf 8855355999663247949896) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990887) (lf 127550328537100) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 882796790993616934) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3506545) (lf 1062947375842558002) (lf 2617368583)) (node (lf 57727649128487) (lf 7822284261949826400280) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 127555697705043) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 87970862825492) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 878294296917508126) (lf 9003056047545201262654) (lf 43432789811215)) (node (lf 104465014505614) (lf 8265060166213724373022) (lf 104465014505614) (lf 104465014505614)) (node (lf 8855446076609906933904) (lf 936839991085285384) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1153054011731837136) (lf 97867272699952) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3691241495) (lf 1080969474624847936) (lf 3691241495) (lf 3691241495)) (node (lf 864792845495894168) (lf 7822347323339725979692) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564270233) (lf 765693303332175884) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 801730897652367396) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 7822239221555506102288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115943859833552900) (lf 1080977168320561230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 107756703416332) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 140748897255466) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 129754720993340) (lf 22541666230281)) (node (lf 128105521160329) (lf 8265069170114444247064) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323595) (lf 74770817318920) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726061) (lf 101165002260500) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671480967) (lf 1008913529518686238) (lf 140753864622196) (lf 10671480967)) (node (lf 11216124835161333661736) (lf 8264916056523206393896) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134704738771093) (lf 140746615554056) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662549) (lf 12349341756) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261056275853262856) (lf 113262784872526) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1414164371210584090) (lf 7822338321638029361206) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 2056347) (lf 129753110380556) (lf 2056347) (lf 2056347)) (node (lf 3178773) (lf 1098968476816998436) (lf 3178773) (lf 3178773))) (node (node (lf 15100813465) (lf 918813496874467344) (lf 15100813465) (lf 15100813465)) (node (lf 6912811079) (lf 1044957718224109576) (lf 6912811079) (lf 6912811079)) (node (lf 7047274567) (lf 17181573132) (lf 7047274567) (lf 7047274567)) (node (lf 3408207) (lf 855781789896425520) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 134148203708464) (lf 1335431)) (node (lf 95119098552453) (lf 6346436649659320827928) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101532535098123517960) (lf 1004400584444756004) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129453998121) (lf 101164599607310) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110512261243017) (lf 927820693310562320) (lf 1099008063799459948) (lf 110512261243017)) (node (lf 33538124898317) (lf 7084324430306089467934) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191291231262545068174) (lf 936830095480487944) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090831) (lf 1098959680723976212) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936836693155233928) (lf 918828892922937388) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7852236821) (lf 8855355982071061905448) (lf 7852236821) (lf 7852236821)) (node (lf 2023641) (lf 140746615652360) (lf 2023641) (lf 2023641)) (node (lf 17249034477) (lf 130855843659886) (lf 17249034477) (lf 17249034477))) (node (node (lf 7969822190145161560200) (lf 6346391609265000529936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581121) (lf 918839885153534016) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 93462515236876) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227943) (lf 114360349753382) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 140753461166128) (lf 4630814725)) (node (lf 100616656707719) (lf 8855211858086892765208) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560226109437932765320) (lf 13959323696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110232232) (lf 936853185627668494) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42332338626571) (lf 918823944382414872) (lf 1062977062656868412) (lf 42332338626571)) (node (lf 129753983303844) (lf 7379562407478526738462) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912724066449) (lf 738665108900970504) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107241) (lf 882795697656070180) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876933) (lf 107214598504502) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 7822284272944942678060) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 1153049057083326472) (lf 5973385241) (lf 5973385241)) (node (lf 141303419248833) (lf 8707628904894762926116) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1302559) (lf 8264898028930557345808) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 954873080219074632) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 101167015542796) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 1153025969352065062) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 8707718984583891894322) (lf 11208302727)) (node (lf 57727112224777) (lf 7527172385566955733016) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 17180549180) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 738671705970737172) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961593097067773902854) (lf 819744752982736926) (lf 1153052359242137662) (lf 9961593097067773902854)) (node (lf 130854635749518) (lf 8855364983772758523934) (lf 130854635749518) (lf 130854635749518)) (node (lf 1745107) (lf 828755799051681800) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 107762877497392) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282175639) (lf 954873085252239432) (lf 12282175639) (lf 12282175639)) (node (lf 105565532782744) (lf 954857687056285740) (lf 105565532782744) (lf 105565532782744)) (node (lf 680011) (lf 855765297221763084) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 1153019372147982372) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140077751713934) (lf 7527136352371890192400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 1080987063925211232) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 130849266171916) (lf 15906709733) (lf 15906709733)) (node (lf 3293511) (lf 1062950678538584106) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79790579942186610048679940) (lf 684626312694005776) (lf 882809992917844030) (lf 79790579942186610048679940)) (node (lf 1044936279962468488) (lf 8855392002071987912728) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114362968260804) (lf 1062924286097981448) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507057823917) (lf 1044916484390125588) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7600770206283894702214) (lf 89620801847326) (lf 1153052362329145452) (lf 7600770206283894702214)) (node (lf 1466419) (lf 8264961092519480180776) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 1153019370268934152) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 991351) (lf 129754721419372) (lf 991351) (lf 991351))) (node (node (lf 101715631349911) (lf 116561319755860) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564735) (lf 8265096208204882935862) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 747687700647411724) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 9002866882067200196644) (lf 3473689) (lf 3473689))) (node (node (lf 106113677861009) (lf 8265096187314162008080) (lf 106113677861009) (lf 106113677861009)) (node (lf 13893181639) (lf 14160363532) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 140753461166092) (lf 16577798375) (lf 16577798375)) (node (lf 3539279) (lf 140749434142768) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 140750239547440) (lf 1597579)) (node (lf 1026915284316102818) (lf 7600815246673852039192) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035271) (lf 1044951123033391140) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 114358739140622) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793297612932) (lf 1080971122617221136) (lf 1044939574134423612) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 7822194193255813709854) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 87970057420808) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 140751448211476) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 1008913530458210348) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 8855392010868080934952) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728663) (lf 8707718961494147710984) (lf 1728663) (lf 1728663)) (node (lf 17181917428) (lf 140753058922600) (lf 17181917428) (lf 17181917428))) (node (node (lf 221195) (lf 7526983229984559317008) (lf 221195) (lf 221195)) (node (lf 1441187619047702576) (lf 927847084408291392) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843843) (lf 1098971775351734284) (lf 843843) (lf 843843)) (node (lf 3457321) (lf 7010564480006927826982) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 114361558777906) (lf 11074183301)) (node (lf 15503646887) (lf 7527091320773662916632) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 17181597744) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1071971070053826574) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797105876965343236) (lf 1008895936929988632) (lf 1099008059235991612) (lf 9887797105876965343236)) (node (lf 16040419495) (lf 8265006123018195828766) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353737) (lf 7231862342004387381256) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 140748495519780) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954846693886673028) (lf 900827140743299136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 747675606019325964) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 855774093315014692) (lf 3195139) (lf 3195139))) (node (node (lf 1288063580368977934) (lf 7084324422609508073488) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1614019) (lf 8265096220299510841420) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 12348522508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 801734195516145706) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 140751448457266) (lf 13355835527)) (node (lf 101716168335525) (lf 8855337958876459368472) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458639373) (lf 140751649931332) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429734148749317144620) (lf 7010501419716539875348) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956871) (lf 878307491057238046) (lf 1153049061109858372) (lf 9731956871)) (node (lf 35737416605713) (lf 954849990474891294) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 801715503818473480) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 130852622024752) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 954875284275494988) (lf 12282224791) (lf 12282224791)) (node (lf 4094058539) (lf 7527136373262611120182) (lf 4094058539) (lf 4094058539)) (node (lf 1827019) (lf 91270202834956) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 1062950678135930916) (lf 3244301) (lf 3244301))) (node (node (lf 15100813471) (lf 8855301925681393827856) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182341) (lf 116007603929096) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 1098982770468175884) (lf 16443613413) (lf 16443613413)) (node (lf 3457353) (lf 1044928579018129450) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110510650499207) (lf 774698303698001936) (lf 1098982775032021054) (lf 110510650499207)) (node (lf 11611234443) (lf 1080947481506611224) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 6124958618387998687240) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 936846588960456724) (lf 15906676941) (lf 15906676941))) (node (node (lf 26939175854089) (lf 864783498371137576) (lf 26939175854089) (lf 26939175854089)) (node (lf 100067571941522) (lf 7600923341861002149928) (lf 100067571941522) (lf 100067571941522)) (node (lf 729159) (lf 114361558433800) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 104464342564924) (lf 16577880247) (lf 16577880247))) (node (node (lf 119307817394325) (lf 131954482544752) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356211743) (lf 1008906380142968886) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 90163980304396) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 1044949473765949476) (lf 3408159) (lf 3408159))) (node (node (lf 8265006124671624741008) (lf 1080943083460100112) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893165191) (lf 87970863013908) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 87970460073998) (lf 16040911015) (lf 16040911015)) (node (lf 3539285) (lf 13960151088) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p35637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x333e10786d906051f4e40887d2991746ec3c44c7587f210ea5f5c5f70b7d2fa635391d890431a9c41047a187f6008a132c3b909c20f32115cce7044a33041158247199e0914192820f04aa34ac2fd824300c2018c00a8be917d60c0c2d386dd0a5a0d542a786348457339c115826519b61e84687426599ce08ac1128cc1057e0aec6978d1b1a1e0a7469686a5220a1aac69585d704ca46fa3d0cc750f1221843d08d250152322c163835b1a3534b663a83990f1643fc1774d25844a330414e820104fa18fc1ad91b11a5d08ae673822b10c21e246878c75844a3304100829d062a34c436c8c751a5a173c10a916d006e34942f290fb89e21bca63ac20f0db247541128cc104022fa45f585df18ea08548b685d50b9243ec6928d2b06520efc02084f1229a0f9a63ac225198200bc63a422b999e339c11591cea3b318ec32f51d7814a03f405e422b8f421e4c1128cc104020c6c11582290b3a17cc002804f1a5e322c8ec827d23ad47661128cc10512475e1628cdaa39f083c8eb83030db2473c69851d7844a04848b6422b844a3304100831b064a333c123822aa3ab0c9c0918302a3a7151c29651cf844a473c66051d18bae18c28e7c3151a1d47360318242a28f01048a3482f90a220ba3aec8630eb9472e43488528e771cec00351c981fa0bb239fc73f000d471e428883c85e746b417950fd841243f23a7c74f0ef547162b58478904318ec2f688208447082411148218cbe168441c88611041088e2ee8222a387178c8e0c209044546fe2fd8630a36f017c29643e9877e0fa28dac0630a5946ce2fa8632a3630b2468d51818cbe0bbc87f883aa2ff1d7487fc8630f59325e2f387978412087a112d1b5044a33fa17dc209230108963cb820905f6179c8bf822485f709ac6958797041234c417d8cf51a1e46fc18b8cdb21fe325a17dc26b1a56171412f8ccf0be21e5c12291b704120bec17c8311192e00fc11285e30bd234b469283b921fe336c31e822b22f716843ca8863104543fe87f803f04120a148d9917aa2fb08248be479784121e5c66d91b119ea33fc68791bf86b6346c191830105fe1b640908d31062e325a8dec121231146c63cb8cdb06be343a3cbc217050e09148db8ce7056234b46878c750f2e33d4184830b05f2325c67f8d3104be09ac8d88ccf1a5617c411585c30d5a1e6c420c6670e931d244204797a36e0dc41228ce7041246f40908c97062e34c467f86d904be09ac1808ccf1a560c6c3cb51bda36e0dc41228ce704120bfc18d8cff04be09ac6678d2b0f2f17c4356879705dd46ee4308792a36f080c66791b504be33fa8dad1b5236e34c28dcc209008617a411151b78412343c185831719ea325c01f81210446169c18251b58412179c111917f801a00fc64b8d0f0612462467a473d8f261cf441c865e8f2f1ebc11587438e861e5a8bdc209044a17a469285e31a5a339c63a847d08c245fc8bd48298b421d2441451b3850e339c104800b044a31d42f182a71a5946c622b8461228e3492323c6470c9215c28d7c6df0e4546b63c988610f5546ae3d582f0a3531e543d1c8630f45469e1048224a34b466c3ad51a3877e010c2f483e4a3430efc02185e907cd467e101822aa33b08242ee821ea33721843d051998a320d0a8cbd143036546563329193818a464641f876190221d828c7c54709ed46363af918b90a21f428c4c6d906090876104821ca30f082402185e90441461641e878d90a21e328c1c65301660a128c0c5e70db20c140068224a2ff181c48b82250bc634b416286ad0d9a2d2a412c743104a16828bec2ff060200342d38224a2f731d4645811301fa270a8bcc5450b2945de102804f045945d63b5917390d21df28b8c5f50c5d45be36c86f2a2db33046878313192d45ae1078e9383460c12731ce931cc60c5c7b54e93862a0c647495169809617c4116516795e2185c5a2516584ee09c42ee862ea2c706940598570a2c3144c288915f815602bc2b8515d8dee1c341d0915390ae21643e3474da2a62a1c565861515911d2e42d885d0e961d343ef8779082a142c0b6515b8e1e105c8acc85b22af21343ef51558af2152c260859481bb03748a75153a2a62a4c3098a90a2a7185c30c8ae48c731b2431bc6390b4618da8a8c57909ae15142964cc3849e091c661514f8342073a89ac57b22694536213841b0a59452e32686a2a29314b42b886db0e0510f688f81d70352008a21bc43d0a2a10da8a3c3bf09e217941f4464f841217a4112464d8c9e19342b851458a9e064a8a1c1a3034a008a8a0c54f032944fe40a913d90ca1fea89dc1a9016911962208464a273114424e47f58ab6143428587290d1e21c4241874d0fe944de2868728a26b0fdc24d513387ee15e42538496a26315e42598592a25f112423a512d8dbe0c12895c543028a06fc894c16f224f1df44348770a24b06740de91238e5244863c2881d10e1065e38085be831b065c28c818ca23f05640d381d6a23b08643158272a2371764317511986e20e7288bc66f0d0216fa88ac2f90639444e096816ca223025c21c510f8a861c22886c5310ae61612885c1a103a144262ba8586a20f053c0dd51059a5e34b43548ce6a20714f42c451018aea160629e8580a1ff16e42d290fd807e089287dc121060543e6100821498e743e4017802b18e543e66c08027197d) (ReplayFast.packedGroup 6 0x4bae43487eca5d317d435152e785ce0b944e4417180de01cc516416782e2140c0b3477b8ef6121c3e687f6a5cb1cc494452e382d64b8692387c6a46f135c91b52df89ae473a96ec6190a7e01cc96dc3ed08294b6640f87cb0745212e426884aa5af19e438e52d58c2a1c32969c24919c14b461ea84f2a59f1ed440952cd8f8a0e82965c0670875477e43487c510a61dc41d0870d04b205ba578c6790e452ba607a8b3495030dec0a2839d23be47da19fc543067d285e95287088efb2ba43be8af10dee07740f68a81142e4b260a292c78712067457752c58e660eba961c13300454afe1ab834295d32bc457488678dee0df443352bd8cf211e2575c8530ee22baa576c139036526ae29d910d0dda4792433d2bd0e511e1643387288efb1df44d5921d15022bb42bc92690e6a153450b81450f0a3c361c48f0c8f0b1df44d5921d15020674578837703761e1437b881d10e21ca219fc16b23621c2219ec33d0a560cfa576c77d13564874540819d15e22bb450b92af828a1bdc891c38915df448c0dd4aed8efa26ac90e8a81033a2bbc578853b06920e2490d857315da498609c81570a9206423bed2af15021df450b814515d247dc3c2881d10e20dec9558af08efb4abc54092bf15d22bc42a6837b22321f143e3886910b21df442b91f70a06143438486e30dda498295fcaef15d24abc54092bf142e05141bd923f258304940da52bfa55e2a04574837b033a4afc2a48aed0ae6488488c52bf833a2ba41bd8af10a7644643e3924324422164286857310ae2bb438484d702721b8c27b52af95d226ac2be815f22160ddc95792bd90ce21a495dc7c522314ae637b837d24054ade0dd91df07414ad637b837d05d64ace39492b1a3ba0e7a957caf1255b0ddc955c6f70e514aa60499140a54f450c0d652a5a27a2152951c08700f6008a950c73307694916376870881b315f40d081cf01ba036408591ff031d463e26b918e8f6f0c741b5c36b0f6e1efe43287be95cf134c1e384e28f6b21a43da49ab95ce26ac92281dd15024a7e1c5929d833a448294dc85725332164942c8170b1149164d5924515de15e493487350a9a0d5477e524595e214ec57392791502053c92281af024a4a1450b816b25261dc2942c1af024a2bc429d920715da47e62698573221a1bb48fc524595ce0e2c0cc9120a397472c3da5233a41e214a400c8691002143a4d5cae715d24a144d581df248926ae5738aef15e22ba44d58a81253221a43be9232a53314ec941528d9036205c40e885910ba1dd4575d10f062e05aa4d5cae715d24a149468a1703b626ac575929790d2219c9054aeb82922bc429d86f910a61dc4409910f239a05ac88686e300e2049457692390a8e2baa94ac39521014a4e434886724094a4626b8139251f152427b528d95d22b9c94281d9248b4914540528b8dc61c22943c8570aea216494352898af212fc2a58592a50f205c2c25285a4f22a04573924515d14a0e4098588a5030c1c758527f824a49f62b986ed23e51f2e3e687caa4f721bc3f9c84d0fe549e60d081b0a4ef19e425e8478a4eb01c40b752738df24452938c6f9070e49be394926da4221612935c4c50b3149a639a8596a4cf14fc932c6130e1949662bc81df24b148760d0921ca4c717ec319526195da48ae26b922aa4bf01c4882525d807201ec92dd143036149660af83932215495e074802287630e341d851db80e205a21c7c57d071e476c02981d4a3b715f41c7921d23b6069e0d38022a243448488345838a72160a910c7c50f9221a440e877d103648840dd47878f9a1e1a92ac4bb0b29494e2b7871ea4a30c547ab524f8f02493618e87b990b21ee2925c16b2493205c923c8590ee948661ce819d24321f12922d2332243448490251e1a3c206ea921c7c50f9221a440e877d103606ec920c5550b0948061c09201241547768ee8866a43f487c3be523f8a7a48f60ce923ba44a06ea8f7c78523de0e7a91cc4d709ed48de1e884f2a46b12942248476a467053c8fb523189ee04940b5522f89ae13ca916c81d103548ae09c84f6a45307cc2cb522782420bfa912d12702d5488e0a291f68147076c88540a18142002405152218a06161290fc869102548762be838f02be074290dc58510264866434877d10ce47aa06ec15d01b9485e0d480d9039d48560f781aea3db14dc26991ec8f7b1f343de5213903647be40e87c88ff747bc3fd52119026483e4348866a41b19e4390520b8dfa0e043945209824a06ba903c139035d481637e838b0e51480e394920190ce21a43e2839ca3ff04dc0988022a3fb15e42cb51fb87ee10ea8f8c53709a615cc8f851f9a27e139a8fbc37b033a06ea8f8c12d23e147d620b87db8ff621943ed51f389a614c48f8c4e7227e44328f7c86510d547b6273816b0ee71fec4328772a3d744dc0dd51e9903a1e128f3c2f91dc9479638491e39036207442e51e1873a477e3be91dd90d21f128bcc57922f1476e0d481d0842b00dc10a51d58a8e13d28e7c3d109e947362a1816e8f2701e43c988610ea146fe30186010a5946f6105860323993a4e2da85b91d2546c642e916d903a1de2054c0a901a545362ed914d0c694416687822b19ea08941838cc0a1ff43fc3c54d31816215c2115c22b19fd34b610791bc9a5718fc66d4d2580b614b266dc0a904f90f3e1dc8461079d)) (q (ReplayFast.packedGroup 6 0x134c27444e789a6139a271c4d309c51f063e687c08abb20742ae4747903a1d1a3f0c81d0fc11d0642887408eab21443aa480990c6202239fc8630e7d1f3e43187ce8f17218c3c5481190c620ea321c84d0c851fae42687ea8f3f21343cf47d790b21f5a3cec8590f39203e42c885690172194405480590ca20123f3c8650fcd201e43488068f871f0c41947d58f861f521fac81107e91da640887688eaf20443ab473b90c21cea406c86110851d9643087648c8720dc321480b906a190a2d0c8270b41202641185a08abb203c2ae480790161572402c80d0ab9143e402850e9007202428747d79006143a3a3c8070a1d0fd63eb83f4800f1d1c00347418e82001a9c4c6f7258d4e1e2f8822f840608ba9c1c01b0609048e36c8123064e0c0a91bc547246d4d2e0d081d92693054c0e853198df2443a92ac57924a949a63989318a44f083c91351d589ae47528c4c57924d134ae1028d2a81bb15f406e514f8afa453a8b7c5e722dd44e61079188a25b15ec89c4cf5841e44b21f0c3bf07c10f9e1df83e68dc3136c370422184120882121c20b048516662bc85988b2b15e42ca45938af2164a27dc4d709f513d626b84f489f3135c27c4455878611521f1c3bf07c50f961df83e4892f15ec24b44038782100a142c20d050912662bd8498892b15ec24a449b8af6126a24ec57b093933061128cc0845708ac67a4305841e0c12181c20f06050bfe10782fe8603083c18041d58afa0752885c57d2215073e2be81ce83a315f40e841d38afa074a99cc54b269148760ee921ca30708348c151318a9644c288fc57d223d49ae01191ff043f05440c7417182e2087a914c57908924ce23f6c57903e649aa0b8ca2b0efa2cf40b88779137e01bc97280a10e6232cc3988779137e01bc0ef8a970fda34ca3bcc57903e61314398859882e32cf42bc8a2b0efa2cec30a8779245226fc03782e902e233bc819854b0862164a914cb3d0efa2cec30a8579122607cc91491550b321514598863709762cdc03a8d3716660f1c9c190de8ef32cf43be8b3b0c2a28ac9a589bf00de0ba43bc80a10c6e33a23bcc5430a964e1442b885d10b22074424877926f24d1c359537983be4de40b753858dee1c329c1c03d07c54d2e3be81f322aa18dc59e8b3b0c2a4d2c2c58f14a6971df459d8a2b0af2165492a9155095e2ccc5988b350a8201d430b934aa70306849bfc15f26fb0e4c0ebc57d03ad4dee2b991eca6f3051454b40a38afa057c1c980a2a6ef15f4051509ba1363d9418a9074a6eb076c54b9373828a04b40b5537187f214b29b7c3c708214d764878913024a04f409a816b0282051454b857d03b603749ae536d83724dae2ad8484a6d30fdc255843aa6cf11042315365802a04fa9b1c14926c314f40b792490b014a6629e81670eeb4a643ba535f889211e291fc145247d4d7690b8022843f0d5c10f5357a4661c22918c23f0c09087e59c821f246228ac3be8b3126ae2cf29adc10f01414d5e30c853d0dee4d5694d870ca463151c209d355166d087e5158b3908261df459e890f26aa2cdc8e7821f26ad206e26b853d2206206c40b881d10b221743ba9230a6b31c6c23e53578dee14f427b81250b12206c40b881d10b221743ba870d02d6059c0a2806f04ae2a5c4df81db1d614d5659e86f713562ce2987c3eb25954b462d78630a50f4c743948b2302be4c3a8e7c4d70de24b4227bc6f709ae473c27b86e316664a1c384530b825a4c2a279c6f71355104e3be8a2b167a2ce4598861909e6104c59b53538c32104a279cb31167a28ac3be84f322194d462fb8634a69f15ec1fb852ca69b0c647ac534b87da110434784152626120a90bc57d242d4d262bc84b30b294d1e2bc868f166a129c2ca51c785d21aca3e8d1c70fa14d162ee8632a6831f6c20747df8b0213ce40d8817103a216442e8775260d104e26b80750a864d04286850902de1ddc3bc884d103a1f7c42e84130e1e0f1437184f2a687213428487df08294a96952870aa60f150c03a8619260d4d0626b85430c324cfc386850b10b62174426881d0fbe1de42098167078a049427a533f8a8601d430c933d82de4cee8d8870ca6731a7c24a52318e1a1c3c28686e324614cde0a281baa66b491c0b751dda3ba0e82959c6f706fa4aca999c12524714ace17392b2a6631864386532f8f8a0e7a996c7130e2216fa995c56f0e451f7642c87dca65349240b353238ce64c8a993c54102dd4c9634482d0a60f4c1c0b753238cd216fa2cbc5790e62165a990c70d10a61e164348784a63f478c386531d870e1bf4394521ba4364c6e281850115dd4c662bc81e724d54c5e29d838924354c5637c870ca6274bac3ec4ae98afa1ca439383770d1e2ba40ea44e589a61392988c57d0a9a078c2cb530f8afa0ddc07181d4a61b13cc91b83d50d0d4c2e37691eca61301cc67753078a1a1c32982c18719d14c0e30a861916854c0635a92ff90ae216442447eda51212b425c92ff16622cd459987d9019e0fb422088690fd94bfe94484ad16624b7459a52fd87da2cd297dc2e707414be63478b34a3bf0e0c37b81450a86477c3c24745800e20443a252f7828a05aa947c4d7251d4bd6037816ea5e71bd437c852d02ae2c8a978c18d25df063c0ab8350a5db14a40c74f1f8c6e3c7a3b6c7cd0ed905c63be80a102e233ba3f6c7ed0909) (q (ReplayFast.packedGroup 6 0x2cf4096938c9037057c95681d68e3b057c94380c926f9193659e802903fe06845158b390a7a1624409881725d6483c407924727622ccc3268b370a8e1c74303881a8e3b28ac2a384d70afa1c749da852d08761bd4033870902ce336e37193328e3b14a4965913e8c9b2ce459d8a2b0a7a162440a913d1026483c97581a10afa05c4487891319b64edc3158625265a4e8c38e84350a2214642b890ff03ae4584249873921da03d497c44938c9a124c22a471d921e244c9968607167228ac29e8b3d0b12205c923880f1026483c0d0857d02e2019c1378267269a2c8c0af90ff0686147437a86ff0ae21c1439c85bf0c921b8c38e53b7967228ac29e8589102e491c21b8067025a059a9dad28701924ea266dcb330aea28ac29e8cdaa7670fdc24b53b1967228ac29e8b3d0b12205c40791d9166e4ebe91b93ad8dc64eae37b8708a75343fc0eb53a38afa0fac28d83f70ae22cd421f9168a73304b48fc535d8882119407d8484a50f0fac1fb9286a6b3113423b534d829205ba115ca2b045633041868166a6830fb42425287a74e2cd290bc03d07c544fe0a0816ea1ff0e4c98e8b2290c305844304bffa46e0f449ac47f5a27e138a3bac3c709ca118c3f587fc8abb139489e88150b0900ce2bb8032834f157442e4033878e4d042724029805228ac01981a709822cc42a092c109762ccc2628b3b095e2cd45ff816b028a2a5c2868507028211043ba935d22162cdc1bb857715d21fd4661c55d10e12ffe1f684410ee24bac8b44775834e28ac0148033258213045988b3d095e2cd41f685410eea05149cf477597fe05ac3b886f71001069e0148a2b16722cf49cc8813241e43fc5158b3d167214f49cc8817248e05ac59e8033005205c4515890f1226330c033807d0112042c0d387751671330e5158b39167a4e64409920f0052330c87fc50d028a4a1c54b4cc3824a00a4661939e9ca705640114cc394562ce459e9399102645cc014819d198606e20d3c141028a2a5c90b81a7039d330e06481108e8b17941f24033805205c4019934d167a3bcc654826f012a3c54598861316761cc42cc42f588921252019c029167200cc6618a97167a243c4898ef31ca61d149d18b3680674d3459e802902e203e41228ef3195209bc13480951e2a3ae476c8b310c1e00cc30990f921fe0bd29d3c44109094e8e06e813d026a008c1a9815f242d330e515853d028a330c0b5539f952e4e760d081aca69b019c9a6539b819206e29a6c0290231476659c8911967a24365f487458ae628ac29e8585102a44f49c647418fb610422d0c6550e490f263a285a081a3176c1f2406b8ee605a2026c23105ad00a65158b3d0a86076c0f98a97167205149cc8817248e05bc5158b3d03e62ce40269399269a2cdc0ed8a97028a150c07c8911121a204c40a881722e64bac3f3924726ba05ac014812727362cec26184b1097a2cc459a8b3300d60fb4220857526da120c0688741107a1d7c05e846508d20f248ec539b8a864e5c9c98b30a72f203c9ce93a3078a4e3e37184faa6eb08c413b476f8e761dba9a6ca2b167a150c0f98b390ae6161440b924726e93ee63288284809b013451581db152e05140f98b39167a1dd62a1822f8eea05ba026c22f271e07cc59c8a2b167a150c7dc85890dc6312c51581db152e05140f98b3d0a8603e40b882451026205c407924702d600a49a686a51ffe0bd43d787550dee1c2c400804d081601e29a6c739211d3ee651581db152e05140f98b39167a150c3ba908d26ba05ac27d83191eb6193e021864e845f28ac0ed8a97028a07cc59c8b3d0a86330c0b7822f02d5330e5158b3d0a861dd2117c067271e07cc59c8a2b167a150c0b8890f122604949cb8b3106a64e6c371822f0aea2ccc37886ef19862cec94d93a2998719e423c847d08960f742df91a70472188c13a422fa7361b8c18d8a2b00ce4e5c598806b03b62a5c0a281f316722cf42a180f902e209142c28813102e203c3ee93a316764e7c661934d20423ee417a87af0e864e1c11783ef081d330e59883c51986181c9d2c70b0a12103a9d1c6130e1d4e6e03393971456076c54b814503e62ce459e854309f64e6c2aa8113019206e49d0d17325054e6e1e28b3100ce28ac0ed8a97028a07cc59c8b3d0a8605c42c28813102e203c3ee939d16764e7c66186072735330e5988cc3234609d29cfc23102e1330e33c8cc3022611e4366849316694e763ee880f0c264e6e20785090e194e662a18588a72f07cc59c8a2b167a4e562a193938a8e13da9c8c44109054e3e51581f316722cf42a18b370ae6161440a913d27164e3637684e6a7172fa459b534d881a1c3a98bc04107c94c362248496a5cf05a492ec77309c947ce118833c88df11bc2b851698d1e120a66dc3c519b544962ed83e099874bac8b983ed1985336e09684e499874db4064811297d304b451544f9813e00e401e84f890d300e401e84f490cb0584431c0590a5921860ad802290b3135c986485783d6497206cc1e101b10e3e0af838e8e9715043a5443d8afa10f2428c19d262d21362b991f2908714ec938483b83da49e241bc389224920d618b934c90670b6497342158baa0852413c5c317d1208e1018cda879f17341e7481d849a330a3e6c25122d108a61018228845b080c116427d840a09f21e5c3b907950f361dc83cc89d3) (ReplayFast.packedGroup 6 0x28ac3bd819903422a5c0a291228ef705c48bc854514562cf45748b330dee00a44df81af024a1dec598807127791dee0b88029137e28ac2539347166a11043bd8a9722b205ac3b892eb241e121c9e2872ca2b3050428581d109060ddc5f4c7f310de1cb23bdc145019e1dec0b54ae982e22cf401489bf14564ce42508b31166a01c430983ed270a456420a4911966e24440d093b1152d244659d913f279a2cc45158029137e01c40b88b3d0c262fa45ff8b3315d214649568b232752244454b4bff878e15dc8fa84e495d328ac0b88b3d279a2cc43098029137e01c49568b230dee16549d484a1152e2cd40af83ed082a2ffc57453cd82e22cf499c86f7166615dc5f493cb8dda4bf650b84e6a27f2cec01489bf14562ce48ec8b3d0b12205c40787dd248e4bf45988071227d4bf659c8a2b23b22cec59e8589102e203c923854725fa2ccc2ba8813241e05c437b84f7024a05ac428814115d22a5a97ec54725f947668ec8b36a7931a2439353c787124cda9e2c0c906ee074a9e1c1490dfa1d1c4388726a7831a7c24a53bf890649ec39353bd8c261d2c9c25113a48e444a9ddc0f1229d1d0625c84ad16662cd41e383ed0e82138a9dcc4bf0a9616529dbc1a1266b057c488c39303a101ae03584e69037057c8a744178c0e1f7420a41719456206c5988541005226fc038841702e2244459c84ad03be2cd454b83ed019e051499a9112922328ac40d8b310a82162459e80290dee244459b8a2b10362cc42a089bf00e2205c40787dd248e059c09293b5a6f21c22488ca2b10362cc42a08029137e01c420b817112222ce425c84ad03be2ccc59a8a97078e0fb4067814508221f74889539b878a049427a5395824a059a9bcc5410dc613ec1e29161a2c21042486c56b08f5206e20b8171005228ac25f84a9096a2ce40ff8b35166614f40d084410aea1614409881725d6483c9238b3d121a2cdc9ca812502d6142c0a484851646032440d536d829249ca486c90d167948a611c87010c09243620b8171097e243459c4417a452077c20b8b3714562cf42a1936d166605c4914858d005226fc54b8145033a4e6c59a84a7166201c49bc877122e60e240dd539b828a150c22080cf03721e043c1880f248e1fcc0b58485024a14249459238882f48a40ef936d166615dc5158b3d0a8605c49148b3b005226fc54b814527362cd42538b3100e20f1c30986ed082d4e6e599857709a61104067819d03724e66402877ea6db05c49148b3b005226fc51584b309422cc459a80710a820fb459e861326d94e2e029809aa6db10543ec917325d64db40ef8a9684571bdc115536d828a033c9b652e78fe61e0a914c171005226fc51592e71662133c038922916794cee9968570a5cf28ac59c92e70e7228ac59c853d167a1bdc2c48817101e4cec4868b37239e1c24371871f0e4a1c4c3435229967228ac29e8589102e491c409920f005207fc0d080f524514cee29e8589102e491c40792cb166e4bf696f9237024a1b8c8d852e78a8e2cf459b92cb8a7a4e62914d34d10362c8a8d8c16b22631434384422b8d1e1c9a0b8c22b02e21cc49be8b3722622ccc2bb92e516620f1c0148a2b137e01c459e854303be2a5c0a2938b25cd44c611581df045605c4398937d166e134c2c98515145600a44df92e5166201c459e8543152e051437b922926f12ffe90787d88b1f1dcc0b3417196762ffc01489bf045628ac59e85430dee05c459880710c264cec9bc417184562cf401489bf166644c437b858f1456077c54b81450a8605c4487891325964ec459b91cf2362469c97e939b00ce4de43b8920f07121ca29cdd1b1028a150c21d86070e1a214c42e917322da05ac09281b3232e06640b082372736019297eca2b167a1bdc54b814506a63d6c835831506260cfa8d8c08f07ae10d2898c029137e28ac2c9854b166201c497e4bff84562cec5158b3d0a8600a44df8bff166201c4309938523624de25ffc22b03be2a5c89893b117fe2cda9d8cb3d27531bdc51593a3828a4e3e376812d067d4df62a285928d2f16fc227869709294cce31d85c30c3e1984987c81110594bf65998b310b2634cc2a28b37078e485c86e52298ee2200491492fca5f31bdc39352cb87d60fdc59a8441019e12143f887f70fae1e1c2ac81b8a55b4d348d89314a50f00e404d4417882e1f6e3ed84e2a2271e043f8936c8e3b4d348d893188c9b14dc889422b805226fc5158b3903fe14f40d0864d166201c438e8b330aea160c4098817241e491c1158b3d269a2c8c87f881aa2c3142c0b7471d8e3a2ce4014864d03fe28ac29e8679167a162401489bf166228ac03881a10a7a204c40b920f248e08ac9a68b231036014c04d803d08f944fe309913e8e3b2cec59c8029137e19345988a2b00e214f438e8b37167a184c2c48817101e1f74923913f882e10541e2850b0a1205a43828125271d1c7601489bf03fe06843268a2b166201c459c91050ae6160c87f8817248e14f489f871ca1ff014c625c09b007206ca38ecb390ae600a43268b310b06204c90781ff03424ea2326c02903fe06845158b390a7a05c459e864d0c5a4ec459985750b0a204c40b92eb248e43fc59b854718961c7421d806702ce049427b4c4b94562cf429e8b2306a6052437c934d18964c3c40050ff96724ec45998575145614f42c28815227a)))) (q (q (ReplayFast.packedGroup 6 0x514602083e8a89f1bf4a178b7ea8971bf45234409a4661c32203c4d309d210240b687710e9e200442f840688131024206880110a61c2a9fdd44b27f62abc91f8a40a7f7512ca268a0f263a053c9fd886ca89b052493987b910da4c72a25c53b188951260a781491429511e34282b8a88b14d42a18a74a88715dc273441f885a107c29654418bf217dc296543da87a125aa1fca790a7a2f4aa1ec2cd092949461a69251287704fc0d181b0a873179c379542f956a48fc52354038bb2500a928c347007e489c1d38eed074e0ddca18942e98ab3154832d06524a2414a832c30b061e3dc262acf9120ca4312612cc2518a931163769434984b30941858c448f7729d42a18b77286605243dd54378dee1c24429920f286a4c7452054358ae64bf2a19ca7526da2ddaa18c3071d7d3c1692591009dd705240b54c559e0a3154775542f9dfe0e9c783542d8a6a50ae37694298aee4bf2a13c3c709c94d5e9ab8728a84b4a143844ebd8a86203c923870d0a1a05aa62ac3071d79311618a8eae984b30947734c43895a1662612c30f1d65305e60b8c55183a0c3c6214c17984a311418a8c16984b0c2c1838c24a84715545775065860e41923dec7bd10e5508625c8598a83f0e1c93947bb8f7645b40b5541d8a9647f2489c9132631493698e86fd070e4932a0dd31d070e50660a482f90dfa4936926886c8f471e8c3d64d3b8df24d5c98e4c7b9a7631ec0808dfea82f0fdc254843a812f025c1a5815722814f2e9e58584a82b0f5c09e91d4a827126c28a8592a8231d24330540f897219e48e2920ca25f19e4897540d8c461cbc34486caa81701bc0b354098cf211d2a03c00b0135168637185a08eeb14cc3ba5405815a008aa01c5d70e492d5e01481f516ad5006256869f0da14ffe973848896af00a40ee8b57146a4fa655093e316b12d5e0ee8b5727d14e7e2b9885096af07749cf8a9f16ae4f8e0a29388a73f4f8c279939ea7c74fd40a2938f27c544a68948b3ca7fb0e3496253fb8f7249ca9fcc347075d101e203870aa7ef207c3b68104a7eb487c88653f38dee1c129f8c3c7214d4fbe11e8022a7db0e140ce881322e6441a9c7c6f7271d4fae3dc920590da48129f4ca3314064f9e2b993e5833a0e2490d53e3967a4e7a9f0c23104e54f7e312862b0b7d4f761198270a7b745cc59e53cba3c64c629e3c06f26c14e96005919682e3033c0b88486a73f07745525393819e06e259ec19d278d2cee1c683ae966f094c8044a9780de4d8a209c5e107c900a6014841302722a5a59ac1a901d6073a599c6130a7e1bdc22083ed0d1e120c89f87f09663100c2964a97952e06d2209cb3716762cf437b8535166615dc20981252795104e54b8413167a00a42a686f70a6a165459986ed273e15dc2698413033a0e24394886b227a20142718441078e2cd42538b30a5e7033c9a052a5a54a138a59dcb37152e00a4209854d2672165459884b9094214cc59d8b35167a184c37b868f23cf44fc8adc86d0e4d44fe407870c96731d1c42e4b238dfa1f5c4364a97882607bc0144911922206e2487c44d08f5104e0148413152e152409c92390dde243c9308b230602479a487c4130052152409c92390dc62ce44878b3d0a760d2c89f8b231227214c907931c921f00a42098a970a922ce43be813909ea48e459e92f1078a1b8c29d8067121e2cc430c915a921f104c0148549152e04e49788869121e244c0419143240d4a1642e91f5a45a161254bc0290826152426b8b390272076427a9239152e2cf42f286e30a764a143be93930b12204c40b9173101e1f7489f92f316620f14014841302724e942a4819300ce023420883e507d60fb459a84a3033a47d29c9c413005204e49c952859672104c0148139167a14ec2a492390dc613d41e293931662186494253939672104c59e853b27254bce292852925e61c229ecc52708754e96014841302724e9289fc029069644fc38453d782ae06529e9c3f709294e9601484131676152459c84f524722cf41e286e30a764f4c5988613250b4e9494253d582aa063a9e9cb391676104c59e853b0052152491c86e325be2ccc2ba8585102e203c9e9877d012e1c2437c8b230696055c8a253d38c2a1c3a9d2c80f0fba4e929e8d22d0b0d4f3e0f5809303194f362208806a78b145c295818ea77b19e425e86d2a76b15b423c53b1819e06f29d4c3ed27214d1e2b98531078e1572986c3e70bc211e2957c1d7253303a40778022a4d72434391512f894644ba8fac50b07da06e459a80c926194766048818ca2b3122407f86b2a27f1be45914a2b8bd20fa24dfc7f31031244628584848ef70e140ce91068e83055493544f78d1e1224243850b02e3156c0dc40d982a60362014c171005226fc51589110ef613dc9728731167a2cc48fe859900e2151425c8b37166615dc376874089ef2ce401489bf23b213dc2a38b31145601c44888589102e491c9ca8029137e28ac59c91d909ee151c5988911167a01c42c48817248e1f7440786f7276913de59e8a2b09ee06640d092af152d13de5158b3d23b200a44df8b39122213dc598912380e21bdc2c49299102e049440787dd248e4ed227bca2b167a476459c891102e21bdc27b8589024a204c40b920f248e05ac0a08145152e07441bb872895d315ac39149119456150c59e477b967644fc4888b3d0dee) (ReplayFast.packedGroup 6 0x53ba060c2f122fe0302a77c5f129db0bc48d6822ca9d7029c13e4e79a9d639e41898f4ca9d70c241838e5a83cb0e440f254e983da06d2a73c54d03f24952a72c0cf274206f2a71c54d03f606420f2c1e528d9538624a849d02161342a6fc69b29bb0ff424a46758892128c33a83db08e9536e075913aa9b310ac2ed803d07cd535e0f793b8823f047c0558022a9ab14e42c448218b86208290fc4ff0a16161490f81ba937f1a3ca6987270a0214242c289bf0905534e43788710fe648b424184ff0b09534634791690dfa2fa2a67c549010e04ec0c754cd8a7249baa65cda71e7a0ab480954c9807a176c21583e4a98f422c7ff86ad21113c8632585e305621a1a585c6150c262c2a78ecf211dbe1ab478e54c5856252a2a61c6f72905530609c84f4a97f3d7468082491f5152f64258818a96310143174f258bc217943924cc9999209541278259196933267928257049633226c5cd8b29624062792cf25196d52c67a582a91b69362e6c58f71053e376a6c5c29d0546362a981c4050795459e3be930322ce2d6a79bc039013d0a5679b94b11b2e0a546bf54b1853652c279bcdd51eda0a4c7f0429185220a5c1548f36852336741488d86a84b14eca1254bb92fa184c4ac501b82f602627bac1ab0ae13cfe79f901b1eea0a947b3501b853a0a848504f3f9e7e406c155900aa9730d7c7f354b78aea52b2a5ac1fb231152ce6b082911ab952c61568f34a95f0e141aa4db7851a36da792c2511e4952b629d8615263f4c7c2c254ab85f22dfaa54c5e30f2d529e42a90f8a94b15148fe54a38bee1c0aa25c6f7289552860ee9278a93f14ec2c2549d890e526e2a98584a93318b4a0b54978aea1612078c0f101d6008aa4ac53d00e21624924934ca9271b4c24886caa923082c1048274a91f00fc02184f4a847053c37c853b07164fb6a11929ba7da161266dc80f248e336a932c53b2536499218fc203040e0c7aa46c7830fe61e0406783ed0fae155c242548b8a8605aa66dc54319b64c62a44c80f24cd336e66d816aa90f445c390525782b24e7488581a103a604f40ae9256a90b130c316843aa9071c249198726a903447ca4081d7087a15b41ff8496a90314a40ae849728cf114401152df8a8e4b7aa2dc64908a9515e09e81b4a89f01f4a24c0df022150be06d80df00454fee0d281a326f7022403e8022a5af12dc08c528d8b4e0c0208bc095022d3abe30f87c30f21393e0f294669917025425b84368fff11d42b592d68f77172487c8c8b04590e163dd838509e61ffa725c5b50de5290637b94348f771eec7278a409c93392c724830d06123aca725ce4b1dce0c4c7574e4f874a06d2520c347070a0d349fd87bb14811ef698e87bd283d290693986f7081629049458e4e9483214c8b9920f263a290459e8aae9c9f102c37b87091c9e0eac912c71f1ca315bc0d94e4f835e39440d18311062e0bfc7734b7ba51a16121c2c7bb069a0d1c7278a7916f605249398adf05f20e12727c7ff27f61eec1a683471c9e291c17c9273289228541c2c3850ef61e043dc91ed8dfa0c72727c12d1c9e49cca174e4fa4e6052409685730a62393c1d291ed02d61dc41c3944f0f6a3a3c185831c9c9f06bca2d812d1c9e0524096937b0616392a3ffd3fb0f760d341a387ff16fe29f45e9812d0a6e49cc9128ae2a71f130c08c47ffa7f61eec1a683470ffe290c939946f14211ffe9fd87bb069a0d1ca4087ff15b649ce0ee939c82b3056488547ff8ffe0e9ca42938e8fff04b42059483290a05ac3b887b51ca2077455887ff24e53946728939d28ad52160a08149156207748855483874a3952a40c34d27f6102c1a381b7028a5204376812d23da05ac2aa877122e6515c99b5481a8de2ddaa3fc1f1076551f63428720a8f71a1423d54798c3e01e4a3bc757106151d624884cca8e71104243433f8dc60cfaa38c67b0e4151be9f59432a7f707d49fd4e5382ba394a8b4c44107da45a2a36c0e303a50dae17c838506d650caa35c4af0b3139f61838e7ca8d314d429f8a5aa8cf0e4407181d496732ce438654658e220c02287c40f22ae143aa31c4bb0b31518607a81d2a8bf0f1c7894a17942e138aa2ec5b50d0d516e0d182fea8a7068c0d753fb8f7606d2724ce4f060e3922912c19d070a31160a79225220d21563c6875e8f770d34092834710aa07d40ee9457188a1bdc9fd8c4528ae1eec3769452a8b319ec15c54578ffe0e1ca178b7e8fff0e1c20586f70ffd3cc6798945928ae3f0c1548d90a8b30a2414f829d1b2d515e14882931b4d3cc6a2b8f3d1af60a5c7985457a8ae35e41518f34a8af0a341458d7ea8ab04740b154458b5e1bca7e6d0171b660a5c7e6536580124d92a1bc03f24a3179c8d34855a4a249e442a873507654936005801b027d21561a68125068e2154622d24d188a50be55a8389285d49365bf8c4585f251249264855869a0d1c42a8347024a0d3429d9455288a50dc29d86f7289a3112a22c53b0df250d4a2254558a761bb437b9445188a2904a26c389247d511698e838710da51343dc8a0f2867053ca0f4855824a514ca2a81250dee511442a886d0f720e1c3769432a8ab1bb45bb54538dee51143848853241e2156394931d0fff0e24622440b8a765112203c4d3080e1fe43ff913d10021d3c42a816d08161c2a622cab1188a2aba91dc1452475)) (q (ReplayFast.packedGroup 6 0x82c1a055a58ade06c280bd00d202e138473852ed8a2a4bb2ad1c3fb00c9568621d84352b3f176c1f44971827225c44b991feab3b3fa482f835f2169566e29a92448fb7134c2bb88048e1f1f6c20747078e0e140438755998c262ffaacbd20f2ae5565637b95938d1e1cb493dd27b28e5533ea60922b299e1d12ac8c15701220d2c0ca558f81da44b2ac6c8d711b6008a50bc1550106063a405c139036917be29f8577078e1bb450b431f8dee14d438486e5063e0c8418e86f709a614d42bb87470e1a1c241dd85ef00a2171430a822d0f2a202432b868b0886202c1b488049c97169472553b381ce12ac9d9558b8dee1a3c9df5589a4a606c2ac3c54b094e1652a15c543025a50aaac2c5150b291ac634786b0822f130c08b517b8daa45ec116439b85be0dcc1cd5583a41e4aaaac0c4af0b2a145428c84970ada073aa13c577284d286e30a8613143546161569184aaff07ac903517f849e45fa520c53b14810dae0ce836aa81f1cc4a07557d8a864bd238ec5430e394ab62a192ac97ff14cc5ff40338a6600caabdc28d29d5406e01c901aa87f102ca1f55378a864c529a6c54326990fd61dd83f4a9b71794a9b546988a2536a10ac54328d108061008214879f00c41e75579a2e64cda2aec5310ae61572abbc54509e955d60f794f8a96b1534a5a51cf8a8e473a06ec1db01b955ce1be92aaa9c70d240ab94e2aae31a3c39551efa3de06f2a33c49b09320ffca33556f834207640d7556d8c6e134478a51d389ae474aab5c4d7092715c40578492aad307cc8aa556780b21074201556588824d02ab1cef107323b42834d06f1b7e1184834546d83b60684a3652a983e206d44988011004204fc95495578e6a5292954c1f1002216a495495570d0a469cab1871b0769558e2dd80212aa30c1461252a9877e07c40da80111262008409f81b103320494a5092a12aa20ed41d6871b06ee48bc954852f0a8e553499b81450f02491c0b480672ac3046408880e7098d55460f881b5002224c409294a125420f0c1e085a92aa20ad415c83ad05860b048e0849d022a044404a84c6aaa300442db801f0b520a148d383ad1e620ddc457891f247e234aa96d29f12694aa647288fb11de229c2ba85432aa524c61df94c10b7616a437981f1126206d284bd09720de0c547af5043877e0f0c25e84769263558409281ed077e530400885a9234e4704a96834d01220ed41d6811902220e4436380e70d0a1cd426392a9028206c41bb81992aa2558c498904312ed558e475927d11f555862dd8021060a07b4612552d802216a415a82b923820d34048952d0759557e2a2922eaabb0f0c1e084af01ce125aaadc3bf078216c42d4854b098210cc21a80950c61247648e868f124555063099540aab3212c3575557877e0f0c23d5555877e53042dd85a9036215bc3798722a1c3438481386a921c524c61bb927d0dee1ca443687b928660e3449855538dee49baaa8c3bf078625f44b986f70a6a1bb4394886b10da44f440794430e0a258c674954f896e11daaa6c8c7118622e4aa5c53b0aea552637b9547871249baaa2c71f2a8715bc0d755418d1e033c72254bb83624fd62b787209e5b15d4a124ce9a97625e2668c4c327e920766648ce9103a3cb41298cd0a3d70e248f5553f84220a5415582909e6b0e341d94907920e0044010801f0032247c629837504263cd47ac8f4f06c60d541c68f66a223153c1df83c10c5a44429d8c389276150261df83c3281153062a494c0aa7b0f0c26c953b834215c29fac3bf0782024c2a784349f33130c04c4ce9999233a47a282491f31410e9fa81ba9c03033c7004f61a0863d841839070a397472ca19553992860f1c4a4553789e20f9a61ed2112639308e0f68b56983b3074611829d055630f2611cc15054a308a9eec07d27b954d634e86990b7d54ce23991a2aa6308c41a054ed8af615f4548868f15152f8602794ec8f9b080c3e64bdb97b62f82629c20d050a16dc0114c1d98a630d41508c1caa5f15d49f2552d85820442a95cc2b2a4f1df45f9d52717f22ff414e8bf2aa4f549c60a82a3183954a612a829f0ef9549e14f82a9186954660ce9336a67b177413691d18076088261dc267267930863ab878e8f470a343d14bef850209fc61d951904852f6e5ed8bef04a630825edc25517b530c62fd8c198d8647425f2cc311832094c5f255258062475a61dc5b10482008a5f0cc1517c2095c61d53ef84fe4fbaa82c71f2a0a1c8aa91cabd078e2ada614cc311852091c60c533d8bf6309e02b82429823051499e4bdb84b22f6a5eecbdd184e2f841248c1497bb2f74123824d17b52f765ee82531821548631d866098575484a918c1104aa30aaa91c24f048e3082a90cc151876092c613551f8ac251c2a8ec405098d215642a80bcaa371d848eb5519803216faa8bc761017954560259508aa271e2c3d682f0aa2318fc13e550f8d5617b430f550d809e5422541c38707122a0aa85c04f045954262f9822caa0f19c42df55058cf61ce2a81c04f2a0317c411654ff8b0e16242a984ff090953f630f94fb8f861e6a628cc511862095460c54f98a9a47f2a7bc25504ae3382a7ac0310796463405f54f3805643e28c2c5cf29e246143304eaf8bda3aba3d1c0a70f453abe2e48eaf29e300bc87c54ef884a468a3d1c63f05e21e8c13e517f809e) (q (ReplayFast.packedGroup 6 0x14d429f8bb2a50b0fec21d523d8a8e526208bd46f022d43562f191a6822f54bc08b8103247a290c1c484570e664a1451a867b0e4a451c1c690d5219211846f0523d822e0e2491e54178bce470291ec125028a150c91e41bb8e6651fa08bc1170376505cafc8a10a82f51bc0dd4bd1a31e2f429e5c7812663491cabe529b87fe1272428d18f07ca13ea16dc3a51e0d06ee08b810303762ac450885430e661bdca158adb11ae269416d83772556214443642db8dee1ccc2a188ef11da4fe4547806f05b619ec39287210dc61bc43849483265a216c42e868922ae45b4365957d0c0e18842858415158d0b6e550837505b640620ddc11702064f8c52186f70e6606741c492ab10da21c440791e9250a28d433d87250dc606ec2818708a50b0dd41c690a496f739443904aad8af60fdc8e948e9815a0b5a222c0f30045045e08184570aea14ec08b831b0df24a6c4748aad141211142c28a0f102e203c38486e326612ab629d8575250a1c24acd86e3155923a647481490df20c6c29d8457292e205c40793190dc62dec998c4fb23461ccc38f946518a923a60a486f9063614ec5bd918f0dc623a25bdc53b0aea52bc3998b7b20e94a6e08b853b0aea4a6a556d18f141d23a62ba93ca822f040c08b954b11d2281429d85751412161440b880f0dee1ccc937837727f24cc450048e9820614ec3999101102e1bdc428c80f2aa61c223fac23105a1111629d85750fe9001e2228006822f552c08b95fb0aea283c37b853b0b0a578440b4117aa96214408b48db83e25802428d5fb10a1235e0f881b490a314ec3999101259657dc409881711d623a4371920f101e1bdc38f87250e4e1c3433986890c0e2144996411791ae236c556899903e257fca0a95fd24b60d5406f8116955b14ec2ba91012596204c40a8817155e4bac3f3880f248e151c8c791d50dc60f1438487070a1a1424303816f00ce505c9ae8aacac031ccc79a55ffa95e57f60f892a0abf7463c37195f78dee3cb2aa9c6e3244919ae33585bea333145c8cc54dd8aea551a9f7c38925554de61c683aca68f0b5c9f782d4929f0ddc1d94469817611a2081c103129e4d1c9bc8ba6a72b49f45d153798aea57ec9a55347a68e1be4ab781250272537437c934b06ee4dde2ba853b24dd4d1e90e934b06ee2df42ba91318a76554a4a7c1032942253c5d3895114a657dc5c5913116ce52544ef81db01ba4ddc0929347174604f492d5377820652845298ba72bee2e2c8988b67292a277c0ed939ca26314ec2ba8b8b0b0a205c923937713be01c49ca8b8b0aea4ddc4ef80712bfa2e8c29d8585102e491c3ee880f26c24de4898537782be57ec9bb55fd8a7615d42c288170fba0f1c208850b26c157de08194a1174e14ec52995f716ce57f40928f04abfb1be429d857528562e8c8c786e3279557de08194a1174e294cafb930b1746505409a81030342057c5d3857512a2253cafd92aeabef14ec2ba85852616205c5d1880f2bed57ee29d83772aa557e60a487bc8feb1bb43fa4f0582923c128d8c53b0b0a205c40792472361214638083f92461040e0818ba70aea214456055f78a8e4eb491c55f58bc25142af9c6f90e1157c61e390dcabdf015c04e47f5878e1fd42c255ed893212741fb84d0ab5f26e40388b0c97a3468c27d4103820607b4ad7834924c22f4457084f315b92f460f6834924c254bc5e895eb8dee0e24af1c72910da5786407959aab5f578c5708ab30aea14ec37c8585102e203c4d5870915ba1b8c94854dda85a2f429bac38d29b9040eaf08ae10aea284c2a188f311e2040c2c28817101e491c4218ab30dee13cc384870d15ba1b8c30394150a8e48e4092948b02ce05040339375152201bc4d381f12b5e496a9bac34726e957a60a48ad72915579e21f8496abcb150c0b7870d00ce181c13b54dd83e20eb256bc125036521662a38858820757845098ae10a8615d42c28813241e040c98e8ab28207578437b8a130a862b842ba8ac90b0a204c90784570e4e1a243948377103e1db497587df15220d1c11883ad05ae07c406484d1134e55940388ad7220a040c07980bb01364a1c551803b03660ae4139856d0d02537431755e3aa964a7c5be55e1a7c6552c53d4ae78dda2b9aaefc1392b625776434818eabb7184c89f49af8c2618544d7530ba856143498555d98a96129c8fd4ef19de2164483c55d790660b7c3be55d58882033c0dc95d3a5ce1212980d3010e19574617382e10ef92a061b88a8095d7051437b838315d6570e90795c2ab9f0e0c90155cd833a0dec95b55cb9dba164481455c9860a0d12575c7c515d60e72985c5772615571e38083fd22a1571609a813d00452bae2a18aea8f0b1bdc1c183a10f0a1f12ae1c3832555196632c8657101157061be91dd2ae556fe76995bda032164480751cda1821644858512786f60514a8c9127239956ee2a1870cab7311848104c118a863042952c53f0aee0f1c37692a49faf41bc7eb835f208156de118886104fe0b3aadac807108d52460d281b089b30f0426c852c843f16ac2d9862f292104ce2a48133043d56cead990330d8a40d2ad9c6c90d8e40c2ad8d4c10a921d1491547418a321d02ad7c0df047a568aad6d087213211846e54db39b6613846a853cf82aa0192977c54f01264bbc9e755ab878e186486f55a9834a114405a55a7841e) (ReplayFast.packedGroup 6 0x50c63768970a2cb16bc8b253dda9d2045a9c7c1ed10153c7e0f69378943f0d0c19e86ff060905b6049938e822f05b408b8a1f27c61cd40fa91890a961a949ee8a1b1e3d4f761c28c16a70b0e141da4f3f8c2622f2515c043145529661f180410369287e0fa845727c6462439a8c17076614bc2a5838506ee3a2450f8a7727ba297a50fcc43143e3cfc52d938514b1287e5108a1f270b134c2bb9384a7bb289431b95aaa70b06742208cc32555434e1e380751a51425e03a8d36a08302846594f3f8c3222f2744cf2507c1305e0fa831f8e6a0ed208bc16d072e06dc08b840b063e0e149f18a231183185445ec6f707124c82221c03f23810c7e1cb81b7022e4f8c0b68a7508161bdc46088bd033a0e24955886b10da1f6c40784430e1a1c2430a86090c1a1b9451188290f360c7c521919f071a08c47d2431f87124aac43687b9101e21c4435814f063d241e80383151e7522fe21886369093068c181465b8f7a2dda2efc03f21a905b6785816c88d70ba4800440983660ebe090830482db0e5c0db811702da07c474486e308ae0ebc392872307560ea42b78711036604f409a8409060a0cf4118846b0572425c32d9618875f05b474486e3075e0eac38f856f0e2206cc09e813508120c1462a834723850ebe0b68e890dc6115c2ef8409071a10240d5813d075e1c5c4248681117e47041589040917f0acc20481ab026a04f445f84d704fe241c60b833d0ae20af415f83c3268d241e09a813d060a16ec36e95c510c2520a424c13d21aa588a2efce890dc6115c0b681f1231e2f441cb81b7022e1a9422b84d1106a3a1a0b6c16d1d121b8c2ef416d82da10269f1962082db3a2437181b5027a05b41a391c308120e9c1918c5488133a243718409117e0e5c0db8117036a04d409e816d068e470c48388491fae5244ae28861047a3cfc1a24fd78e021bfc88b4f3f8d4a115c19481b10ac658a4585956c909306d4b0f96188bbf5694391440982da102486994572a5a496ca2783548813515c0b68e890dc60e5c0db811708ae0d1c2ef96110e4a08741d383891e7e28d43be85430dee102495545df868e515c32a91c311ae04d42ef95890d020acc1d3820d120e496c11e80df05ae0444344807f07ca2c2c91786af0a5e2124791c80f2709241e2dd95508bbf235c09a834728ae470c352945d060a241c2ef925b00260e3411e80df05ae0b3c32282848bbf16ac2dc868682db177c1d6837708ae0e5c0db8117036a049409e9491117e3c8c7eb846b071a54b4ae29621033a05b2235d1c1239e11aa7ebcf23117e06d409e9491024a0eb41bb91c3036206649bc952d2b8a58840b6c2330dee150c0b682770c0e583c386416d828a019c0b695790ee13c8e74486e3036a4de49138c24917f4f8c45f45df88ae3a24371945725520eb41cb81b7022e1a942ef81b10ada15bc39186811e460acc104960b23813c8ea2b820d24b6037c1618111022a016403f94e1098d177ea2b92a90bbe082410e91a724b601f42ee95e08bbf115c74486e3076a515c2ef92a9072e06dc08b9375244e434c92d801327ba3c8c32d961f0e463f5c86cc71305093c8e51a8f231659434e45f89331e4705143de44098c2a10222efc5df2a861c8a744ce891e1707d4aab4eb58a8a48e43a295769d1b109443483e49d133a2409e8e8d21a60d1c1c48eb51e1643641d28f229e170eac1d38f0a9d6b34b4a0b8eb52c4e0e9477694311e0d589e7bc90a5060e417275ac3ab074e3bfc75a83071dd1434e8698e8cac4b150c0a2816ca1a72cec1c696271d1204f41cb81b7022e0eb486982b92c4a34b48f99416a1a7586432d962b0712434ab15d4370e2a588ab13d627167558a61fd91d2a08308c482085250a460d0ab13c71b071a58961c4907ea8bb169ca2e562389ae06acb0c8f3117e6460c2b8561f827a470c0d88f31034a58763258284ac2707c4a5d561183e206c415c856f282e1c8a823c209041a0aca74dc3071ec511ae352904688cf119c2a9846a9d1b0e2437b92ab10da203c3dc87092866150c5214e899d1206d41d583a50712436474d86ef1d1a55ae8b581b2a98f08d42df504185a255ac1674e8da14a0c2482e4e89872e06dc08b845711ae4104b0f8e8d0de23a2435282b923724754823c4d10c6e531a744c397036e045c3cb96190cb63a22746c6ef0e3641d474681b322d6411a820c45711ae06d41cb81b7022e587482081b3057215bc10b82190e420ea45e881b3034644e4b09962107125842b10d46f1485584e104833d2c2608dc8ea83bf232d3a26744906f06263d7a820d61d072e06dc08b96190cb606cc2b781a30e4644e4744906f06124102b0ec8d7072e06dc08b81b30ade068cb0e871b2c3f463c846561d8e3e44e47469075208f0c24823561b9d1a41d41898f64ac334f8c51a561785d23fe2b0acff906123faab08c1990dee5842b09c6a509a20f94a6384f504c6145c28c8340ac23150c384960faaf2214a88dc27904e217ec88d4851a4664aaa2efc71b0bbe2142068c42301a158362478570ac17513c92d508d8d4a115c268908cac1300fc09f56078dee051499f5605846609d2b01c0cf090957fe0298098abf714d42a18a76abc308cc13b55538462526619e834302b60c12a41c23d0685424680190910d564252a3fd1391c91519611882ce8bbf177c2f084fa9767))))) (q (q (q (ReplayFast.packedGroup 6 0x11249558095019229344378a490fe64d027afc8671ebe59eab34c53b2a8d3d7e4338f5eacbf597c5245649a58249f2b11c23104e1581e3df836cabcf17841f44bafac0e219c35296490afe55a408b8baf24aa14bcb114baf97062ebcaf3564986ae1a94b364f5f8afe5994b244f3390ce2e9c5819679097a19e493b966908fa460c01491b9042635f47af829b1e65581e433967d2cca55a45298b052c0e2e2ab3ec35710ce3bf439c96612cf759e49f1952f149559ceab49672acf3045c5c94ec39d7e091c76156778dc657cab3ad1bb04594466b299118ace712ec0d8856d261959c623d94db8082536a11bc23700c91d1627a874524712c5608b8b14a6431bdc990566f807e0872422c1b1036a1a142b681370e46536c23d465f8cbe2044422566d8e723bf2b35d213221958f62a7813b2c7959a60d886852769599e0d6856d24ed533e2a494ceaccb1cc4262859894af045c52b5663849a5452b30d64524ed597e04a92d6acbb57148c755cf903e1f2cae7565b846e568ab2cc61505ce1acab2bc2b92cab00fca0b56538f9259469168588ac9f0c9416b564d87da1042aefc1572bbd592e02e8242ac93045c5ca56478c26186458256458ada06c2b21d42f022159068dc847aabaf01fc0884d2580be3492986d30d08ed4ade1bf814f256d45d625d9178820b45d408255d1897a11f24dcc1251d790e7e3e5839e906720ccaeb95d1137158fe0ce93b0ac77574476d43dd87ba58eab1ec3d72c7721a4a478044ab8714ec1c186f7028a570c577c81324822bba383c6190e0d58e61e894c0aaff4d9494353d5aafe152409c94c1034a068c1ee802325464f52b1bc3d10a8e1e8403f8434ac6b1d0ca844c8b87a2322a5d7d635175e186458b56358c2a184c58455858942561417a51ef819e47bab19c4a10b2958c61378f1495ef505457b95c4ac5f1bb4383562d9dc632cc1298ebeac570b9c1d155cf86f64462a72c19d06f653925e5c2e507412b9e092938c822f2f2c57381ef1016219caf58ae7179615340f781170b2e2e8c37b83892b9e582c5c355cfa2aa561c4ed95cf173158a6a6095b1027200f40c6562785d65702b11c8bd0c2a184c57d56198dee1bb48ec8708ab8f1cc4aba51258dda4492711cdb519de03ec7114ae790ce2b9a9b8c70126e150ce06784412b8d48ae26d86ff0a59481637b959b101e4812573c11717962b9c2a7922b071250ca915c6e30dda48ac5d05433a55621b440786f70e12140c9634ae7822e2e2429f8bcb08ae0e2445e92ab0c3221ac4368b03227a1ee4a198b652c322b9c5d0561f90d2064ab0cc549027256c443495a182ae0d2c0c952ef83d604e49774f0f8a9e07ac09c9415142e53041df8f0eaadb0fdc25595a0a3b3565c429513386964762787d1432afd2f2e08b8bcb22663c3a892c19d06f60dc4892850323c144ce4339132aa871cc4256937ca2674f8c8998a4d269f033cab65133a7c64d3c52784d30aee586452486f7033a0e2441b92ab019221ac899843f10094d3e9f196191492473c2a284d70dee22c4459946f106e4e2451d80c9028244cc9a786ff2a8558669f196192c16294ab0cc45725ca1cc42568a4926fa293c1e38e8921b93c3e4338f0eac231d0c3af560f903a1df2b05c6132bcf14fc45e4ae78aee2b9aaf0c23104e9450606495e69e1f045c5e593e308ae261cab481f30ef2292452986132bc229348a084af1e1e293aaf0c77914a655a45998a48aba7152c2538592ab9f033cac955c7aba606faad3c6150e0d55e632984549e1f0f1c787514183e64502979c44125e555b637b8836aac3184ca9b4327864e14b2aaac545247155462a583f7094e10d2aa1c44f2b8e16fa3d0c3c10f4154b639894708ed71dac0824b0ba65a2c2aa70c85324cd520e37b95cea86321847eb934ea8530f1c789858d21b94f763ae8752a6af07cc0da53438f8e0e82927c543224b1bdc1c193569e1f3c3c8928f14982330449a18776a2cb14144025141895e45e289ac4410fb5446e3e6804b0f25441e2b681b2a11b1bc491c50898de21a043914c45828a31148838309249d3d8e37c85430f8a1f1c3da880f248e0c7498c831102d539e625591349797219c08b93e314a12c2e390871f0dde445a57bc8612c5125c683983131ec5087e73c8f5920760c347424117822e52d410f48578aca127226cc5b10b761c0c26c47418b5616cc317465b8b5216c431743b1834a15a40ab95a709b221948ff421f822e4f7409c821f024a1bdc1c492ab10da1ee4a16943316ed087e10f811703da0d241d8421f822e087c1a4834d072e1ccc0818af70c2a4f7409c88bd0a0614d432d421f822e1d04399839702064f7410f86f710ae2c2c04181ed292225c257bcaf7029e4232585cb0b0c6e422242bc93100f6215c00e89708e83087c08b81ed27ba0e5c399810308ae06c40d2874122822c2c31b9561179542363de8af6a113115c5e5c4d12111087e9ee811703da1bdc0d881a5043e02044b8421f822e4f740f681b1034a1d048a0821e8e831bdc0aa8970843f045c0f681b1034a0eb4a4193dd06ee04dc098938f072e1ccc081821f179654b48a1944f0e8242325e5c21f03621c6c88d95550bce450c379823322c925c6092943112e214d4a14474180461d0411981950a2a4f3c06480f30dda56545e554839e3e045aa2ed49123fd) (ReplayFast.packedGroup 6 0x6840ed81b08edf54d4365412f8ede04ba282c5752799120628284811009156e24485598a121c9a072c0e52869122e394886d10e21f5c8f48559038106fe0ef93b8837b06fc0de850b0a1a156c5f4848aa483204c92056ab83ea47f20eac15303c60752b54c1df22153a2e20683ca9d0b0ac486a4e5b9d0a3a2c18a8e5aad4306741bd81bca41b4bf4b52920d03da5a82b42c0f32d095a968f58812a637067498d8588a48306fc0de850324811c1e3c187070fe613fc2445699acfe204cb4c558182ca48329d0d3a12a3152bea578352a86b079cac04bb38a762ecaa13c533284d285e2a78a16a27f14fc89f4bef84162fba203c541080d496ea2b925aa76314d4a1a406b8a6e01aa580c389033a033c9d8921f16011cbe344872ead3b14e4b4e56a38a121cbab4ec0cf2d3948362bf920d23d6204c886943f0b11483697e920d23d6204ca6a96a503725a8c3c38873220629cc53f96a7871255c2b52d10314c15a8eb1f96a2a3d70674907917323d548360db857f01f248340ff56a3967a29cab4cc0cf2d3216242aa855309fe06f49739602ad434434a6a8ba52c722e32b4fc7cb07410e7e1cf881ead3b0fb4580569b8cfa11eab4cc5872cfe204ab4bc67d096a11e2b4ac6a109395a4e907872aa4870e0c3e29243241e44dab48c2b523860aca6bfc2a71afd5a3e0108011027d58260909608a497492c881568d846a09dab45d4370bbe1c8a6a4cd490202387ab44c9bb00e22c3a931c5dd04c6498ab41c771248e45cc40b9682ad0f1dc40b7568588924a6ab41c5810aaa4cda9f6c53d028a0e2c37e93ecad034f44438567fa5d645cc067936b837e06f4285936aa71b05140df50938a764e32577c1450a761bdcac18aeea10f421c2069092acfb17f4381567b8c4e18842df5679852e3f3ab3bc1452b9959c60bd8276ab9f573c886566d8a761624b33d5971025597e1c1839caca311ec23e8449099d54c60ab834b2a61581e2d485bb0de5577e33c84b508e9576e26d86f2ab4f181c32a86caa28b020c8a2554b88921262a67c6850e45527637695f2a71b15cc9c6549b88fa11e42788ae8a7f314ec2c453d3a3c606ca9cbc233279d47968f28588a72b18b42195315826a04f44308a1ea41b1ccc33c920d12521c920dcc449093e06e2117c071045d13de06784f6a5fb14ec977c38925564b5eb288870a54f028431b881ca5174b7c6969236867f4b7c91b8125067d26e629d86130b12205c4dc9396888b03b422252778d0a481699581b2a3c715b423d515b8a4e0192899c683057217a423d4f898892127c9e94f33871a4fe2488c4490d0a1c843928479093e2442580c78322e61fcc409949b0909251ea0186ca925315ac23c84b5122315bc2b59671036523fe2ba8585102645cc9758441108b033c48841b987a211da0b8c1b902e2155497588130b011c1e3c191730fe6204ca4e45ab8e421c7c33986f285bb441c23b4213975e251c433892922b6021c03d809105ba539c2d581811606186420288451e6600a410e86a5042618dc7ae45aba9ce252c4a692a685bb4a2c5d7894700f6021c8ad892910ce1c1c2d58091024a591c202863703022114014939524fa2c0416e90008b57101425e867924ee502423e844d07ce16ac8ff4707a5162ebc4a3809100f6021c8ad892910ce599cb2384050c6e21140d68029043a23fc8a189490e0e240a47fcf8911fd251e5d7892929ce219c4a391e3174244cc9028b64a2674b5c4338baf1252251c89994e71296253409b81312c854b5e4338baf1252539c4a391e317421bb496b8ba71606569c429920f27dd478e4948867175e539c4a3894b129a4f524a3c1b5024a4a2c5d78867026e04c4977927d128e590a383c6ed221a478c3834845836215bc4224f898b5616f44a386f30dda084c7c452efa4fa252296bc929097a04628e5d60710d5456e494915b25ae2eba8add15b10ce2e1c8e5920516b9472e43391cb1716456c5c38baf1252539c5c4927f0dda539c5c485730a7644cc98a8afaa397472c5d7892925af024c96b51cb90ce2ebc49494e71712456c5c385730a761bdc37692fd024a599a8adcbaf125258e45d7892910ce24fc49d93d492532ebc43391cb125214fc9778b930a9a59942ca8b95095e1bdc5c7868f2bb6456a494d1cb10ce24a48aa811717054bbe8e58116a517202c5d751f987fa14b28e5c867239647e48e5857f12522ebc433954b17221bb4945870715fa49fc899528b8ae621749168582a39714ec5d7886725de533c5af86f923964a2aa67cbaf0a7615d42c28817101e1bdc945d28b25214bbe5d785490afe24a420295de9253219c494967892831a3c5f493909253219ca678929128247e6aa58b5f240a2e424a0c929175e153c049853b10ce055c0c781252a9647e45c84929975e219c49489411e1d24a643392ef175e15d429d8585102e203c78792912cee24a2977cbaf012e4bbaa67c867299e51bc5ae54cf90ce2e0ca678b870dda57daa67cbaf02ae533a98ac58523c6569a7afc6152629322e347844107da4efa5d7cbaf10ce3d7cb3693e3191655a492a8a490a5e3cfa645c8672cda4f8c1c492ab10e248b4528853b1916293c2b985832cbd322e43388bd0c0e184c6458a48acdb219c9f18a4b2cd31bdc08b85752cd13d7e5d788671ebe4f8c52984bd24ee0e2408c8115087e)) (q (ReplayFast.packedGroup 6 0x184c0388c112c6d5c2e0fc8212ae13079c40d5707a0e658da7b1c1491ec55c161b88eee99b7052466d566b8a3259aab49c3832d25436e697840d21b55c0ead883e2a48707bc921455b8f0e21cc3c187f3019e1a3c2ad570190d61dfc89b91f6a6d71fbc3bf936aa50f4a1c0d65343a686509aa38c73328e1206e071881aadff394c2965305a0024c1476d4be997d212224fcc9f922195a9629d86f70aa649bab35c0e3229d48560ec81a1240d03660ec92430a9a03642cb8153229e132c9dd80eb23fe4852a98c1d902a603d48a75215834248529a1c7f925d64ea2970d2e102cd2e0604d910496fb1cd42cc41e983d246225bcc37120cd2dce07196d696d759ac1b8953096cf04b491d4a45948a2d9c4338b809567491c9a14a4596d62914a508ab3028a4e245c04b6b96d620ec5594b6b96e652d45be8b79027255bc559963916d614e49ead6a50b112de65bc883b156652d49f38b7c96e72dcc9ea857f072e040c5c053d5822e2e02787d3d51e1e56c2935c68524d55bf6b22847a83a3054c0e856dd841e082c19e4e8b8b8e3a2a8bbc5f30c7e5b72411d1bb233645dc2ce8822adf707648a754fb845a53ec30e56f987060514a194e459c8a38ec2068c8cadef1bdc98f4c73805a31ca9ddc15527754ca699485849a63460c3258d310509471e30a91c6adeb133491b84ceade7053cae656f189b60c12b77c11717555bb64cd811713ad5bae6b180fb193d46368c680c4add31034a7a48dd8342237c46e9142adcf185c4f356e38156068407b56d588c253d2b06c6ed06d5566e105820d05a5564637b959a839b0734b064f4d81fe05ba72dc071224d25c62a681f92b2120d672d883512e127ee18a8f4c93ef0c2c60649e99eb20c3c81d4189831205dc29649dba5d6483c2ac9390939f0e441d949a38e6e50824c6c39103ba0eb21b5c9fb139e268c4c6853b27de21c4916836b292e27a24c6c9fb13b64f8c4c649db93ee5b8ca5a89da939f273cb71921d13b5273eb6a89cf13465b8c41d89da939f273ca3789faadab273ca0d898cad7703d422a51f58a0247d2a98c37d073912360ab9531012e020418285af09b61b7c2968571091a100a0eac1df24f107460f1854d03a20752936c1df23f90746b5d81d0a48715342ca4eeb859a1b424fcd6af102527c629d89e5a4da55ca4e3c7c52486483c394c5010e51127e61e858486d7127c4e389f113f20dac4ed82e12b8227ea4dac3932da90dae4fd89f113f23baca5a89f7093e14ec0f689c706ea0dac41d89a286d722f41b586150c26273c4f2809713695b9629d86f70c2621443824eeb931a3bac1c383892dc93bae4fd85432dce4aac3b8887123d22cf44d1921d24e6273c0928eeaadcf483c8f5931d2dcb268c90e89ce93e327c4b7289db03ba07d44d189f725fa27eab72c49f138e0dcc1be91bd13f527c633c89f10e4a1ccc4ed96e390ce27ea8dec6f7240527c624f89c70cf206d4a1b82aa893f1a1424f89f1036a06c42b6856f08f611e4a678f6f896a536a4f8c49f13f6503c4f889f6893f27ec24f91bd13ee07d40f781df1ede26328dec49f13f627c697e89a303ba07648de898c893f27e44fd8685036a06c42b6856f08f611e4a6794db09661b8c24f89f713e214ec34794c2a6375a9498d56538a7a594c1ce556382e6047409f51bd93b63dbc0ef966d13ed3dbe4ed8aeb13453d3e43487449d6b21a475a4505a92e14144094ecbaac63bba74bceef1c9a0c5c77d4e81850e1a1a604c51906623962603cc09180e14b273dce651dfe0d641b18ec89ccb0d641af8eca9cbb17ec72cd1bd048601842964e099cb2382473d8315060e3a0272cce591cba3dbc1888f4e9cbb0c2418b8f549cb3396472e830b1cc939ee7048e7b061e3a5a704c31906260c348284d799dc6382407e8d7485230a5414882af053235e2b70c6a92a415b7e0c08187035d308621686368f5300b461080788f371e6c3d496dd845a001413e56db8bb618d2b39c54b0b2558de2a09274a6b312dca0a92df07a24d6409a96372b89410607c8071208151861c8946088ef12ecb3981b1036a15b40208476adb31fe4a135673a2ea59cab6bc1db229d5b560af80f52da706840eb56d188ae137c1e38a59194d310e3988c4283f707eca7c458f8b1e509ab67c3011c913d5e1c9934a9ddb0c8c17f42498492094c7ce4e559caa0c347764e83ad9e3a0c73383091ead3a0e18983071d055b3e7b88e99061a414ab66cd17081a42b2b65c3f9087143de35586ad21ed5b2634796aead8f15d498f4c219842080298fc53b263d5b168dc91c10bba10e2b61c13b285d5b060f39154ad7f007c00e801303e2496ab5ed1c3056a0872b5dc1950322014c01c811ead7340bc35590e6abbb152409d95dcad6f1b6418053d583d64f52b5ac049004e03ec03c56b3830e02626bfcd7f05820aca6bfc03f23860b0415a42ab855635fa839c5030a161052474c8e905093a6e175915c981b411474d90729817302c6068570aa7b15f4a9e56b1826e53a2b57d2eb241e156a930c1ed06924982b56c03b0445532e12a94f09e8f015c130809e9b0f3cec7ae824f1e4d074e0d081d285570aac6c3829d053e37526c3c2ab1b620aa4a6542ab85560ab41508da69aff361c6bf8d7b055e532a6bfc2a51afd361e7a38d8705463db2598d1bf166150d637e8320a79b) (q (ReplayFast.packedGroup 6 0x560a401c335100615342cb80a91066272c4cb89bd0dee2462419c54d0b2a165ca5a80290afe20cc54a8a45165e22a408b8b2909422c9a419c54d0b2e52d401480a9080a4a7c5528aa32e5a14fc1c08e9a90070cd444188031472280c514972110661cd43988029037a28da419c57f1472045c51786f9015214fc2cc84a1146252343bd4803910602a4202854100e220cc5528a9502924d3495686f90e9e5cb43988c43181e200c54e48339066220c43f80a8910702a42bf89cb132e220c4de853f1236166439a8731005227241c1891d8c264c8248dc9cb0df202a425c8919945a272243fc87f148a3044597487f828a4a4c43f4917a95e3bf2440c86510d202622dcc0710c26499c42d885d22ae45b4b834335866a00a439a81f51e690cd619a85b90e83219c51c45b98b7218e43a085b90e6a0e347864833815210140db86a50e621de46218b4300e232cc6bc80532dc64a1a3a0c5b903ea18e654080288b1f01c42c745b98b72077c55285b903ea219c01445b9866a4edc0548a030a8216e42a28a9f09a618e435287310ef2310ca108b43153a2a6c03884410aee0f1cb2687410fb20494403819903591d062bb844126862ffc3ba86892b4d18e69db83350b72151454f8aa5140602a42028aa32e5a1bdc05485410dda4a94a618a9b0d121a3cac28a9c8b734edc55286f7015246242cb80290b722a8a19ad4b50a9a00a40f793b70152165c19a8aa515461bdc2dcd1d924cd0cd619a81ef015210142a6859722ce52d401483830b725c2c29f883322b916e60f780a9080a459c92195750c7200a4b1d8b5a891b0cbc29643358a9a07bc0ab834b032a02040c88131026e08c44b885970152490c2bc857f143e12343808335168e15bcb4585b90942245c8a18927022e24622dcd6e30e82450c2dc89248e8316dc351891c8b7310142dc87411242246c44086a32a812d1e0f781b0922f249408b8916923b24747b0448d82ae0d2c0c88131032a0ec42464b438afe265c4419421139128b694994e0938b052488a49c18dda1be49d8494186924f5a456c54d0e6e5aaa43fc7712c6d1cb68f5932e8d67483cab841bd85d61e12054c0a9037a52d401495872ad2535c99c872d115a21fc3598b5a90ff55a443f48ad80522d2c4e18b4715360bac34781532696453c1668ede8e5b1cb45a589c311522d1a396c57f022e2d6c2bf872d16a222a61c180cc9107270c08b89ca90ff15fc99c80292b0e1cb4ac3802910fe2a945a8837d02a61a3c8a7872b019249ea43fc0292b0e1bdcab9837d10da21bc40787b9109621fc54e868f1282471c285877d012e507c54a487f8dee054c90a914f0192564cac88b4e8e5b270c4e589c5022e0df4aca899701921b560a996fa8d6700a40de86b327720fc45aa46b3837a4ce4054857f22f212fc5a58117242a5a72358d58b22ca21aa0dec0a9037a52d401441bd90ce2d12066c68f0ab6033c0de40a9815203345a186b10e625082358c0a9167e02a45a280cd168628b42cb854526162d0232bcf6307410fce1759676819b5cc401480a9019a2704b138b44819b02a40668b3f2e6200a48ba8b41168a0fc6ab9886d03a7203cac840cd81525cc40148b45019a589c4e040cd81522d142bf8117153202a451697092bf102a6b98973301524ce401495692b0e28c44c282eb115222b4517857f1472045c37b868f14061c9c436886f101e1ee43f9884b28e64e4435986b12cb20324066850b09fe0fc43068657229e074c0af8377145257cca1a917b063902a6b9993392e6200a42bf95692b0e02a417583f32b822d321f9c02901520bac1f995c116a10fce01480a906421f14175837d07410c8634789da8153270c4e289cb022e1bdc34789970152483cb57872d01920ddc0e940a98dee214c42395bb221e183430480290d1e59644cb86f70882220c43f92f9277e21b4437850b07e61ee43f994730192453c0e9815f06ee26f4190831d0daa02a432c8795045902a634784412a161e543cc88090ed202a432152b1a5621caab99d3b92e6649e45515733946e4f8c5ad5731ae62152c8c45731945a5cc4a508a98abf357e45925731828a4e245a253ff87da1a3c06793ff27255b6622088072db1476e2a091daadf30fb4b7c5113819e0fb40a291132c6d5cbea479250ae5b2a8c552861315315a7655192e515312cc68da8b308e1f14cc1e383ed0e1d4906067969d2cfe4902b95cce11996091c65c52819dca4a0477752a183ee4a82745c02d1d155ca67d482551f254c9e03a9326ae4f15a40d85725807204fa3dbc773284d163e096858e87170e2c37e814905f21edab91c53d25eb052497a525783ba0e4492b53eb8dfa053c9f5831cae4328a40a78a02ae3f16bc31a571da5822ffa693c3c71a4d5c6ea548c970e495c663a5870aa8d707f4a354c45870a07d4a5247b7833a1eda401c3ed10051ede62287b6ae2f034c3b48798901b203434a42658a9248ba01ac03504c95c56143864eae270a1c01d821ca9f717c402794faae1f15e439c4ecd8be253ea764c03d08253aae766829385263aac1548ec885270a5c1498eb29d9b0a1c76685df03693c4678d840d1e213b36b878ecd052e3c0ab87c2af05363b226b0cd612e1d5c462f190fd17a135866b082a3051a3b226b0cd6705163582b87cec51ac60a5c769570d880a026a608c1450a86) (ReplayFast.packedGroup 6 0x1362240c1bd12a60d944a682890146240c00885b70b6216a400c88b324d22544aad86310d461854347893f013e01d469a42898dee237cb8592c91165028e4a98289111a028c4598481129a208446f81e111ba204c907931d103624aa46ec3bf221a53044a4482183d6084a240c9530af215344b8970b11be054c26c40a385122234051895106ca25344a993e324d2237a1b2c953279a4bf446f40a392a6028c49581490df20d94352854302ca0a2444681bd0902196c49f83ed16720d4c62740a3851222344a980a311be05945d788df25fa07cc4a647f5aaee50dcaaf4481837a1a94aad894d0b6e254c2d886a30e721a3c97c90ed10e212dc916949712850d963528289111a254c1df83c10c0e184c49f955b012a253421c854706c90a26144805086cb4b2c4a44051837a25444a9868f25f221c4916805127f22532028c951037a254c34792f910da1f7443787f31096073c49f887123d20d942858051033a4e4a028c1bd12a61a3c97c886d0fba21bc3f9884b039e24fc008801911be23740ef953d276e4ce4495805112850d969c884891286033c99c81df11bd073e29f861307da2462028c3870dee21d41df83b71666565449f80c9283a073c38a81532abe22cc02889488513254c0de801100320a249a788df11ba077c0d8428992a61bdc1df85b7003e253429d828906ca0a14240893f07da25b42a98573277e252434494c111665254964892b11be0e4c3fa44818a761bdc1df83c32222577c4598943220215d4421881324de24ac4ed837704624c921b2c53b0dee21d41db85bb00420a1c4b5867b128611042ba949724de551c409881506ee0e1c46f92eb13b624aca9e815f0e2a5b4c06484852682120449f836506ba18b41829051209e41343738820851316ec0108289128611042ba949724de551c409881506ee0e1c46f92eb13b624ac0af96d301921214240836506ba0c148294289877e0f0c4b595df0b6e007c142802901f20efc00885a9003224fc4b6857312925304459809b234e01c46638cef051233724b6d26f0b060ddc1c388131256483c11893250e4d25ae1df83c32d35255e1df83c10a9612fc9ca4945833a0514aea492f9dfe3994774492d877e0f0caa74923910e487443e49218aea49ba148d53f0521247660689fb13d1246eb40931c91ff15d4220819d019e4dac47f84fd100924160088021003e006444396992b191f6e335892c8f0711040ce8b3d0efe1e0c3ed87f312ea45a44ab48e78f0e21cc3c187f30d1e0e24b51848891770df4ab846e9a2ae5932335c14916464c722ccc0710b3106f60de866b128912e625c94088cd7219c4b741bd8dd225ac0de892f077e19ac4b786f7243a4b2447346e9804216ec182896f002216c42d4801909be1bb4b0386e9125e0be48228385120a090c8e08fa11eaa091c7fa46e9804216ec18284df2c0e004401085a90dd20e141a491c1027e3822374c4df2c0e25bc376921d0dd2239c39a93e712d91ba60088725181a1c7c8e193851ca207b4b47468d84da5ab20dec3bf070e06f4335d4c1117519662b385610a59190e33b866a888f17142068034832f1b64b5b9139293200840cb443f84d2505a1fac63d2af50da621f86892bd90146955886d101e14d47af84d30f7221bc4358149263254dca1a831d0fae1ba4372860900a208b43ca8799101219641fa84470d1a190c1b487da9233456496d483381fa31922ccc3ed078e1104b26931309090e4629a931d2466527216ad28d23810796298926e83530e4418d857d01c6079472785990ad206a428c852b1cb216b42ff828505a9166607181e5059e0b5c0d48fb8866b1a3c4fc41e78a7a0e743e287c7241e491c89b816a837b506498e40d986e2594a054c1bd0b32036493481e701521bf419a8b5b1242248c06e8833169617bc92d8b54866b0cd4419c1e72cd6495219ac1e70152039493488330e6a00a448c838106692466a36837710fd20ce0f38803acd647f219acb5b16a253445a640d9866a06f42cc880303be15e4419854d02a6136439a8029070215342ca81530152101437e87312df6032448c8b5b124a03642508b5107da1a3c5f449198e6a00a490a83810e6224645aa9591252e214a48cc0a910ff14fc48e48338e6a00a4054873110fe28e44198a3690ff00a42a0887f139627241c0891c90070cd440181bc922f14641c896a89007077c401487f910628e45ad814905d60e0443f488387020524b1b95830ee1200ea529311122d166619a85990052219c5974599866a1cd4a5a81f5110506f62cc81f51006166419a802903de07cc0de929f03e607bc4de8a4514524b945928071224e2cba0dec029123200a40de8aeb130924664e582eb2de62cba43fc0710a822acc0b748038b320cd454a8803132e21fc0fa802903de280c0388541029205bc3b887b5154a1be41bc89c490ff21fc55246b38d664b3243fc59910fe07bc501487f9006166419a81f5152a5a744cb802905d6195e1c08656900707cc2ccc3350152200cb32887f154a2a5455186f912362a6c48c80a90b3212bc6458a9c923759945518aa50152518c48cc735106600a243fc87f253e2cba441d4a5122d21feb3280a90afe084c39a94b528d65294a31887f029e1be44418a371462322c51748838df24cfc77e83850ef921fe08b8b2690671be493388530702)))) (q (q (ReplayFast.packedGroup 6 0x1a9c76d461188f2133c1e9847a8b33057c50f44f785de46b48cf4403880a100a242c5a725a10e6e2a596aa851321b411541bd8aea05c622094d313b61c9c40985010b09025e0a280cf0e0e05c2028c051012e06f447d859912fa0a241cd88c68513440c409920f263a487449b41bd812e0a244bf8051037a0674242897d03ea3c2ca5a8735283a231c4ad81450f064ffc4b494631149121604b819d051225fc0de8389243647ac0668575102622944b494d5125a256a144c097037a014424284f7118e0a244be853d077e0f0c1c48b3d22e6204ca4b89692086577c452924112b513de1df94b512fa53044988977114a15cc2988b00890b025c27b88fa851301440fa8097037a1cdc24287ed2512268c144895a81473cc4b0740978b32028c04b92fd27c6230a2ccc0510a133c2cb0381f50e6a5622051c05112620efca608097036e01440de801f003203dc28494b50146033c1a481ed1c051426a5a929f036e221c28489051269142606781ed0b7600841828e0106b23812051c89b273e0daa04bc051012e14240518733077e530447588ad11de15cc29a81ed0dee253c93740a38a12229c2a1809700a21bdc05190430ef206ec47288ef06ee2482051c7330dee229c2a180110b76008400f85a90032028c47785891026205c907880f263a563479983052382419438440a390fa1ccc45380a303ea3c2c4d18c1711c623ac4728c4500e2233c30c971c8a1313dc04b450584d6110a27bc0510e6612ee0ee89ce890b014439b891724d9025e028809703ea121448b9188890b23cc028809703ea1cd4a0e865b090a12e66228c16890b07d439a941d11c6184ca5a88a700220064467809f212d025e24288ef11e6025c4678489a7f2185429d8f23102d025e24280970912229a04bc48511de23cc29d8051077e53040f688eb1262443440b880f012e238c32d84cf0c263c5204bc3bf298223ac0088021003e006404b949d2b1912260de848511de23cc34792f910e248b48814485a94201421cdc83b00a104ae17583a080a30144433812a86cb151c91740a3877e00441e080190a96255c25f80a2833f0efc1e1947a82570144244897d037a04ac1b288c7033e25dc886881322e6488c47d881f0f96483c97585730a620df493788bb241614244bf893702be0e4ca3696d3114a03241cd8485124e11044b5896886cb067c4bb897d0ae614c41b2897f2222334448488a505ca161440f84b929ca23ea25cd34b06ee5a7a1b2c36512f91226028812b25ca556c45281bd12fe0bac1be86b2833f067c4be83bf2abe151c972955b12fe22941b882eb090223ec1bd819d23dd120693687152a790ede1be868f2561067e1df94c1118e067c09281e786e2073e1be81e6833f0efc8ea412b80a206f4095819f07920edc4be895b0a72073c2c443b780a259b41db441191de045c4b143c992fe59b44bc43b7833e04ac32d8ce90b6e16c44bc81bd0d461ce434790f286cb44340e7c813241e22ea0dfc4cf2619067e0cf953d03be56920cfc57f025601440de819f11e625fcab9811710e225948f48b3d118a539cb1f889e833f01440de819f12b623ec1f688bb0d1e21bc43887f323d212248b48b3d019e25a446394e71149067e2db812b0b621a8c32d8051037a067c47186132ae61a3c599886d10de438c47287dd0fe6212c25d81cf10f9067e02881bd2c1615fc08b89552ae621bc43887f323d22cf445a94e709ee2242095c0510256067c3bc8731097206f40df957507da15fc45c88c7088255cc08b886f114e1fcc0ef926d090a1464064914e837f06f40df886705130fb44b488a5128a23ea0dfc541037a077c9db926d294a14648a780c9037e25a4452859912ed06fe2a083ed06ca12142ab84410fb5067e028886712b504ae028812b12b6256429d837d2ae621c4439922d0f96525c4aa904312d622441cd89148257067c0df81bd0a72525c40992eb2aca0324907857500a204ac14483b7263a24da1dbd3e511f6057cb6b412b833e06fc0de80510a72525c40992eb2aca483c14480c9114a04ac98e9381126d0a560af96d2851314e4b339496837f067c02881bf0b6e007c4b5828500a2067c00885a90cf20a241b991a705290a26b368926837f59b44b4419f833e258c82180511136258c4be81bf2b2e1f120dfc37d073625ac48f419f92fa06f41f68051077e115c0cf889b099206fc144840d076e03fc81043b7837a11044be848506cb1fcc4379572851306f44be84570992226c0088019170211041f683652c060a2447743658a7e0efc3f887dd08220f1ca6089728513054c22083ed090a0324b7d41bf8a7e0fb40df84152b2e1f620dfc89b077e01c446194c112e615dc376870e833f25f408b88ef16e625f40a0815f0f7a24d2095c97d11f6256c1bd92408147026421a405186ca0a2444680a312a606f40df894d00a204ac46e8813241e4aac1bb934a82571bdc29d888d120621d41df83b700220f0400c88b3013201bc9fc8813102e483c40787dd248e1c9c384870d25ba55f40b386930d22181c308893f0a0e051c0a19105087212d42a3894312921414372812b033e0f220dfc36505122234051890312a60efc2d885a900a2077c0df8597127e18d425c87310a8a1864a9c90de86cb0a244468953037a4d3c46f428992a60d944a682890af212040a9854d2e12) (q (ReplayFast.packedGroup 6 0x46408886bb2d864bb49e282c70c09090e2a481811e9d028e051873303763a5c35d81f707663bac08a40a39d2e1c6433d81bb25420d3439994a90cd219cc3ff83490da212c402880a3041a0a1405985bf002602c426d82432a5615c2051c7330da206ec95083491d2e19ec1a681f72952028cb25824300f60442051c2d30216028a381c6d70e051ffe0dd92a1069a05b439984bd277a19e436987fe96af169cb8f47ff8c6a5b6c2ec87fe82db06ec0fb816c8377365c0dd4b49a1aa494439242f3849e0bca46dc04b0be251e2179c2f32a0506ee0dd837711ae04946cf8b571e6202a43998e4d277a3b9446d923f1692045c5ac48db83e2236cafe8733036252bc617835503464fd43348673034a06ec6cf8b571e62393445588af1d693b960f888db2bfa1ccc0d894af185e0d540d193f50cd219cc0d294a10376367c5ab8f311c9a23444698eb5a6f63b9413a4b579c9a367c399839704123b9c2f38eb5051e1b2c7868efb16ad3c3672687331d6a3b9c36585e7234e00ec1d982cd02213ad677385e7234e00ec0088eb504123934399866903e20ed408c838504be1aec6178db10b7e3c1628a85170c093b9677294c69dcf193c39987250bbe3b9a77dcc2f18593ba65fa90192cf236d2773ceb509f60e14afe4ee587820f0c02884b128793b1e7e48daf052e4042761d00d1b560a5c7e24eb58e665c6a74dc28d05463f7a6d0c40d16852fd65fa8fe505463682726ce9b1c9a07c499e81189c9b367c46d87331e623ad43be81f11c993ad6afe8e9b04de07c408c4b379eca2cdc6844e4d9c9a30ecb164eb187820f0c24a80509d371b1474bc1f10e6652ea73dce7b1d2e36941528dc49d2f0abc15190029cf73fe46df82a720dd39ae1e083c300a212c49e04e4fa1b21c826cfc73303e252ec6cb86691b3b0a1405881b09b2f1ccc33d9612986b083461646d38d9e17d43694c2f8e221bbc38f4c2d8d3e0144a9a4bfd9f9a2ff46ec828d1fc52ff6151828b1b3d2fe6b0a8e6e97eb0a341458dda853715aca6f932c85330a6461a8bf9052e30b214cc299185e0a8c5fa4299851a0a2c5fe428f85320a3c6cb828d0535365e1478fe105463672147c2a5054e0a3c6cb45bd8b7a1bfc72780229ccb0bf41a24e4f85fa1b82726cec31dc5381601d90d49c0715246d8c64f1b6138061468e6e9b6739ac7ec83111fa136c6b97922e9b23510431a4d87a37e51043874d79a7060a1269ac26323391dd6220877499d303fc6a44cd18bba18c2654c071150d322e9fb910298e7313c0d84c43a94a55d409f4b2598e62c9460f8d2d18852c965928c739dde3b94940830906163934b2a8efa989f15bca3e4c439dde3ac41898e4c983f3bbc77d83151d6130462b69640964b2c9474b9139001a505a592c03f075e169c8e0492f925e39ec592835b1d8d2896ad78a24981f1bf43c087b9138930360aa9144981340041298f5c97ff1cfc3b34bed8a16522a33fc67f08f52fae0ce837b24420e725f4c15f07264aba5ecd55f262e55525d7c5410fba491c8b04b818d4e54825b9c5cd00620f2a5adc6a726652d5676c8ca9020235aa5a8c49109952d2e2e4825721f12d0e1288b42968f1a144b44b43804e446a59cc32d0a59102ea1f840b0a6214dc53e4b29875e20d2593c835075e2472592ce7b1dcd0d8e852836320a52c8e105820d05a10d8e1b18fe4960308e41a14ab387f2062254bc34727c128c61a39552945f0b2c7da4a2d875e0d123e0c7c1103d038e0af80e303ad27ee7d6900b048e093c1268f67213e342c01d822293f31374b7841d1872607424fbc37d073a480c8fa87c893d3040406349db884a485a4e7c0fd05e1272615d8276938f17344dec6a90c761184330473b8e7609541298bec8e772f6412c8c1e8b3f093ca814203809e080c8dd873b0b3e542a4d1c24f2c22540a4c2c2730e1e1df2411c8230eb525e62ce957a92ef17cc8cf4975807609a4b5949738faa1d8c0634971821257fa4b7c56909ae137401d813f02f606c24b6d4fd270d088e135822292d759540d94969807a579a4b2c5c9049617c430f4963880a02824adc5d70d8a18ca4acc1812e49255e2b481b292ab012407f807892a31e643b480d485370a2c6ea429992a20a6c6c882991b4d0a6e157829b1f8525466d88fcb052e404a4a7c4d70ae124fe2b284949263203c9239306923b24744f48c0c923b27dc48e492d880a104a48fc63f123d249e31f80a7123f54548d4827c92331bfc5f549179b6636aa48ac5c30bda209c987861e92130e0c4e349058a563022481c37b263523ce29d9320845f150411748e58aea2a5a471c081272d23762a28eb4918b0a7ca6548bb925a4d6200ec01f003922e60338c728ba307649dd40358ba200d245ac03b1e8d20860b08820915b5574028443f807610fa059c0b32af12246acd93468763158c1d8488d8a7a3c123bac5770ee9007600e93a4910f14d4a4e487d8a7a4bda43ac09529092086042965a8aab0bac95b83a10aaa4f443e4481b84d6505a3e8c5c708c20f3c35687d10ccd1f6e2e790f88f7b3d741288f268f070934b9547798ef2332c7c982591f511de63bc824d049e34023bccce104a24002387c7790e1e361a3bcd7291e4d1c3e123824b200108763cb821d0b4a002c14247078b9e53ca359c51f0ae1196e78e865b0d521aac78d465b9dba) (ReplayFast.packedGroup 6 0x2e5c4f08b8d128a2e7a57dc0a115f6345a5b7d5751fc12b165b7838924322b1258acb1516412dbe55f886715c52cc65b8811716fd2b165c98117175125161f6894493d709547b848819f5a22040ce8f0703da3a4c1c491211fb1220680c8acf15c63c1c0f681f111023ccc558838705b522064d28a1118b62a3c0378d1720ea0b6c0508387156227ac9858fb515b60ccc2a3888093d7093c123824d21763d747b848bf931e01cc52e47ef93fa18be08b89ea890f0e541c490a483a3074445f8e4d090e18bc78381f31502520c4c58e5b14fd18be7fa9001028a3c1c0f9938913c247ac1c492c70ee203342808b9f2ba649d45c64487890e18bc0f987ef1f9246f457247efa57226a417590188c5f47f4a52941d0a5e3a2485686a10c5e2b445988adc8d432b4c5b78ade8c5f0df4ab9932110da184c40795911589121e5038ac315821bdc3f781f31336121c861868f1576574c2dc8ab6890f2b044cd8ab920322b0c34492f910da21bc92387f3090e2adc7e686130d4242eca01862e890f150cae98abb08824e44243850b1e99400e1ca8aa7070e42923f7d4a5283a3a243f75001adde2e527faca4b022e29524c5c993022e262a29bc12d0a6e510a726cff51d2639327facabf1fc74ae45714e4d9c9a2ea27f0c35320e922fe7d681d11e0e07c445f8e93253e0e247ec4e93acd24f8c53348bf94222b8457189a528362ac485a8f33151e185403790bb117e345a0e8d57503a1398e749857083a3074478381eb1fc2398cb348b931fc61cb2731cba91cc62f5a7f1cb93178a0bac4f54fe1957e2b8457192b513493f7e05d8dda9fb342941c68b7e9fa3133485a4fcd899642d23f7c7ef2159211622088449f970e241be8afb140d3f261c4837d15813f0e4f783c713cd3eb60fa8f069f5306749cc4fa1858242927b2c0e70f1e546c71a4f63a34a5442797ca671422045c53e4ecd8b863b323f7d5231571120e220868f0905156689a886b2d4d120e40287ef10d615642414845900a1dfc3f788449d670a7c7594673849a3cba16dcf630ce60e9c16d4f639dde41d41d490669ec31a3ca394f5f85d23fea57dcafb135a01d44ea4afb80e201bc57d46738ce642920d4c5410dfa1a3c1f681a885131bdc1444f5d8d1a345a7accff9053e3d62580c70116013d564308aac9e9f338c07d8e189e8f104c15c4f35a2de0ae2791c17d2ce127ce1f689f29e3b19bc88b93df2d953c6e1ce9153221d24563538914925319f449441838302060a786ceb128cd3bfe2d194449df71ccc1d94b818b862e02482c51f12092d2e0158b4a96e711845b940e38726038a462c5c911890076009801c98ab152462a4eebadba4c52773c4052da10ec62029040839b15ec0e6418383060ec23e8c2a70fa131ee1c4970096b717b45ad483398f65bac07f88328d2f1c0429386ff0d2d3b9607e8c908feb193c3fa4ed1a03e03f471c4eb58af61c048fc4e97ac6e2ee2731cae313fa396e175872c8b570f041e185aa9c9b29f45408ae29bf34cb4a96455586fe155227cc4d710ca13e26cfd2a32c85365e1ca837d2149315609d83dc86730e0419c488189ae22025e1c0a11a2d2f06901839d0a1a14049714bbf892e01425dec051285d2eb62b795048e5b0e0c3964b91987a4432341c6832a0d2dbe1e38aca80670fb40194b4589424d7a5a0cbf520312cc61e38ac8965f19f43664b138a9e024cab6419582aa0652566d2f325ce58fa532d5ed0999257e92392f492bb36fc1d58dda928315ac38f48a98a1a20da441c73516751ffe89c90c48f6b14ec88c4785a3d6204c2c485038a061404963439f873e161a368c2c502251ac60808ed08ce70eac77f4671862e4eaa2d5c49d00a1155eabe850d295907a633882810569078e80c83ab1da503960f180e5159a07740729279159903960728bbf25fa2f0a0e8c1ed1e0d04ae909812a81cb2f0c0728acd0aae4f8c53240e59786155c53280e5178249a4972836b175a52845c881d111062dba072c6f703d203941b541e98dee155c53285b9175a152c0f48b9103a20bac32b8b6e8aaf52d40f1c1e31721039607296c1177a2eb4144d48905110e7e175839e871f0bac96c433b83b23c1a0f1c867178507460f1836b03a2299419d8bc283a307e40e8433b83c60dac57597091599078e92c8acd06760bac5e092e503c62eb45e18e5b14c90cee3c28bc283c707bc0e8c39703a22b342a6859717822f0c1c1833b06d60bac4548bbd2b0e2eb429f861322b907464af895d071e2e441b881d106962f0c58981e30a9a165c9598bc083a325744af81d0871f078c2a68941071e00e4a71433bae162f0a19cd1dd241507de1258cca83770ce419d8b3083534efc2ab93c2831708ac22086b082db14f499440a38aea27da043c1bb03ee3a5c05186c50232028c0dd92a1069a05b474b86730c6a17e42d793510ffe1ccc043818102f2062c32c87450b55028e74b867b03764a841a687332952028c0d48df920723e44a9490f483531ccc0dd94b503ee05b4950834d06920ecc1bb87ff1d2e19eca5480a30da206a43be8c550dda489c1808e63185e18645a041a9969a2cbc5a28b590aea31540d4853905ee2a942c2814f10261ed48f646d19d2e19ec0dd92a1069a1ccca548d8a81473a5c0dd92a10e6607dc33987ff076605b405185af0de6090c09985b30b62))) (q (ReplayFast.packedGroup 6 0x20642ba83671c6a042c44f90c30d5618fc2f695110f4a20bc8c588250c360f3437d86e528490d9e2e380a71032116c2ba803118ae475c3af875b0e86462c8cd859f079a54447da910d2186204c164880706ce42923e9c03b1d0918762028d970b9a2dcc15384150fa6206407e883f216a029c71a861d1fc925ce8618ac51fc91f561f78ddb00620c6420281d10afe3dc42ea87d5218240646c590b5086242ec46282550f1e1e443b087c323ae543c71a90c30216227e35d9474903300c48c683ca8fab3dc401884051b2e2dcc15687d30faa20fc3b180c5014e02947f28e35216a187621882c521762e0486143ef878a0c642028ddb1a2e406408083ef082a430440c8b411e421a9474c861d086d20666ed8319080a406468b81010062206485d82590b8e21043af91d7017a38d400280a700f23f943ac82c50f86543c861484184b220bc3aa950f00f22554861804b145e38d240ccddb063240642028d1707de42d408084152182178c104803103a2316462b8c5b0c0e1b147908fe5014e02f43af875b2316466ca7595110b36190486183cb079a17d42ba8531221a204c40a8819100e44f442581990d5e06cc09284e70dc61c7c996914b0956227a30ec62d2989105601882a708c225cc5b943ef9bb6406408080311ee2362c12982010f521e3c00295168633376c80c831907de42b48d19217007a53247b88d8b2b6242ec01788c50f1e1d848eb8e35216a042c9c543ef863240646ed83ef082a187401d8841137b0a1c86a4951814a167c0278950908300ec35290b50d76430c420875b0ec2466c3d889bd138638d40298b3f1a57042c04e4b3f848a0bc24e1c5e31a563f9417882b1048a08824dec0f901fa3c1c71a805312ea41d2420c03b0062475c71a805302160274406c26920e9187620a86a507de376c80c81d11ee2362c2ea87ff0f221e2c3e187ad216a1b1435d90bb218609542f6861d2cda0bba3ffcf7104022314122824721763ed42eb85fb0c69105618c81d10afe42d420a84d087df376c01883192032430415385cd08c242d43ff86a507de203407c80c710821d8a406d0c10b9a4064153803103a215fc264880d1c6a475c3b18749137a1a7c861480d8076014ca49826d01390fbe3ff90b51bb60c6403381d105720fbc20ac10f1e0d0fbe860846120320a9c59f85390d4a42d42e6857f1386132407e94d508fe38d440b849129261f7486186070c7626f420a883907de20323ffd0b51bb6430423085cd20320a9c018831903a215fc26880f90216043c0638e35036a1d7c0528125231653d41e785390ae6443440a913d0ffe139a3d1c5f50f451ffe37187248f4709b49a243198ffe42b48d183191a2e40643ff90ad23463dc41298d8b077e42d43d18ddb004e040486087070f1e1d848eb80bd1c6a029c0868fe5036a29641068041026a50ba3ffd0b51a2e40646ed87ff218239343528e998d8a1aec85d8413218539366ed90191a2e1ffc86090b50f46009c08081d10afe131c23f8e4d1e423f945fa80a7017a1d6c8cd87652a22430c2488e3500920352726cddb1a2e009c80c8f711b16094c2ea8f6521f120c66ed8027203204047b88d8b04a61754a5380c68fff42d4013810103a215fc15385cd08c2031c3af875b0ec6462c3b287491d1626f485d90c30d7e131c23f84911c6a012405280d48f4740646ed8d17020207442bf8e4d216a134436286bb0d4a42ec8618259082642b48d18f711b16544c462441384b204043d18fe5004e10342e3950f11b620c47da87572d6a0af471a43198bc2104c7b89317001a3a6418c87ff1d0539366ed8d17203204040e890c1054e393435290b51f5a42b48d18f7104a6544c3834fad83a2345c72682a7004e04041e284610b9a278c06396cd0ec642ec3a486bf137a430a7aec187030206d27a6c5c308c25ba2726c57f09a242d26cbc461216a2dbe21290ac958b0b1471a49eb814a03ec05e49d1888606ca4a2c1011bb523762fd934491030c6474c460f8bb64c5c0d944f7928a282219dc405099107460e88ac5067512ee8dd91aa8677074446e81d10c1e0cec1c990a5269612ec4da815f0342075c077837d06361a945c989dd216a132480c8881048a08c43168fb5217617c427b488194a22774581806f1a2e10c404c90bb007627aa19dc1d1067622041be90a516de2204654920113a132a671a901901fa376a440cf0703ba220219dc33b03a12dbe0e58f0695f70b143654acdad9a42ea307c1d10c1e2b160ef8f068c1f183c7e888dd03a1183e30781d091bb076c783460f8c1e03d436a89b51fc122065b2941b14a1183e0ee8f068b1f040c5eb41d183a222045628b6f0b1e23743f695750c1e2a044c5460f95024a24aba860f128a2bec5398acd14d52bee08b8a57a69e298a4a2ca5714c1237694487ed2aea3fd40a29389128a183e25690b48b1f4a243f695750b1e2bea305cca9141201cc500458f8fda3934aba87ed06364a247498d9700e2345c050823120323ed416f860b15a60df42c78bc115be049446e460b848a41d4137826921763dc4305860f233e1e543c594f11bb53a4e4338a149c9b4ae44d44d97a5722b2a57dc31b0d4a281c4cd8ab9156e2bec1228231216a40645618fb5095a1bdc55d844107da4efc2f984f79fbe13da654c06f1951121e6cb848720052dbe5b78ac4928b) (q (ReplayFast.packedGroup 6 0x45c5344a2f81924e324f4cc9f1dae103476d49c3a4b22db24c5d5732466443a4b9cff5140d256e4ad806f00e629824adc9e700ea264a44fc98b13012206b448a268c6b38fc07d8dea8663101431a42ad86620ab2431c1a30ae121068578d0f081a429a41fd32d0dc2445a418c03b238120be1468dd0901b06841ca43c187820f0c5df47ff8026501a3edc00d05fd123e24780b2853f306c619829f17f51e963d281b48fab35546e784e11bb11f4e1498d668f4b06cc0d081fe8df710c49ad433386663fe218cc3191e7a338c12b90108ccf098c218803b2bdd198e331859b0ccd186e30d86fa8f4714ac8ad479b8be2001411644d1880a13423c8c05510c51e3601d94168ecb17748d9476393622c240388a1c8eab464c5c04197841e065a383c0a501f63d3237dcf4f1b4d0fd610483f48dcb412c7b4830d1d2118fe2be96fe8c7b394c8a7461d9ca6075a04bca27012e2c6a181c1011ba1031e36f8302818721841a0405d814a0172001c0c30006031a2e5c0f70b9646da30dc61b18de03f4643461b81fe04046a245d5aaea0e6c05045cb80b603da243c4a900a259ea209d2fd13750cce836825919f10c6618c8cbb04b23daa18cc25504a63442150c4050995099e0c38f0284530c946674203880a0f920fdc40d0631017601380fb00b9031644090c480ef0a1c7028d8a808f011c85a405daa1a584405f404780ee0174101803b137a080c02e80770076011c6ed8473215a00c480c84570452430c35d864504ce42ec2e382a11fca029c06288190ebe1d6c2028743233609f42ce83331f6a093c2cf919f1c6a0c6c08584912716133c98881fb090d0cce01d805704c217fc04e84a50d450a8603b805d0452430c13390bb0406178c01d80471bb611cc856803120320ac416282211c6a09848eb89a31f6908a6101805d0bc601dc01d80471bb611cc856803108ae08a47f282b1101a0882114c0a71ec6031202ec203008e376c23990ad0062406422b8f711b16175402e875f0f1a462c98187fe80bb01748618203008e362c6ed8473215a00c480c845723ae031471a80a70451017610180471b163dc46ed8473215a00c480c8457054242ec12a88c50bda1e243c791bb0ec2475c0628e35000a029c7f2822d00b90a8610180471b163dc46ed8473215a00c403b901908ae10c43ff87890f1e46ec3b091d7018a38d400280a71fca0af47da82472a11080e10190b484530b147f24203a1820ccc85d85c320321ab41018077008e115c6ed82a708260a8486185cb1f6a093c2f882291fca0b1471a85cf81fa45fa2e5c03b00ae098404e84bd22ce0afc15a42a1a182011c03b82030666376c2099019054e42ec3568457170220e441f87492376466c3b087b305423ed4127859f22ee25dc1778e351fca0e047d042a18076011c22b805704c20a8404e8e3501f20294061441380ee406430e8b6e87eb179c616433384061a3403b42a180a634aa133c431066508a631e94110f35080e85a90c120323dc402384571bb6080c7da822921761ab412a91850c7618f486182bf1fc9080e01790190542173c0238457048e1f6c3c4878f0f22466c3b0874907ea080a114c0770862015c61d826720ea0c940cd8e828407475cb7089728337060479b4077a032345c30d819b00ee42d4143804708ae11cc8568ddb17ea00b4080864b0406430c35d82c51c6a012405280bf0ebe1d6c8c587651d1642ec2fa80d508fe1a8a101c0471bb6040423990ad005a104c85d86c51a6a3ed4025824d2cc61e643ab8079080a41d4135863680ef066c30d8d17203242d4023845708e642b46ed802d0202031c3af875b0ec21d0c8c5875523361ec474590bb04063ed4025824d2cc6430c03b8fe529d6167411642039bb611cc85684570bf6098c4ad84050796166ca7594c51fc9066e30d8d17203243046ed82a7004e011c22b8101018e1d8c3a4875b0ebe1d0c3aa87610f62466c1fa8fe508ae0a9c2e590c300ef1d940808027058a38d402480a5057e3ed41268229040601dc17680d30292066c1bf91e08b975b84b318b810b9a172c7da90bb215a43141318043282d186e68b804708ae186c41890ad08e642d230dcd1720323dc4129802b008e115c86082a10fb61e3c3b089e91bb5174e01588551695104e35584128b8b1734b6a43cd8846468a199c6bf0f450c6601685c712aa51dca8742ad866614b20e8c73d2cc5017615e8fb4808f0c640e890ad055a0744856805d079a010c80c8e8517ea376c18c805d03a242b41e680431d0a3f940538d172032174c0808209004e0efc20290b5084642ec05e875f0eaa210403c85c5008e43148a391968ba709148e143cd9bb6345c01381d1215a0c642028f712032362c0808253079a3dc487c85d3218a451c74186d92ad50fbe4f593dd12a901760e890ad06320174156c4252169017686081d1215a0efc18c84051bb6345c01382ad0412010c515901902020a9c1f78e35216a108c85d82590d5a170c46d8fb500ba465cae280ad056a193a1f7c1d1215a17a40218ddb004e0c6420289eb0ebe1d54b5a824523810ab668b8027080a3dc415690190202094c38383cd8f1e1d843ab80bd06cf001403c41d18632376c1f787d50076406430e90c1137a0c641f784050faa376c80c861d218242d421890bb0b8e00c41dc81d10afe1f4c7f28205014e) (ReplayFast.packedGroup 6 0x67414d86f1265a1b4c3b78a671446181c24386fb0c1e297445f853f1a3e2f9c68c93f308ba11640d3429b833a19ec39286f314ea500c26985770d961a7c4228a6e812f050c399867b0e4a0ad413d820d28e224a40f280970de24bf414d853d033a0b6e1c48b3d05b648ec3bf83091e790a6e1b488c7144e2db4535819d053612a4996857514c2256c34d921f0a72160c3658417102d025e0a187330cf61c9415a947112521c440f294390de6500c36586890d3e0afc97e8097103a019c1b4814526c213ce2ba857301c90da65b68a73132623fc535425d83ca0d520a1c1e504ba0e141a383691e1613cc0a18a15028f506c55a41438a0e001c508806da8362bd2003c53b0dee1754a0d8a4511b22aac46a858924ca3cb42ba8813102a205c55486e30dce1bac98f920f0fce491c8c783650c121c9c09283c50d161a9ca45816d08c620a40a3814300da001a2eaca0b0aea3f42283c98128362662279c4f30f0a2bd41c494ab27d513ce3c2946f15e90da6342835d075651f45bd872509e224321aec6852dfa06c40da84f1265509760f286110c3209740fa955723122df439a854b18421754744874d06ba182c69b435d932a26a44cf836b2b56267212ec6190c220794317835d15c62b845088a8f0dee0ba430a854300de1c34980885b0caa1e7c12e821105710d7630886190c5e07941ae88c915262a4454488cd1196233c37b93f90a7615d45188f2d263e49bc4098843150e18243068a83241e0c8497c8a8b0d1253b434586ab0d4e0fdc27986e71012563c546879509ae151ca0a919f055a50c47cd435d872e260c5698ae5142a44242ba8ed505d214f464588130a0e14340f180c9241e0c84937835d0e4e2b641b488069307260c4d7c10315a1260e30a8f631183282c2ba96f68c5f26944ca89a9134e267c37b94b68c3318440f2862f130607d4aab918916fa1cd4297854b1842175430c89af11823eb451349af963e289458b48c1a7c6286c45e46199d123d344608cc714d229dc52f80730c32349a4c1c6110f0a2c540f2862f0f0a260c60d8a7c9307079431786110f0a3f32488d3e31d3118464a381f50c2118be0f2862f0afe07d4aab918916fa1cd44a3852f0a9630842ea8e89130624444d7811713d926be4c189af1179260e4c193e3137524464ff895b1dcd18be0f283970c2218bc724891116624f8c4c14e49aa5e27ba598c53b118118be31789fc9223040c4f646118d0a251c1d5947d12223d3c2b58610928f1a140d88f67036907960f681e50e6619eca388efb27ea1c9415a8711240e0b0c4a386f283cb5ac47fa834d069207b4a5a8f6b03ca2bd417c8e49024a04e45988bd713fa2c841748ece96632bd437b946f159e50b456d4af596622ac2317c62f134907961a6834903da400c092813903ca2914815927d09122bd20f2d039253e2b4c56f86fd070e15d40f250398df22704a378add151a52dc072502b8f0a2ad2801cf6b1c9306bc80194171c91400e99591c31c113fd60f6834d03621a14a748f67acae4caa187d0491ece0c3c85149c5a59e27127f0c8d703e206046bf4c458e6e311204bd2fd012e26ea27fc1452cfe50cc3b884ff02dd3f7e39b94a49fb304949e94fd18a7649c45024fcd998e3cba7d0c139282a3e827b1d1031ec6205c28693309f5b5a246594ee786d627bc4f389af1a4d28965128ee716193e8650b91429ed7489ca2982fe85ab1f6c16a4c0f981e1dea397c623138a1b2c3dc872e9ed317ec1244f65a97241727b1c53b0c2a4d5279ec7bf06dd257e4af931c998f2cf40a293ca92bf257c4364557a20649242ab4673808227aa124ccc71e7a09243394f4f8e4a505c15c4f4d92b632ca7a3d2ff0e19334e80f8d2302023782663cf3d198e091c6694f3d99de09247a54ee588e60ae258acb15151d3b8e0818b169dab15d49e34e99820629a2186cf67061a4122748c6e32dc930d661a86cc9d1b0a9c80746a38c8a1a8a745c585102647ac24f8ab4866b0cd456c48e381e6238a3c6d6550f1a0632726c4450b5538fe996872291c70ffc4714e35a19a0d6c7f449af935e5b9a702c6a7205535fe6bf81109aeb32cc77181011ae9322e03782e919151cbe436872e9463184c98f49eba3463d1a4edc37d16dd254607e8950938f3a344ed43c187825202431c4dd10c5241601389ea83f709640fd423782c208da46dc2a7138d0f7e37883de9123149448245ab8b562242128c25111b516f61c68a30876305941d845bb8b7616f23c1c24f29f5089e11387829bb303d402892989b2f3cc4b0e82aa9ad32ebc40b43df87be13ea18ed2470f720c74188948a9acb4a7c5bf47b7870e0e24558464d80e2051409687b70c9922a606788a92865355617293089a5715046954d359dca31e2695c577025a0f1c92e9372999f1504038936e99772a044d44ca586fa2d0204dc54510d2015404d419184fe56a202cc1570696064202ac05500b245422acc19d0ab1316e2a693d698b32c1c1098a8498af4c7451d4c3b822e03925a8cb510cb5306e0a292c900de47ac280968697eb3b546b4810119492efe1c48a8497035bb44f046b199421ac46b248e7ac1a27820e0c19d11ce07025b7c38913352d061c48b4096db0e2450a474b8c2601c43a5926696830e1c5534b3f842e2182562cac514fd2ce692c8a4496130cbc59c4ac59426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe34b6e93fd072e12240ad89af0d0a0ae48dc91e312d649aa0adc6f70a7616244098817241e203c20b88cf04564b2c97c8a8b0b721c345468689150e181c353815b1fae4242244ca010912284a1d2c14303da4bf40358007071a4ff418d83a512461bdc4d396dd259649941b5899d239e505428391f32516267c8818f2d10261b8c9078321231e4be44d081350d123932283c62f2382511a27fc98f27c6269226cc5492372523ca0b826488d71854235436fa91e0ae2003c14303ea13641b78143000e077455a40078286077426c836f15620dbc26c835d140a150c0358007258a1ccc33d83770e4a21449d64007940a4b2c55786f70a8626645228007220616e440b8aa9101e4eba26cc14303ea050c1ae836f09b2506c27cc1dd14291366a0d814306ba0dbc0ee8a110a764b5c98e43a583ba26021b7c35d02860e9494f81f5036e0dbc9f18a42874b06dc1ae814325fa4a7c4e98a470a7a56045ba85751d150d760f6814389b201ac1ae8143182e0e9457144e9a9422b820a1c06b182e13641ae83a500d64de40a144178a864b520a1c41700d6050c243806c882f0e940359379296a2ac49c7839115b50d7626c806b26f20e9420b88fb156a30f41ae441780d613649bc83a5075a121c1bb8417226215d4555941b1415105e37b853b24de4e3c279435d91ee440c8868a1515be0d7420b44d980d64de40358c170f0a35940358c17036e4a7c3c28af50d0a0d74ad281b50e465bf45bb81250dc60f1429a93ef0ff613a2243c685036256940da8723276a5bf415c82b529b6109421189c92ca90416082938c88bb15340ca91fe88b30514894415b955a056ca0a8459088a064222cd4151ea9107e08b8a3e882f481c7d0962887673e8490343a79c4634d407f81011a990e2e1c581b2874b01ac4c6438b8cfa4ed21b7cd6515c50da67d4951886ab24749138834869b021494241958102065219ac3350a520ffc21e4335a25a12742b6861c85b71dcc8ed429b8a164e9a12dc06f28163fe4189825a838339bc1898f3a830b12441684143875a01ae03581f10362158c82388d7279a050c1c28347069a0614ac484ef289e0da492d418582860d1c03581f11ed60e14a2b81b10346411c0c2871b057209a40cdc1112c86039c0284185a08e513c92d805101ce04441348c2480db01b4797414380d607c40a183b31fc20e341aa414380d6235c0a1871b2cad050e39a83a700d607c44a381b10346158c46b8125208e524404393cd26561a0422182b30286061458a8f2f06aa0704a2b819b1fae450ca178af7047a04442d5863709f2019c344852f05362b8c5eb8bb90712185c4fd90cf062a3dca14dc6f70e4e21b440792470e1a58943a641c1827e102c01c81110192039c15e8cc903822b8c5e98bcd17ae15645e341c18dee1c3445e885315c25b2456a418580d6235c0f89491208e06c42b181a326561a0422182b302861cd41d389470332049404393cd072e0d540c2853d0382515c01c81110192039c15e84f30b0a205c923887d05362b7c19a8ae4853713cc14d8ee31512062c545429b99925bda0e0c6550362068c2b18125279a04fc0cd8fd7285e2bdc2d586890536070437b944d0e9a5b1c544429b8a7a51343a68ad315ca1abca5e9496833700641df805106ca039c0cd8110838314f432a81b10346158c09293cd1fae50bc57b85ab0d121bdc0e0874d23cd070643e89110eee1854aac4185836215a42b1932b056609ec32a8125208e52449e682db1fae0614a2b80390222046406480e7057a0704513927d14410706263840b1992207420f8141053628545b68a7f038229ca14dc8bd1181061616d81a30ac60664430813f228650bc57b823d022216ac27c83450d1214bc17b836f1d32061414d436f96da29ac1b787c1292d061637b818486d3515426c42dbaa9a229a14dca1b117a28020f2ca1529ba29aa0c2ce990c2a3d1c357414383e20d24b58818502ea13646cf406ba94201aa04bc6d70a5901ae0a194710e6619ec392892903ca01ac1c28347188a1bc404b829b15c6284447688ef15621bdc3db872f26590a6e37181a705362b4c55a91010dfa0e1c4e2429b8a7a0976371825c812f050c0358c45068e079404b838905360b6c6078b7e85b707940a187330cf651c4392806b068e31141c286f1012e0a6c1c486f728de2cf449989350f0e4cb4439940c8537588453e409782861ccc33d872500d60d1ca388929012e14f497e8b3d071645cc5ba88132201025e035834703ca4bf45238b6d253901ae0a194710e6619ec39289290dc61c4438981e5012e01ac14d8ae314222b3c54788ed134a23bc16d8adb0de24cb4369876f00de150c4768607090e4fcc563885b10ba455c8b690732af90b6e09685370ee6502a14dc1e50286025c03594710e6619ec39289290dc64fd40d3829b152626a45699101102e491c56b940a85371b8c0d3853d04bb1bdc8f241a7942a57dc50540978e6607d4a529601295d01ae0a194710e6619ec39289290dc6079412e82b5041a09ecb0083a5012e069c0a287ef00d61bc414d8b21178e25f40378389167a4cb427f87810da62f3492384a91d2d0a6e0ce854305b501ae0a2840b05362c845e98bc700de04b42bb806a85370674663838916ce2c720d3c67b0e4a0ad410689290dc61c4438993f514fa263c53388c30712) (ReplayFast.packedGroup 6 0xd761b8920086830d741a08028873b0df41c6d1eb25750d761ae8a35071a48749f4438d965a0d74a0d8a3486bb0d745509215243a09c4596931d10da203c4438b5886bb2d64a378b2d24c257ac138434190ce2d62195c38923964aaa18fc0711ad2535206ec0dd24b50bde45788ab24ad09c613880a916a50a4e279858484e309c45198785153e0a4c014921d28362caa149c37d04e2036451942718f0a2a7c36a934b01920ddc138802905262d3c17b839d04e20dc401442f78f8a1f24975922d29fd0a4e3c29531153d09c63c2883b153d07a60f490e080c7018c1564265a9364ed40d94243ad7243b2036c7010b5e16b40ab854909ae01b47018243047e0d041329441130a35e479842658e02055c26b8549047e0d0c75a857918522fcc3be898504e2188c3128091099e31841c68738848708fc1a5806d1c061524132829304860bdc5ee8c2b030210ac27a42f780da380c1a5952704c9090e701952717ba30ac12186790c6d0a4e2b18c1d0efa5b7c5ee4265869601b470187010b6616c400781570a92135ca20852d08020994155877d103a06048cb4265801e01b41a584d70a92055ca2087010a5a1004948871b1c0616cc2d89197030220746c5877c80db1c042d785a302ae152426b806d04ca4a3c39183af0ac246fc1a0834b08860ae2132c265000e01b42b087212e1e14842d7945909b2188c1fa922884cb152426b81570e02003c29684010b6616c409c919683f3409c702902883d31aac874413b9c5603f46e1406d8a92135c0ab8eb50e02003c33d868500da13641a5823902760d0438d81e926e251043a282771e4602442658f1883d3158c69681b280db1a14159806d02771a1433d800702ae152426b928f04ca19cc9b885612e1e1c7a036c00f0e3207a42a484d702ae3ad405987010b6616c49b8852d0ae21d1420080b12585003e2a4813b291e4a3c036800f06de1c6c0238f8706263a7a007c06d02764a3c3778011001e15240fc911706dd07e626b854902ae523c03695dd2c7a315475a9459098e07e4265406d82760f7cb1e84d702ae1524036834b03d2364494786ef0692523c4348aed22d60a4c014877d0632207419582f7063e0d74649830919bd0d761cc825519790c7e98283991a390bde17b831f04a639dc1848ff2863f3d141cc8f7285ef096412b8e5706123ce2149c549291e002c6cb425b95724bf45cb41e98ac62bb20f2c28b1a9e13846cc41c185460a5c73484e11f89062e157903482d3358c6b3829d1ab901b62a4806c82b717748b84147852652cc3e9406d8276587a035c4bd165d001e003808702b6051c003806b06ba07c49e683ad090e4dd4036415b800e01ac0fe831e828f001c0358397255207c446b83ad024a0d749ba8377208e4f34243816902b6051c37b818b1356070492d944f0e9a23ca0c5c1b103464b2c0c581c1a8362aba0adcaef27da056c2ba8b7482d315fca25819702d228549bb8a0a832f3a6453f4169a89606c40cc964502d229ac2ba94cd03ca298427e93b3090629ca0b4c169032e070492d944f143623ca0e0d60b14b5065e37689c12dca28f20b4c1b103460664b2293b324fa05a40c5d45724b6050caeb416989e603940c58a6c82b714f4b418581028a05a4409806722e628bc088414381ce2ef2094c3bf246a0142093c55b2a31041e342947d189e06cc48687250e223c9487d40cd99e20c1c65c400780d6001c441814303ba033206bd32d290d0336003814300d607b40ad80d714fa2b8c4fe93fd071a2f5c9648389167a1bd428080cd0f0e2f34439872b0d1211644be897b00ce01bc5908231009a588c1a180ed167d035e0358007071a5b740a181ed27fa056c3c284f9135223d447c88fb15ca14f48818813102e1f74923819715a60c8456c80d7152647cc11881070432085c24481c10b7a0d0c17e84452b6d041e1c6806b23e62cec08387110e2a2ca2083c06b2c46019c54b8607046223ec1c6816f028241cc1a18acb223a070206bd103103e1db440b92470f3a01bc1748c8b04b6502c083804f014a035c094812717fd065e47d806b071a5b7434281e905720bdc8f98231032d0bde54991b91fb2502a0e0c57b2dba14ac38086ff143e16fc2278862834f15d45e4415b8286001c0f6815b09fe01ac1c696dd27fa069c4778a1115c21bdc2a185b9158e07048f98231223a122417b8acf26162b6c1d2886d04564be456a868907ee0134168958f01e6141a17bc68525163cd4a6741c18a862b84547806f0c2a0ba4b0b846b19c24c841ac84850d1a3fac1d781c0834f050c00381ed02b60e3403593fd034e47cc17b93e3082d065e10c81970912533a20bcf2f0d0a4fbc0ce8389056a21ac13d8f3c834f13fc9f18a7b14460e247af415b834e001c0ad853b0b12205c4079247082d141e1408231071a01ac8f996dd223a065c24487231fae0ac42de9623011e16ea244c711265a1c042de44178dee08c41c6806b23e65b749d5870d2bca1b8c3038141152e287c580821900420bf488b8e3e874b491c40787092bca1b8c0a0918f026a287a0d3c007071a01ac0ad82310a76050c0f692fd2dba4ff44538a130b12204c907822b25f22834344804d01da03cc1d286f7114e069c4d592650dc6283cb2e8a08874b5b743428f890572594410b91a11dd6465a0adc3a5028607b497e806b000e)) (q (ReplayFast.packedGroup 6 0x87413841c197fa070480b87d5051a39b42708fda838307040f289168c2b59bc0da445d8ca2110a008c01108b9037600880dc876700441d9461180222c2a06bc01101ad11160088444866b004419a40f1802203c2307c011107d030e00880c28c1b004431f4609802218f22eac0110c3916fe0088f1c8b7b004434b45b9802237e22dbc0110d0516c60088be88b57004495745a9802224622c1c0110c85160600893228ab7004472945398022597229bc01127f5142e0088af68a1300447eb45078022571227fc01110c113f6008933a823f004408f44f98022496a244c01127bd121e008932c890b00448ff44818022465a235c011228510f6008843c889f004488b4443802216fa011c0110045105e0da85df0c9e5bf20fec1fd028f15e4003802923121cd428881b5036215bc92993f5286e34c40a3441180225172054c01101510fd68189011055e36ba1efcadb022e2f4a1e4c9071ff10f0e2028632871f36cc1e18311071d0f0e7008d52877f27e473143ad857a04421c7cdb71fd50d9633d802886bb0e3c2c44347989e00a217bc3710e590b3e1068209208e0a46798802883db3e047c2871b1f0d07760ef939c82531f1c92387c5241e1ca497b408780220834a024051a95209c2010cd2d235e0eba00fc011036206d409b9142803314ec69d40118b5200440948007234e0064010801f18a600a41488087077e16a40088129000e469c00c8021003e314c01480510af60f0c0ee871b0e2e13ec4a781ab028d07760088129000e16a48d38d8b005104a60ee81ed010e0efca60812911664f8c46f41dd83da021c1df94c100a20774459941b059d07b64338129810e0efc094897d0a8a557c2848953298212044638a8111f504a604383bf2982231c094895306e2067e1be96528253021c1df94c1118e14f40948937243a4f5447d4129810e0efca60941b118d021e028819f010e12b40f6408785ee067c2bf812900a2021c4a986f7022e4b244a188b30942490a043c2f7033e021c1a3886712fe0dc472d43478afe014445293ef022e21c444a91e90942488c921887885ef04a41a388fb11be0fc447542e190da203c1d2419f82520d1c1ae8129033e25249f3894c833f021c02883bf05ee44bc0cf83c900520b841b2889b06e6396a1b2c38312120e8217bc34705ee13cc9f2435d91be0df41a388fb11d623bc147c573226104a600f8011000e00a42d491a71b2d021e00885b70b5204a41ae8007010e4aa4343838504420a3a1aec129068e0d740f981eb05ee102c27985851026483c8f588fb2ae6237a1aec129068e0144008835d16260d94a7c82f709e64f94279834711f6237c5d989e486cb39ac456873886bb5a3c0da4347aa7a49e472881d92d1d07760d081dd00a10d0638d827085ef10444be42cf936a24aa15bc2c504e10ad64da81fe83bb0774a30428f855600a2138c28f04bb0ad4014423d83de58ca0f6c69f1d61050e15b8291005105061b88bea815307ac167402981521e1401440d99212597a014c1ed01b20d04138814114064a4409c8e03154a1bbc433802924c25b3a0a0c0d90286265c1a082710152050454c835d1549050606c8aa5068209c42a38db1015214f406c8143132e07b49fc8813102a205c97587e7101e491c66d93ab152a1b8c8c7923706ca049454d83c502ce522c0a0850b047a2a7455686ff075e309211ec57526b907b606c80a9047a07b4501853d154a09741a08271047a03640548143132e07b45018aa506ba2a642a38db105ee15fc0ff918f246e049454d8575111a05b454a806f0efa0d1c593435d8a7a448a17bc0d9047a07b45018aa50dee050c054857f03fe265c1a082710b6a1c4461786ef0e461ccc42c8aa30b722a620f6c0d9047a07b417b8028847b02a411e8903005108f605492fd0286272c1cb920d2a5e2d320a1c143005208f406c82f790ce2a92167d4571e1d08f611e86390287050c46b423d815208f497e8a38847b050c0f581af068209c494881eb0286068c701947e828708f405492fd068209c409c8a39028607c4014823d07060b3a11ec14303e200a41a082710272049406c8a0306e20df45e04143847a050c1a08271027202a417b835d075a28e4054821311e60d1c3be80870c2a28da1aec34104e204e417b823d01520d741d6ca29284628e21aec34104e204e417b823d14724de410942f7847a050c167c125247e02a211ec14305ee0d04138813901b202a4501853d047a1614409920f01b24aac552423d81b2234c1a0827124b602a42ba8a9b1176598454c8aa329aa204c907872b2ae21a24b428a9c8287050c1be802882870d0413880d90712234c09c8a0306ee0bdc0a1941b152a5afc92d823d059e3ee416b42f781b223441c482f6828703640a1835d071223420a1c34104e204d409e82f702850d761a08271027a04d40a142f7868209c409c80d9015222ac4688aef1249036617b802901b20d0413883ad242a0d721d6c0d91eae0bdc3a0802886bb0d7451442f781b20d04138921505ed036606c921d068209c41d681dd03425184028925681b300a41be80d901510eb6a0d890a874b1bdc922412b8a6215cc0958584868302a41a08b6b00510d0626f839718460d049f380a886830e9490e834115490e961d28b9101510e96054857327ca49e454a43418dee26ac054c0a90681) (q (ReplayFast.packedGroup 6 0x220e1b286cc90f3001c256835120f12186256869f015a2184439c7b9056121ae34f8863895a218639886ce90bb37a41528dac90b712e423e479380961e4cb3148598c465a3222ec5f508b92156162811490a33c046b582a91d71154e87586a921d9027e202809e89433df42068cc483030d441a9818104e9122e2be84a0882f040405e43df90aa43e2195cc090656095c79d438d8dba0eba0c7c5130a4a063a1b6c0391f323cda1a4c10d03fd0cae12c8c0885c33b646b580fd1c0d06b60d086d503b203bc07481ac851f04046ab425187be03920d6c4850359087629e93a083f333a46a480fb1b5907a60fc81e90d5a43820fec5ad089613f20dcc2c30ba9069e3028442832f171c2068250816b09fc05a40e3832e528450981a701c629120d3d4a1142607f4a118a7e81c729fc9f780e309be57ec17040e3803229dc0dc8019034e038c02c8a1281c706e400c81a1034e038c4c841b983fa00640cb41a7803206e40d38a128373006490e8196834f00649f291eb071215d4409969914d2535453881b914bd016602c81a7150205149c48baa834f006402c819794a6219c53f405980b206dc2bf801927ca08742b993e314ed01661cb801900b20db44c893e313fd01662bf8197028a4f949c481a680330a3c00c8059253e291202cc05906923c7a147c059047b001c0eec375008d01660ee8059052208f40f581d913be2b049068102847b016414881dd047a2b040d09349242a0ddc5d1828f175508f69f285730aea47ac5d18b95102658e4a6a8b8a80b307742bf92430a9a105c0f783b1175606dc40586f720022e8c11e84b30a6a2e745c580cf07da3f2424592ab029e21ac436886f148a44f489f87f32c8e580c02c855315cd077619581dd036e3f241c64619890e113c391432baaea011c195837102072e540818baa86570dd40834287850e0caa30ac2870c290646143861880a30a1c0284029832200a2422d0890051210e1438d9686df0dbc01446118c2200a2035c06b0051041e0838028907f5a5c014438b871600a241dcee50051207e6bf8028800f001c014480793d600a2307c60f0051200e14391d08ff70a1c6ce47f5850e380a3f7c2870fe91f5e5d680288b7f16fc01445b98b7200a22dbc5b700511f56a3e80288fa731cc01447c9850e36c23e0cb4700511efe1438d308f730a1cb0e45838b0600a23dbc28723391e7e14397108f3b49ac0144797850e325a3bec28721b11dceb4880288edf0a1cb45476d850e49423a2d27700511d0689980288e6754b401445df850e177a284c50900511cbe143933c8e572fbc0144729aa3e00a237dc287286d1bb6a2c80288da70a1c87e468b850e461a342c28723050bee14382fa8d030a1c8be444f889e00a2337c66f0051085e10b80288cfb0a1c8d342b1856200a2140c281005109fe13f802885070a0c0144677850e1e5a110c287044117be33e8028850b0a1c14242b9857200a22c7c6810051086610c802889d319dc014421b843600a2159c2b30051139ea67802889731a140144417882e2b02250c15f26e1035e06b8028880f3c94378955e876307f414883b113be27fc203957310da203c250880b2b220daa250c9df2ae621c48f4886d0f720df44c89223134e4db459c441780324c42203c29103be07bc4d38aeb13210ec614881f3052207f48aa847707622eac5dd8bc924f22b940d881b5033204945408a7f2486202c2578bd5179e134c2bb96d887630ec493c821300324554478840715ba13e4560944f06ae1d3431b837120d9101e37b847715a245542f78ac88763084c23b9155294a200c1d88a591592517c56843b1a94a075456e41fd852207d40fe94b50e6a0e6c20389ff14fe2eec25c83b0880f0a440fa87351e162df48c492790a5e52d427384e9080e2b1453b8a1309424fbc538886b10de0fb489e87f32c06154c20b44e98522139c0fe81f51e162df48c492790a5e52d44c8836b134e134c37b8291022e05149f789ed10da12844f987d6880f101c14844e78e6a0e6ca5a8a5f080f1bdc9648406882f105c3719588882f4b04273440783ea4624297873507363c2ca5a81fd2942269c5098ae515ba2b2437b86ed025a01c42038149148a3ccc3a6971886db07c400380292d7e105c6cb429185222f1434583970b1d0cae47482d085231a2c003802906ea0a44a508ae1071206745eb832b20160a346e642918d16001c014837506ee011c1d48bd7255621ac3df86d3052209ec1b6819d09d10a4600382908da7001c20b46979bb21822345cba710ce2f5a00cc0191eae077400c883b1756291437c934b06ee4854af18ba28033077456080190e6a2b8200cc1dd15822b9434b8a4500321b8c376868a8d2f498456e927f29d11a2e9488adc83bb0e5c0ee87388d0f1b5407480ef059e19ee242956e83bb19ec36a81dd01d203bc16784848cf719ec4058add07e22b9233dc39703de1ce2321c643075619ea341c2a51be119ee14381b52b4a5a2a339c633061239a414b8d508c9f0c246a74643850e2d2400586191dd1087610e8bd68c7f0aa41518f3a8c7b17ec66846399ac60a946b746338c66368c1458d928c670a8c14b8fbe89c31384151828b18d118be31782a3052e3f02317cda50516365230ecd1719ba0a5c63c4619ac3a393a270cc6b052e335210ecbd527ce2b920f2c0072952) (ReplayFast.packedGroup 6 0x1bcc2df8722852f1efc38b8d8a83c7078c14b838300163a1214bc29705f718fc003429d853a0a7a14bc1e30c96001c3fd83ab083e362a145c5690f7d078e1598385000e1bec14b828b0c66078c327800705160e1415986fb052e0a8c339428b83c60acc1c280070df606d47f283ab1fa9078e1598385000e1bec0da81e305f60a2c4ae42fb83c60acc1c280070df60a5c3398da6852f0bec00341e3800e0acc1c286fb052e0a340f182fb17f10e16003888d000e0acc3cf8a2b038203940da81f106d602ec0038051070a16321c7c38f1b661ddc14690068eef0e3c6e447379d860a341518fda8e673b0c1458d988b07366c2c18dd2853b2fdc14e8bf08c7f1ccc31f8f588e6736946df829d1af91ba635590b28d433f74417900e8d371c3c0308d868c8706d4ad286fb0e45187601f81b48c2b1df42b8460f836a06c401c846a8c17178c01f8220876b1cdc0fa83b503ea3f7c39b8385000e18546c545bd9362045c4ca458d9b2a36941458dbe8b070a2c6d743838c960e0a1d4c3a90369062e80c818b1b69014602882b28b031b1415540758e3e01d439245038e220b3c10c84870f4a1c045164465a5c20e820fec5a503f91176b5e82b2832f00b40cb441f8c86001a207c1ef003d03760ed80dc874b0b3c24340ed841a1172014c0ed00510e0e142800685673cc4159437388d606c2172c20f0db2110a16cc46b0ae10ae62c7860e829b001c3eb40cf873240ba050c7fd0dd21ff43f587f925d60f1c2bb846501f6559204dc69b10f101d63888580802f0284398928903aa005c039c8671595005e050873103aa55d474980a100ea01cc398928903aa503c03880cf01363a2400b87330e3e0b7c371814d2049005e3989289281e01cc03a8071019e026c05087ed03aa55d400b836505720dcc68b42b986ca1ffc3dc8ee8802f1c4c388856f0ace3a2403895750af21c94371814d1a523c4c6258015002e43742c688650e02110c2f3957f037744e4741414d8d421bdc4c5409ba51255d43f6940f09be135c617840717b20b3c0a687010c46026c69b8c7903761c647288d39262e34a43e88cee837715e439987210f7e18720a6c5810253121c39040cf8e620754aba839706a6329494a40a195021cc494481d52aea503c2bf80cf014212b4aa18e89025229ac37b88370192229a094c1172be229e2067d40f0afe13da050c07507061cc494487ed03aa55d4a07857f0142101c5ec86e3019e22ac53540cfaaea15fc08b8a7307da22a2050c731251255d4a07857f1d12028461d8a788143503c398957500ea140c0509429070604a2050c57f281e1cc4aba929f014201cc03a83830a060914067812994d6298cb3f88530749033e94495750d4a15e42bf81170aee0f1c5398c5f21920fb4b3f8441286606ec3ec87e508c605347dd8ecd081d028620f8a4680eb1cc494487ed03aa503c2bf8075133a278c08b89e680eb1cc403a92890fda0754a0780a106d6101c5ec86e306fa32ec37b83711e35028639887ed00ea503c0508aeb1a5627ba050c731281e01d43f681d5133e4c2c4d440758fda0754aba940f0afe227a039c7310fda0754aba940f0afe01d444f80cf00ea1cc4aba940f0afe01cc50e8117144d01ce03a873125120754aba940f0afe028403984f681430b94398957525121fb40508cee819f01d4398957525121fb405081d5130228046aa8a0880eb1cc4aba92890fda0754067807506e20ae203ad57525121fb405081d5072e26744ca807506ae3422067c583115a1cc43f6940f0afe033c09489b1022e26ea094c3830e624a243f691df0b7a4cdc0cc82d907422b5c09442d98e621fb494491df028a0b644f3854100ea4c9c3b887772d26455c34492db0c0e0d9436545bd828a1e04923932713cd033e1c18583115a033c9c691730f8a2f2c2c188ad0e624a243f681d52aea503c2bf80cf070616f48958b0f2df22c622c1c7312aea4a243f680a103aa503c2bf84ad26fa160c30588a50b7a34ca452c7311149182e050836b0c1626ec7e18e8912b634a2305d1df2cd226c22c1c731095a4df4aba92890fda02840ea940f0b06267c4ce836b132a3a2486945838e6212b42c985150b0655d494487ed01420754305869f092a15ac30e8732915b1cc4aba92890fda02840ea940f0afe22b44528a8b1636045c58848ad93ea26848ef89b28573182c5e142ab85560ae2455d24f14ae227a453c4ad0d3e504a452c2e500de33ba44dc1ef1015225601f89bd08f9223613885df1e6122062f7847c88ef07cc23b413b82763ffa112c053010d07e60fc822490d7085c15c476383f244122c1c4ad0d3e160c398941284f357841a982788b7b182c3b181171101160e2c180ad0f7221aa0b4c5bd02d20a8c75945bd82d23b4c1548eac8b0703d42c182c1000e3294256924306a641e22c1c20d0d3e16f443c84ad0502160c2d385b8910f02b4106808709fe399243cc3fd10c1160e2c184430c521b32430c623245116f6003886101ea0af416080e701e602b434f84ad041a21e415c84e90b7a221c446858307fa1814361859306ae4662446c4ad09d216f4003888d0a524afa446c0070d3e223425685ef092a15b40d9901b0a0e57d4aa88b5728020d5c7788fcb22092236256800706ae46642ca42479936327c1238c98910f12b49214879800e03d465282c110f1)))) (q (q (ReplayFast.packedGroup 6 0xaf408941a78a36136c0d345739bf603ec6ac45538a7a492a298cd0129ee32e2281c5030cc506e616281b88a23029406940f181e21822287c5cd08c21984281d191000513f67978a6b25fa282a265c0af00be16ea251c0310b9a11848ca448d84c618f220bc027082d114e2298df5054a376a229c2a705464302191c3230729103e2078e7f06263d4a207c309060e39821edc55b0b550e3613587b6867f0694229894e85131bc4377806d088507be2a9902e82eb13fc1a240978faa12e44864063800a1ea2008c1ef0022018c0d8935703463d7416781370335018e0f781b100c607bc2b781a5036a1dbc4214063802215340f78597248615e4a488063012e0f6c09b813102ea0b3c0118289036215a4246880c812f4ce40d884b92dfa06d499582ab09e24682031d24303de018c04b883b09725bf204bc01103de4d2c19f8ca50696055c16794910a9a165c9218579012e14247ae92f1026e121414497270a59025e1558063867e0b3c44d934b03de52442a68597248618741ed84a3090a0a2403181ef0c3a00448e1834b1949018e921854d03de165c00881311136256430e8223145610e40ba934b003215e404b8723194a159c0318b51279d025e2bc8096867f07bca4880110a9a165c9218579067e082430e889b07b605d4242840f09460a241c68097a872144404b44a3a67212e48d096fc871b082424280110262226c4ac81ef0c3a088c2a68597248628ac14484390996238c0f7861d269615342cb80190afe470c1c6802120163fbc185901c881f07bc00883db0262226c4ac8bf503f90e361c6840e867f0cfc155440f85d616f44dd433f859e07bca4880110a9a165c92184b9081e055c1a585091eba4bc409b833f0909103eaba871b03de3dac187c30f081e3ddc1858f50881f0c54183905a832b348448a8d1e80230b3caba80110e3607bc2a6840f055606543c6438d85ce0ba40fe401180220f6c0f78f6b071a316c0c181b0802307bc48e81b107b604dc0f781a5265600448e143db83de06d21c3c209041a050a19fc289180d0c767f5830b1ff10a2600a83ff0f42132a0fec28906d627840fe873510150a260fe828913ba14c42b9873285130e1ca078288850f111494d802283fb07f41b58737063907f6144850f13ba27843a381a1073607f44eb87d70aea2734a4f8817248e57a20fec9e105121d1c0d088890c66135c2be839b0a1e0f6c27e86f713ba4af425a89d5129e1c440fe8543283627340af833f094624c438689ad185a08d41c9937f0c0e0a1c87f850304f10f6e1ed867e8c670a244f0850f13ba0e6c2a186f70ad62bc437187090947203c19f89e08723135c25184490cea537c27e433f902e4fe218ec9e107224edc3a342898512275c19f831d0c920e44405836a863b0a244f0831d070f15fc3bb433f93c21cd431981df06390a264ef89e10dee0a2439a873707360c741b581df1336051419f960b13a90a264ef89e111121f641448781003e285c1c389d48fb30e6c18e93e303aa266a324c9df13c2222439a86490512277439c8f57003e1e0450b954516de3a444ea478193c2277c14489dd024a04e44738a4106d50a2639a82888c93275c3248f570f0227723ebc9e10fae571c4ee853b13ae15d47ab954913351f5e4f087470a1e27744eb8575276e527c409920f0e6e0dac0af888925560ddcb6980ef01d2141c3d2478193c214ec37b85752a8e266a3bbc1d5170119262bf925917010e1e37b926513b90a262a696332672276414489d4863b27744ef839b0dee1ce418e838713362dbc577438793ba22242be81a1276e057c39b836b09ae30bc93289d5239e151c9b8848708861c84324894e863b1bdc4e68149263a0e1c489831d10d91d1e1cd93e313351cde4f086f707361cdc9d1899a8e6f27841cd81df259627721c8c9e10722273239ac1d903de266c97e89dc8e6727749f2849f13363d5c4e646f98e360aaa339c7370e6519ae39887248c9f16941424633933659a44f045bf888a3c322d8c1a10b61143e0ea940f0afe143a2c6c5170a2a48c2287c0171701096e12d8b9289ab20340d9441f801608821decce31b4e404c8088e190e0e4032154cf3b25a63e4a14ec29d053e0a8c1548c12876b2a041cdc993073614ec20f92ef13010e6e1de8987083e26044c787351e160e6c4c98989042a0ed479f80e2883f0ef4a508986877b219c4c943bb9146143c20f84d5077a0eec1b58573033a330c9f743bb8dee107c29d85bf1116163428784d507764984442814f0e8e21c498e45bf8a1e240c20f458d90ee143c0a2841f0a7a0eec26a858d10021bdc451458d883e14d629e92828a1f228c28788671115143ea50887a883f228c20f888b11320eec1de850f110a005c1c0889d0a6a21dc921958b10fe225c253888e8a6b143c44284d50776150c335450f883e222c44c850f10ee226c1f8836a8a1f226420f888b15d6496443d441f91320ee426a83bb083e221490e88a310f60ed444e8735296a3c2c1cd8877042a223c0a286f70c26143a20fc89911463c2c1b58535076a227437c81f509aa0eeca50887b029e045c400889310a64ce4a5a888f2ac221da1c1c41f09ae0e0c2f495da8a23135c26d9438883f0e0cb8a84d71456159c27343858d8a3c821c1c569036608242b384db09ae146c288803f12de10e4b6285dd0cfa) (ReplayFast.packedGroup 6 0x6142ef866d0e360074142838e85ab18e4675428985123a346e84289855e2172133d029054637a2127c7230df606ca103cdd3054e0fd20fdc37d177d076e0a8802281a7034c1868e8e82370a241a840d381a6397c1848f5081a70c4c73e4061880214b40308604805b3d6c189906a804f009c85e802d058609c2016d0a103b6046c01680d31e06077c4ed41db81a6430439c8027217a1b04858419f814a013cb8b859e8237009c85e82b7202638cc07e8dd4817f00440714027a162404c05f8d13023641bc05f8d132026009c1558689033e09ac12f84fb1f66598c8dd87ab05e1067e78191cd004e00b406989ad136e076c0cf839a83b7009c0168f0303b2104c4ca411b8202375206ac2bd04e1034e860828b20dd02fe1389013004e0aac06a8dd502363ecc2f9906f01a638cca8580fd014a1e543ae80be81a700b402980d282370aac6ea803b2026009c344802d04c257bc3338405084a42dc27d90a90b8e543c3e187b3139e0af471940d585560304134906e81835c4c15540bf855602f4001803108ae53bc8544027a0de0aac0138d130f020aac05f8e332026375407e80271a260304344802d0bba42dc27d917f1f66015c069c9751e0503061229712804f02fc71990131baa03f413882450556012412c824d004e41bc85b8fb30bba0aec28286771d2a091405f8e331baa0294155800701820c9416a40c1a14200b41dd904f040e046c39f876701a606dc4ed40bf817e344c80986e504e102fe1558245005a00ecaff826720dd00d620294da805b0aac80980351f6600b4126824f1a261a3485b402d83f638cc02782f3217a54343ca87990eba1d5c3b490b107ca344c85881fb1c6600b407c8dd50222029401396b5239a0354202847f017e131a01ac1fb1c66404c01680f91baa029424685d9006a16ec58688dd216e030468988b503d63c0a060c027081a42a48d1868b08ae030201ac48d0bb216ec0fd82f31cf210141388dd51c6600b485884b709820f9458b80b30b060a4468985752d6a161c3a985cf102e076c0f587cf0d16491c54880e3215221f43cb8035217d17666ea81fb1c660bcc01684fb2162098c46e84050862344c3db85cf2d691236809802d21620f946898259091a42da2ddc25f20dd0bce17987bd1f650bce78182f3055616ec1c6906e8b7716ec6ea810f1a26009c809824d03f638cc15582f3005a173c4aa84050faa1d922e7c7530eba24122ddc2f303f60e5c08945118bb20b92178c7eb05e10bce78190b705e6173c68942f3a02607ec719859f0f321d5c3ca875d049e03e46ea82ab004e0294b5a8da1080a42a48d180bf88ae02fa0fdc649216100b60fd82f30b7600b20fdc51121520bcc68987d9218242dc3609013217a07ec7198649821a3c0a288c511216116ee2dd82708a231f5c261875885e70bcc1f2c10f1e050bce17986cd072f1a3415542f38f7a00b63eb8fb3005a344c17990a9299242dc809824f0be20f9435280f905561a2c5f087ec85e73ecc35e90b7005a344c80982f31c660424085864904e10bce2e3802d1a261a9407c804f0b3e0bcc3c18799072e1da4858810f1baa084c28846bd85563ecc016868d1a2516f606082f1000a58d43d7402d805a0934809402d87ca1f5c01685bd080a1af48548759a3460aaa35ec6a501f2065c3fd90b6805b00b401586bc8b7b012c1f286a501f201e43ac87c30b7a42dc0cb89650d7b42a48dc8f6c8b7b03e480987930d790f9615586a501f20f943f78d130ff642dc2de825f0fd63eca3fdd0b10fb31b2486045bd8fde344c13890130fae181c13b82bd1c66044c26190c1234616f43ec47ef9e06173e08790b087cb375480986a507ca344c130826d1f6642dc2e787ed9c66042478143e59baa086443587d701f241bc135825f216e3ecc1f28b428fd742dc0cb971521511af685e86bd21810f96202840d07ca42a23ecd0a903f642f23ebc4bd21611b9612686e48fab09ac83747bd857e09c23d0cb45276a452a372c2bd1f65147637d871b1b15103e1678442834f14740d343ab881e1b92145c3ab051519f624387228a630a14005867c84a7341c80381011b91089e12982271e4d0cae195853083ef52fc3d081f719711e8612b87bc8f1b340c67e846118d908b602589790459105e05384168f0309a44184747814a0f7a359c74721e643c4354903287bf00bc1ef41d78afa068435981d68eef1a14b8a847a8edf061c1a94747a1ee40d435386ad206d1cde01f82228b4f3a8c75286a71d41139e2d785a7090e139a39ac51727b1114e15587ef03e6114a0a3c1470021114e0a380110c3a07d6a1d81b4828f07d40a3418b88a6062a399c2a31be51c260f48018851f32541478e728c2b1a1430a46758dde1bc4221463f854631da31cc2a5055e31aa2c1c11114c913ee80990b70d5642f21d4c5831d363b1a145c0071ac2001c0f881690362069443941f183e23c0c76e82a31add07c60f882af0c7107c676982a71acd0796515933923410616003863f0bbe061414581b2830b0ea40f1863f03ca001c2ef871b036a0eac00e927303e25c544de868109f6070416e800900760dac317861b01ee08c40c243a98c7e001c2ef83a88c7f0aac00382b3051606c41d5863e851715bc2b1828a8c932154366463d970e04b45244633807626f2304c27f0a0d16f636086d08b77)) (q (ReplayFast.packedGroup 6 0xaac0d1814703ea310c2a2917909721be44e3922e83ef06c4305864f056606940a381d5036a091c1d6854b0b960464ab484c506ae18dc76581f710f1172e0e7883317ea03dc2569587254e07ea2a5c81f0582104a1d6c3ad057a104e41981ce848f0b3c0d8860b03460024209864f0ad207540d28147039e0acc2bc883305822fd407982bd05560b3c3dd85cb0a9607ec42a82468f771424432464f836a1874b2a91c10c3a051c2f4955f03e9182e0d281b51086187430582210c9e09c2125c5f104961eea44cc51909fe397244bc40d2019224e68a90ab081a42e2447cccd1f5e10347d84841886e2104008488d898600420f2d17903c906560ca8d1c863b0c7480342f1850a392c39141fd82aa11ac17881b0839f07f40e7488b89720aaa0fec86703f92226aec801087ef0fdc0084885850209723ebc54b00210ed61b89074873759cc00841cf873626a40ea81ce87371f5c0e781470769073e3eb89fd039e240c4d441cf8fae0dc445081cf035a0e6a0e7c1a10fae27f456b81ce90fb00840d94535ad9214d21c1c2c5056506fe26b85650ad20e0c98681b10b2204340df487b84de0d3a08dc2b70d99001e003811a8edf001c3b74323800e0c8a26ac00709a907f600381fc84b7001c12d4279800e09e20c0c00703010d2600383488207001c0814879800e316243bc007168121960038ca483f7001c0fd4863800e315a42ec00712e52036003880c8f4b001c3d24855800e3f2a41fc0072e1d20c60038900905f001c47e4351800e0d42412c00716052026003894a83ff001c0ff4801800e22c23fec00715f91fee0038b8e8fdf001c55c47ed800e2e5a3f5c00716bd1f660038b928faf001c4f047d5800e2e7a3e9c00717311f3e0038a4c8f7b001c57f47b7800e2aea3d7c00716c11eae0038b9a8f33001c5274797800e2d8a3cac00717411e4e0038ba48f07001c5824777800e2a123bac007160d1db60038a4a8ed3001c52a4767800e29423b2c00714751d660038a1886af001c1ab4739800e1ce23a6c00715851cfe0038abe8e5b001c560470d800e2a9a375c00715791b960038a06872b001c1ca4679800e2da2338c007175519760038ba88c7b001c5d145d1800e2d92256c69f10c612b42e886c30d6e0d942c98515092a15b44a0851d03651746398940086a7001c1a94597ae2a0aca27bc67909935c54155446989ae0e0c8d043f1834644e2049c093002100ce3ba93430d4e00ca1b5c43700210ad62b6883f0ada11ec23c91a1107508762b58720842b0af415942139c4e072c77740dd83422b5c2a940d986f60872039c53b06b9004600380730e7e085423b801101ba0364b3282b50dee084cab9886d101e132427b88e12b76181c3a681b1034614dc0cd861d04f10ad606c82b524f22b2a15ac00700e60dac39f4215800e01cc39f83f1042a279c15a836b802211a45304215800e165c039873f002208541f880dd0ba258641b545d1ac4e03721f8c59701ba17441f880730e7e037400b8bb48ba301cc39f80dd002e2eea2cbc0d900e61cfc06e85450b2e17444338bba8ba303742e882eb10ce0dc439682b580e61cfc15a8aca8ba3037443389e680e70374433807301b211a45658371039e0684904407381ba219c53080dd10ce036403993e710162eda039c4c900e60372264d27901b3037426485d115960dc431e80d90e7d18f62e880dd06e21324565801703e62eec72d89e68ba3219c06e44c981ba219c0ec8a6103420df41b88ad7178102fe0038017017d11a654080dc872316440d842b581ba0bac19c89c281bb001c5c680070ba20e4439f8759127618f45c380dd242a292429e8b8b0b12204c907822b263a1b945ae82b524f10e4600385d10e7e18f45c38759242a29248818813241e0e4498e89b516b90e4600385d10e7e0e445c185750eb218f45c39215149214f449d8b8d0dee03744ea9103102e203c3868607102a1f9c409920f0dca1324220865d0caa11a41b2465da7921b321c8c007127618f45c38b8d0ba21cfc3ac9215149214f42be81a101ba27548818817101e4eac37386eb0dee1c349238813241e1a9449e893908ae0e4433c86e50e4e17b43488825101220f4416865d0c3e009c338940a8c7b001c5c685d10e7e443440a913d2126001c26f8759024a55bc31e4759800e2adc2e887850e7d174600381d5156e0044524814527122e32075c6d50ba255bc07584848e7f001c5c488671771033e06790cc86bb0dc41ae46e5800e2ec44338b848d7b10346e9468b9a1a1184637466d80760aaa333c5ef0555160e2c185048c93251480c45d9860e417a0ddc00d0375175613f82b28b9f001c191964e8b7706842ea4583862a0c4c75345059f223dc418b8e6689f703a413f913a898f376cade81011a2d123635d8270882707cc0cd43e5800e2be44338af2869f001c1a74289854e0abc15584c32346406436481f1021e04341de42678512099c01343bb82aa46d21c7c00703621f4c25c81b52dfa05349da8f6f0e710c360a2963685f706840d942f385e61be46c542f385e61db4005819105e61c6c3bb42f386823ba2178c17303650a2e167801300164934240423da106422c2308dc2826f04dc0988029088a4a6c24241e3804e42ec35390c2830b05fc7918173237d007615182a7004d001e11e828b05f60a2c0038e7b03c6) (q (ReplayFast.packedGroup 6 0x14400e8211003a062c2eb864b00d63a020b4c29702d207cc39c8d8a852f00740c5872f04d601ac05d8f210c5d0a2621b80110512339a108cbf3053a0a5a0c5c18b038f0a7400e82b317e60a5a0c5c01d0bc6062c27282ae8387070c0e3418b803a0844319801d00d60ea479086550176062cad986c70e65084600e806b0022084414f840d05aa0bc466084e11e421b1c67782a318f10bc6319801c85ab007431980ba853f0074319801d00d65c5405d86731e42062c3638de7054640920c5c01d0c9612d4089401d82d20a7c008818b05560fd4b8a82d50039062e0b481f30316099c3648738853f05a40f9818b053e130c39c429f8556066c14f872f04e2044c056877d05e10a7e0b481f3053e0aac261811b02260254b8942d5881a099c08782d50175066e2a387c882d30b3c0b48183036218740d185370335139604a8802887b11ccaf34375a1ce103486e41c7838a071c21e42af86ea02ea00ec4e5055e007480643f587ea00743418dd285ab0b5431c863e855f139400e82af204513966d58de3054a373a253c4a700211236311862906ca19f217ec2810565030e37f803b00360bf43c080c285a7123416942db8a820b6c272454fa48e2ebc9cd81668a970ddc43291f303f514c62bf801710b9141639c824289ef0fec41093cf06a513266c28d3d0b3e35da23ecb1515124bf458c44779dfa088c365446f8ece114ea0d85d0818b14142c180c48873192468b441f99ee3fdc0808dbc8803350c0808c82879f153c008438d90e6107c15841278eb21ef40938776849f17e42fa849a844f089c154405da00a36946708f9300ba385a035c06b049e12f423b87388697000c3af874323160f3c67e8ffd1f4e598c84243119f5642547168d0300ba3712179d07f20ce0c2c81e42df992238f42068e46849f093c08342dd841218741b9429986ae0a6211bc0090b4610048e0823704760d4c13b4299a10e3422127c18b05e6177c912406b80d6093c42d4289a0421034813424f80d6225416e406b849e0a249da81b305320b7ca6d96550c5a01aa16fc289054f4714391429988ee1ce4144821d08f10a2625c80431379093e104803b049e14dc8e18209049e14dc608424f807608240d881b3021e093c742847d08f246e4226809500fa141c8d0424f84e206cc2ef84b883833fe46df810119f106466878e3101f637420adc439002102ee05d815b004e0a9c0c881c10022093c0c582992ba20a2436486bd1b9d0a6614c815b053f1ce40c5429982b6114c05d424f82b6099a103d16f0e4507060ad829903222104155838d1cf50646264815b83220acc103829f2a660a7c008819102b60ea40e881c1081a093a14fc207053302ec261829882b7081c36280bb02b60a662608739008d056e10381910176056c0868d6082b7064410386c50566498c0ad82d2849f31bc1468cd8840f064435041c19b9e0a347ed41918322178c32585308323011c38b829f17e61efa05dc1cf09ee19240e7830301760644103847309ee152c30d824f05e6163c15982991ac22ff42f1871708de07140ff81ab0fea070416f8e7106223fb433b868106963fe216fc2df05c618f2127c5912b7e04046b34191839e02ec30d8271015a0bcc3be87228177073c30d80bb04e202b43be82ab060616f42d285b50322093c3918643038a16440ff87f50de516f60e7861b017612d413840bb839e186c05d858f056502ee0e784f70176152e619810117f502ee0e783030bc613dc2de82990a963a042e5871b0c8e182c0e78da701763aac3cf81ab14560704072460b839e0b7c17181011ace164408145cb8b7a3ba22a5c4f70a960c0a2dec1cf060613dc790854b8d8e192227bc61b19c631bc153828d004e163c66c44b5815a0a12103c4730d8a1b1c1034381896a0042103c4b5159a00420e8cce3112e40420cbc4f70d8e009c36086a504e20aac1038197039e152c1c081d1202240542cbc63b0b861cf43e641d18202374c6eb85c30c7607421c0c1cf0c361a946718d111a2a170c2f88597008616f440384052a1e0b0441587c31a1646ec3d9919f07020bba2dec63b0be2170c35284570b7a19822cbc5f119c6165c2dec8390e9246ec3d9919f24020bba0cbc6a501f212f426191a30022223c449819719c631bc686868b006216f20cbc04b097640440cb900c897712eca84420789ee1b1c15580270d82081c2e58011054e103430584bd0512468c6e742a799c60a9c637460b839e1b1c0138207081a182c08084c91b9d182e264900c8b97009c10385c30d4a101426181cf0992152c2f8861f105620b48dd88110f9a165e6718d0d18de236c68a454b999a3e540808d8c89ef21042a584f70b2e044c08d858f815a1ee22b7cbf30ae113de2a5811311061ae415b406b89ee01ac2f786d104e1152e0e783039a1e0c0c80744c599ca36a407d8e1a85c3045417081ce88270d14432441185820aca0fbd449039d060e0da81830c3a06c42b7965523861c8a0c1c1b10c161bb40fb82cf036a060c088841301be104439c83571df9104e0fb82b30362182c3768183036a152c1d69279039e2fd40fd82478e720922088c1110825060e0d882cf036a00e4235860b05561bb40fb85630ad249e40a68739048e14243c8818309de07d2123c35110ca203484041f78362182c32782ab03ee163c0d881b50072) (ReplayFast.packedGroup 6 0x97c1358196831b0dd4699418b8a36215a0c2c01d0cc9054600884c1039d03ee25f8010812302440e740ab89660042042ce371bba03ec68d4083898a020c07f81011a8d020e63880fd191101d600e86188027004c05583531456010c2f491b904be088c8d18469041201ac042807502a2106404191470f4a12040da810d09ed020e00e82b106ca0d4c1048bd1030a157c2b085630105061600e850923a6142c196815f29220d24a324151803a19bc2a3820918ea10ec1a6811f090e113c33a852109960b6203ac0131456010c2f491b90446468c2a38469041201ac03a818502a231d48fd834d090e0b640598270830b1c949fa914703650546042873923461064042801301560d4c2f491b90412130c3608861090e1c8c8a387a480eb010c0098a2b044602ac8d1854700d614842b0856308761c8c3909147107e06bc26180748247048c76f40858af2004c51580430bd246e411191a30a8e11a4104806b02a231d41a6811f090e1204042850682a315e4009801d01560d4c0218a2b044646e48d18547041206140a88591228e5694a4887230a12142a0c2c5791456468c2a38013003a02ac1a98469083202c4ab481cf00d617a4104861123fa4dc419684c702a7107c1ac8cd2826721742a194c2802728ac09991a3002646e42f48209003a18943778443089e2212099c013079a17a48d18a2b041201ac00e8bd1237218b43128611090e20fc391811f0e72079409981ab129d04ce00e866f015e115407980af0a71021605782d8802717a45158209003a004c308806b2d1a46e2009c06b002646e438d8277010a09c415e811e810b004c8a391a3015602142c881b4810b1ce426187a4802708242f48043234601ac0098735010a1c8c243860104ee4702042c01d06ca1ce426085910d62073a009ca2b008617a45e88209234601ac00e813306ca1c5c41f81530832474c08e80130b220214088401380d6010c51591a30bd22f440998717003a0d9441f801302a700742a3820918ea10ec15c83fb0242008c0d2894f015e047e0fc81138226073a009c01d06ca28ac0218bd10412468c20c91d3023a004c042c05b023e008a009ca2b234610648e9801d05620d940218209015601ac088815300d628ac8d1854726d22f440558209003a06ac4a791b928b609dc0098085066e08e415c4153adea07fcad4855a82672f4410487230ac21c4424383af07f2474c08e83f923a6151c63a81530b22044402d813282a709c42a38c7507f21ce426186c1039e181415e861b04a60c74185840101fe33c20a8c481036a16441a64131922a3be2055c06b008611a451591a30bd204c40558bd10dde13642a3820902a6064c606852502a2008c138801d22c60a0c38a83a5091209dc2ff818482a704c40a981778ac606ca0a9c06b0412010c2348a2b234613640988bd10156054c13886ef0a8e56840bb86512cfa062a0bbc06b0412010c2348a2b234613640988bd10156054c40d825f02ee151cad0818d0832062438185ad030a09c437782450a8e101400e871522c6164439c923d10ea065c22a81cf129e063c26a884910ca065414783091fde04046dc418f83860714ad1418d8d9a1c220c5cab30ce9061636586b30031054e51591a304120eca099c271010e0442055cbd10dde1364104801d0cde1c64227848907f2054c0c78a1702664f140c681110046097c05584930c09054e5e886ef0412007422783f909b219bc244871b0562151c0a98209003a31047e78db5014e06140fe91be830b3104677824504ee3e740c4891f0bfa40da0a9cbd10dde082400e844f0a8e1364337848918ea0fe438c871b05620d94ad0840502a6097c0bb81850afa0784988852d039e13342fe83a7039a0b420c2c39510ca334c69190d11bc22d0c7db4153ab42064c13b81530bfe0e54432801921a21aac86b411f823e02bc04141698bd211a4104801d06ca1c8c2b08185090d04c609c8a2a824732bc0808d7081071c7c41f894e80d701ac01e97030106048c0bd8131059e5244011412380d600f4b81808301770b3c240402d805a3a1a03bcf7f062a4392035c07700d60aaa058c329064d01de764841d084a00f44b4806b00ee1c6c8a3961b0e364df400e866f059e19d42a384d706ae0d4c04a8509091602ec0ff91d31d7e048c72a407780ee02c404a835681630b3c00e83530a1202ec8e985d509fd01de03b8354810b48e49e6945480ef01dc84d801d2ad20d9439c4077859e0074284854709ae02ec3c891d302be13fc0b4937d0e2e458c159406b807a00742f484691456468ca77806b056201dc3b98781010a02c20b4c1ff09f102ee2af85610ac601d460540b1989a073c09d82090902141c05782d90e2e423a03bc01d00d60ac48d1803d012a117203ac57d0af207fa035c271234628ac01e8209003a46e4042860909010076035827105560abc00e807500ee1c8c3be87ff03360a2a03bc07500d60aac0ee8643003a1bec3d2859104cd01d603582ab0c860abc336838702f6394424087230102179c110406b855e01dc035864b050a02c434282af0e2e18cc14e856e80d70acc31982ae80a315942348474803b00740c585d7059e014433486c30d8a01ac311844300ea1b6428e81690176071c1358bf90546370a0b4c72f04de087a035c18b003a014436185d71b160e34774405182d2))))) (q (q (q (ReplayFast.packedGroup 6 0x48c1638001096e044416782710cb60b740568c031d82358cae583bf009617cc31d80131dae11842e681852cea20e21dfc5792b0a02aca5885f90bee183469280f685bb04043548d6e837f358425481be840f12dc16e820704231ce46ba4207898a060c10881f1042e086402f8123058e000425b86a51aea1b2410383cf0a920e3478889e90202357c1a2c5971ad9081e108811104e20b040c184b700be084426281f10432085c2578d75058e1b2413b835304e23c1416784870a32145c2898345040e0ea439186750ca60efa103c1c7040d12be2c594a50a9a07d2108c4b704220bfe3638d74842312dc10882dd8b1635d2108c4b700021314163805f024608441d9842e842300642548211003a133415881bf9d8a3b044938d6280bf0b1c2628183096e04441678491095e1aec00e8217056235d41668bf5037e017c3eb83b30859017e166805e82b311cc009405f925e017c602835b1801017e248805f05ba006c0ac42dd93f20c1401186df22bd017e4fc801500be016c17f80b1143d06fe08882cd17ea1aec00e821709220b3c15083af0af2162c16e9279037e1eec69244af856e0442163c111059635d40888183098a098c00084b7024612bc15e86c7003213347698ec502220b1c26344cd82021aac6b644cb8d661b2c00c44c5898a3ab41558d751da60c5438d8ee0898b0aac00081011ace35746ba83150e3635ca000c18300020aac64c84c51ae9000600084cb094709ac3584001996632b41388c9f096e044400082c50d92048c3548018800332b41388c9f194631941518217043212dc2548cab0d5a006436083ad0246326c25184df19460a8c48a88270fa220e465391bb0406540422b8001000a1d52251c63b19460a8c48a8827071a20e465391bb0f36128a265ccab193e328c63282a3096e0ac464e8cb302221b1c00c86ab02460b34263c35b17e905660ac80f6898b328c18a871b1961130e21684b6822b0b3c08c811500a6183a260c095023112feada86ae896f0b840c184b704d23bca170c8511d7235ac78084a91db20b8425b841103060e0c78484bf1e2e0e643c587ad05de3bcc3559630897f231478a826f1de512f6158826d03d112de5aa8118896b0a0c00c44b38fae1652258c6c3055512be1d682708957109400c44a9848a060a0f4c1e9094b1b3400c449388520e2a246c01d04fd02360f9808c891740bc07e8dee873703ec1cd4489869a01ac008419584ca041c2148738820700f41ba408d8fae040a040c01305fa094c26b95e12c460a2c13c85a9016219d403a84870dc1007e0468081032a007a04ec7910a5a027414b4475891a006222ed4910cf50e5e361839688b3085cb11444f8856006221dc69f003110ce2f2838c87d70714296429187d64dbc1fb41e7a3720aaa081c1510b29038e073811281bb05242a981250afe059406e81cf036903760a480dc80b30fdc008401980b2049400c80e3020610cc0f3829080b30bec02c443781ea4dfa21ac0112b3e0cda034c5f100d201c44b6410388661ce408381028867075402c443187ee125a07cc0f92e19027607c809c854303e4150433b81f20cea217c0f909a10ebe07c83ae813303e404c442d81f2133207bc0f901ed07fe07c8962839f03e40ff41198232073a08ac115039d0abe15781ce853f0a7c0e7408b8116073a215c88d039d025604a81ce80ff01fc0e740938126073a214c4bd039d109e25281ce884b12c40e74423895e073a086c10d039d042e08581ce821f043c0e740898112073a073c0e7039d07ae0f581ce83e707cc0e7407d80fa073a06fc0df039d038607081ce80f701ec0e740db81b6073a084c109039d105e9e681ce814314cc05042b58bde0ad2066c0cd19f10e3e00e838e837308340dc422d849a08b215cc01d057109961d98264833f03f40cf428d851a105a19fc713067d10862ba9366883b00742dc4107803a041a20dc01d0c21053600e814c883300744454405803a139a04bc01d012d100600e885a87f7007437643f9803a1e721fac3b308f10f9e00e87c087c700743a243e1803a113a1ecc3b10cd50d1e00e834687af0ecc39043d5803a21121e9c01d0e510f4600e866e8767007425c43b1803a0d9204ec40501390ebe20284ce875310142a843a5880a0f821c6c40507cd0dd620283e286ab101431b4011887600421a6c43300210cde21a8010865b0f5c008432989520042193c42300210c36212801085e30f4400842d587a60042157c4b700210a7e2558010853b109c008408b8116004214bc41d00210a2e20d8010850b106400842838c5a004204ac0950021023e047801084f3189400842678c420042129c3d5002108e61ec80108443189c008421f8c560042108c42d002107e6215801083cb10c400841e1884200420eec42f00210736214801080ff01fc00841c78a8e00420e2c3fb0021070e1fc8010834b1bfc443419b87120da206bc01d01ad05be964850108b102a605481ce80b3066c0b78059076105be00c81a5038a066c07181450ce255f43c186f70a86071c40981c310a6522c186816f024a04b400880670c7a4b7c8c795770dc6004c385860704f1071e9ed80e2838b066c3b8917300322cf407141c3a2060a420d7c3fd2d2906960cd80191502038a0a0c4f30281066e396886715c906560bd8480831f09147838eef04d2) (ReplayFast.packedGroup 6 0x5a40a9401bada6025c029934b0072105c07c910b12e2006cb5482830e7105a6b698097269600e4885897104c208520a9c1f52696079404b96d3221600e44b8801b03fa1b1c0a98e7b020d054e88580972da600e49a5897103ca006c0fa81fd0d8e014c20b80f9061a1b040b49609067a09143698153004e41a41638b5b20e107f604b96d30072006c08d86b91d0a0b420fac01b2d521ce20f2d6d3012e4d2c01c910b04e625c20c9c0b328b609c204bc09702a75b4c07a816926965aa420596d3019204941b88193003e054a0c9c7670f3249f43b4415382a61f640bfc65d26161e520a9c5891026205c975924702a603943e9879317da4e9a0a9d2cb0aa61fb414d87d481ab10b48824097a696006cb5496d3082e0c0c07a80970d92035412283570665035636380d5032d025e00f842c8037105c0d096d30036002c0068039012e15f40bf804702fa054c2b883050b6a5aea0bfccf502a610e204bc01b0082025a0bec9f902f9006e00d841726965b4c0c981fd04260b140fa90c301de192480c8d1702fe03e40f28381041e42ea109c19303ea0d8a0fec19303fa084c7f3835f03ea4172109c2c521ae03bc66990cd203e03e40f28381041e43420fec19306b207f416281f520c603bc20f8ff701f205fc0f2838120c2083e355801883fb0d641ad81931fa607d60908dd88327083c106836303260d6c1ac8fd28327083c1068f6506c5006eb6980f5003505f6623835918b9006eb69817d0036064a0f3cde11ef2435c75790d083270b3c6ec401bad525b4c0d084170afa006c26e812102fe0cec0c981e719a6417485281e506be3f9c1b28afa83cf5aa4b69841702fe0cec0ca82c503ce107c1ac843883cf07941d886ca832b0ec413841938c2a3ba20bfd0cd032642d20bed6a9082e10b485a90cd02fe05f4090819386b2417a0bfc20f041a56720becdd92da505a60d08135027a0b3c2d5410784320aaa02ec763022501463eb85450719007e02e8051003e188c083401f803e0ecc02e80510b5e168c61a827080a3007c1d982a7003e0ecc167805108020fd422586750866010c155405180ba0144141810680a3017400f83b3059e07a434c867500ba0ecc00f81e9281e0074167838b11020e3c20c82b508f209c4083811b008201442af844d057e06e408f831f039e0252083c01f0766079c200405d803e0ecc083847908024ed457481b3006a01743eb873880bb0ecc00f847915d2099420085e50de61b5cb2293b503660104ab18eff006a1594083883f0a5a0a2c02e87a103d1017639c8106803f05a420c85e7073601742368043003e05f405582af05e207d42be81a1068e15c20bec01f0832017402181690bce0ecc01a838d036a2dec2c883dd0329007e20c805d008605a42f382cf003e0abc054838c803f05a420c85e700ba010c00f8021879e15241c6401f859e106402e91b9003e051c1228043073605a42f38021076605f40bb8b7b090255bcad081fd032609ac12f817f05e2238c00e83af0d4a1b040cb8865072a0a3c1848f9f19e6415482c859720ad05fe1c686f30dae05520bec41900ba051c0b485e709e200d41c0873905f1017620c839b02d2179c1d982cf08f64f4c48780972dfa157c22496550b2201740f594c102fe05ec242817d04261b5c37942138776055413b86c9075d017604b83b32dfa16449e9816900ba13bc1d482fe80bb10641d993d302d211ec22584490abe5bf4487839b05ba115c1c882130852043c08680190bce017408e81351dfe0f5a02ed655048a00fc2f3801d059e04fc01184df0cea1bbc11d8237103603b402e83110d520d2c6e34213872210640b483b327a6025cb7e8591007e11ec22584490ada157c487839b0bce0b3c1d781cf0d92156c10983d7859e19d420793650dae100c2964213807e595416782351dfe04d428383db0b6237641a9823700ce067c1b8846f29aa204c40b920f0a9e218a0cfc1b720da3fe41098dbf033e3e8a1c8c09707665bf42c882fe863f05fc0bd84850f46055217cc34707ad07d60e781f482d305a420c91b907f105a61d9872526560e441d9872526562ba416784050042007422b83e3036211ec1e2804107d61ce421486c90d820aac3a0816900ea0e340e781350b6208d417c846f063e5354908886287d70ecc17f872485f31a941228371004e065c3318269107240ec8388fa323760be44bb43dd836606d40d08591039d0efe0e1827902b50d1e38886f285bb0ecc138402180420d1c1d9887c804300841c082dd0e710e6e1d9856508d211ea010c39b07e200821cdc021073600d40d9439b80420ecc69693d2868b1b0424883ae80430ecc01042ff87021ce216ec3b305ba008601083e285bb0ecc16782dd0a8a008489c83dd002a120216ec6d905ba179437942dd8db21bcc04b867f0b225912163c35320d90846398839a840f12b400c41f1a63a1eba05ac4dd0aca15a405a802282ab05541f541bf838e13d208cc2af0231048ea0780170ff502b602081f480bf070c0084001837e12dc00084c5058e017c09180ad040e3b7476081f10d4a35d436485971db5081e0c181f1042e1a940808d6f1abe11dc3648344837f02b417f84b6830b007415840ad8422060c000801900be048c16384c5003a02b415881bf09461332056c4c50952060c00e8217043235d400c820700be)) (q (ReplayFast.packedGroup 6 0x10f41554083850a0c3411c804105560e9c1418e510d8e10b424e82c303ae020a032c03505e208ec077842d00860784186832704f209ec13f832d02ba083414281e704ea098c0e481b3088a451c03241e7806a0bc411d80ef085a010c186832704f209ec13f832d02ba083414282bd0576127419a856d02e72bb413e40ef806a0cb413d827904760c9c18680430d4a09fc0ae820d055607243638023074e581407782c103f6079a0b0c6750e45057610682bf05860b1413a85bb010707ec0414065a4724a44283806502ba05840b9834f183d0a0e2b69451036509f60e781b084f7010c1594279806a0c9c1868043103a00d4193830d008609e40218035061a0784142832717b60cac156824506a109e639d8c391826095c5ef423b837600d41868043047609de1d682b28477010c01a830d064e06ec10ac2750305084e26b945112ad06ee01a842b0e72010c01a81e1061a0a14193841703762194af081fb06562f6c40e82ad0e7630fa0ddc043006a0c34193829f021a0abc20b82ab0caa0acc1e282130576207413a8264806b00d40dd804310760aac15982cf0bc2192c10183a5007a01040da81b3021a15b410a951d035e19d40a64215836a04340d9804305560acc32585e10caa20ec20b83c5084a160435d86c7042a08ec124827503f6099658a847d0aea161c40a87e70842118cb528b1a84773a0c17286d9047e212210ac8351c120c8c2e7886504273de46f08e3921a2348c05285d2806b084c10a803500860e9427482aa806b00d4948823a84c715b40d18286847706ec10a833b0426010c15585e10d8e080c01e8041074e06d407a8348806b085410980430bca00d4275820303660dbc4e385810566068436383a705820af4669881d04ea07ea10ac0431075084e0dd8043107610ba0ddc20f0bc211cc10183a528ae16440218203074a151402081bb247102b605681b4841f010c15541fd8bca079600f820280bf09e402f41c9802a04d4240415988f205642b840978392025a0acc6db0b6d0346073811e812f072c04b40cd8afa079205ec3290031010e00f80128007338400180d11a0a33fc0218d030d5207f400c40438086000c67f86c50e723422021c20f19fd000e67f8d0119c2000c02180cd017a00640c282e30d56335c6828d0918da1ac40ac80fd014e164467e8c850b8e12441a2842d08ae2062066c0431a0203341078ce1048a340c356801919f20a9468486c11a0a084c413883d231646e467e8b7318d9084e6818ce10d5a006468486c11a0a18ec2f680030b8633e4152801f067611fc32f8694841f085468440cd9a02338468186ad0032170c67c82a51a121b04682863b230233840018cf9073233ec636827101fa0b0464240439a020aac6708043003202f63638d088087000c63680fd190a1aac1c18d048007000c66b801d0086340c1588cb904ca33e2021cce1004a006435486ad1a0a0344680402598da00740018cd70d4a00941588d030a06000c66b801d004a0ac422b878d19fe17a402182030855009605e8025019902f61558cb919c21a94636801d19965cac68486c30d72340468285c9097600141ef40258006335c155864b18da32e40178ce1003a00943c7876123ae0af4642402598da33e446283151a02341c2fd8510800700740018025042633e2012c27b04e231b400180d1056633843bc82771996060c67f8159021a33f464288232a49000e67f8d0519c209ec63682b304e2029c2f195110f4e1d8405e8003004a00c422b8cfd079a080c680842b041d08562c88ca081a3338463682151a0609c41558cff0bba33e415185f50d7e0b1464280fd014a0b0c67d8399047603441e6876119fa1ec42e291c9048a0f0a11dc0fd08ae0abc00183c30ec209143d891c8842b08ec10a8c84847733fc35b864519c231b407e823b084e4ba211dcce119f231b4151823b01fa000c3ad919b0ebe462c3a180a519fe1adc2eb85f50506335c15983cd04fa33f42cd859d00620f2c1e1824504c6542c6654283850633e211dccff0d6e006432a8cf90d12115c10a8c8504760a0e1c28cb904cb0c54683871b1a1108ee6708c6d08ae03443ad919b014a33e4151860717c6335c15983cd04fa0d8467e864108be12fa10acc6d058a0acc166821481a333e4151952523ae33f401280d0842b33ec6708cf905460ac41ad8cd684270d6c1648cfa83fb1b2468441f581f600620f2c579039d065602b809882e705cc0e741699a16103484e40c7804e3514717863b0a1d00e607a80c68037006c294851f007205a42958519041a0aac01f81f4807305a410680c700360574294934b082e03d40ca8039074e1ae4363849a807300e407c83290781065600d80c702d203d410681d5082e061439c8d8b074e09fc01c855a82d3031c00d82cf28d2156c01f82b2818f031c00f801b02ba14a428c934b0342105c0ea82b3007e065421681690566047c04c80f904da12220cac195018f006c0d080c702d307240d840c7803e02cc00d815f023a147c0d084170afa15c406381e502d232a20f2c20d03aa007c059801b0a5614a428f851903ca00e40fac48d0c19079620b8763067610b436386c90556056c01f971509f618320b4c16906b23b446f041699c4a3fdc07e8dbc8037025c01c96d32216006c9a5897104d20fec0fa4153a01e1ba4857401b8036) (q (ReplayFast.packedGroup 6 0x6208ec3b100310466616801881f70f4c00c40f98e620062070c6c90031034e3608018818b1aec00c40b18d720062056c6b70031027634e8018812f188c00c40878d9e0062042c6a50e71019613682aa80b7320470e840d1c41011610b804480af05a484f405180fa183a01ec3ff01c2125a010c79101f1003671a90b4800f073c25b4001806a010c0008007001a00f4042881c801b00d40038001048a0194021800d0b5e01443018601047e015c043802106560d3c0c482768043010c0008007001a014411f80870482091401a806500b60734010809e810f09141a88c5080b700d400380650002091400685af0086014411f80570c02090430185b30a5a0acc395811d0901015e02184dd0e560aca028c035008620740f483b300d5003601a800700020914032804305fa0034615881d0e1e014402b834f004205e402d82cf034d016e296809d052e559c10180e72a95015e02180070002003440e803500ca0bf420784db0566015c16b80530349015e021800700021c3c40e8c2b006a07a403284b907d2080c0e38297161101460328351065e1bfc5918442801b00d4000824500ca010c17e820b0886003437f964b184e0172006c043006a0004003800d00ae006403282fd0416110c26d81e9048a016c0288e59048612e4243871b00d61b84192832a80b7141400c4057803215e4282400d806a021c003c001048a00d4032804305fa015c02d94c907d2080c26b829d0516003404b820b088602b400385251122226459b827f1862050a003c20b09ae09148a6865917ca0d5c1a88325000e1b82056c5a90dba1b5c1a8891c812f0914145829d00860bf45ee824918320e1c0a18443090e09fc04b852d0dae1c8a04bcbdd0a5613fc04b815503b5025e122834f044e000a006c057006a019402d82032992003202dc001048a010c02d866706a9016e0218001048a00d4032805b0cce18c202dc1f9001b010c00680010bf6099c1234057801a000401a8043007a021415582490d861ce2006c04311160034000804300ae12c4021803500020034a6485fb048a00641aa829d0b2a09140a381f305d20d5c1544057a9923da201cc267003100360008245006a0194167841d0c61000602b809705a200d400081e91646010c17e8065034e00e413f82d7001a016c0fd80870032090c38d929106ae41e2043c3b103d1016e02b809705a200d400081e900ca2c8c16b827f00860bf40d3800d030600e402d83a507d200241d8801904861ce43eb81f309120fdc07b405b806a12e40f4400d806a010c13982751eba00f4029822508d612040e48121015a0604afa817502120334238870102b1000602182fd006a019402b809705a22c8c16b827f0072000406f805b0556003402085072bea121404394d9071a0464ab184dd02420a7414581750a5a21941a98c48801b010c02b809716460b5c01c800101be039c1558655036a07cc24080b10b5e03143118739001a010c1828e82818b07cc1e281fb018a0b5413240c583e60d542498264816300d403280971646015c16b800101be12040da810903e6010c17e803900b6255c0bb80e70556110c06980fb024e0b9405894b10d860312058c04305560a7405883b108b218c2093c04307621ce474140fb801a06d40f581f312ae39440bb87db02c61b8429684eb07520a72069c4030515016e2fb85a929461c0c43286dd061d000601c8057012e0b4413f82d7164600d4032804305fa03ec069828b024e135c00082f1065a072401185bf00b6064c0a885230bee16a40ca9149035648e20a8c05b09ae4544692856302e5049e14580430556049c20c95f4824f00d403280430556441c24a80f7001212e41f440d380860aac01c8057012e0b4413f82d7006a019406983a5024e17bc2fc94b081a700d40328057012e0b5c168827f007203ec0218b2305fa05440bb9239036615b40ca80f7092a14a429385f905ca104c069419589ae016c69294410b521c0a0a8c04103c9000627c8053000103ee28a829d024e13b407d81b4824f0e941c682f5001203da07dc5450a92073a01cc057012e0b5c01c82fa812f025c05ac06b0086106204bc043056600d4160805c80af010c01a808500ae0aec1594085807a0acc15e805c80af025c105803500860acc15e80850902015c02e408580860acc15e82ab006a01942ea820b01f608d41198507004611ac05a8485071a57d4056811d08e2049c04280cd052e07340ac852c824f025408940fb80860acc15e82ab006a1754105818301f6044c02b850707cd03ee042817b0329025e1bb809701df0684055c01b0365025e0fd823110c901962f085db03d100d61078097087a002c03281d5006a0544253800901ee02acafa81b50b220c341d3409780ca075401a80ab01de178404b80fb003205442538579064e0c340f08043065a075c13d820d04fe07240119605185e035c1ab869b03f60d5c1da812683af1644159815d875a0852077c5e10425025e0a3806481070a540d081b1012e06ca032c279047600d4193830d008609ec13f80651076020c15e848f04ea083c2f0843d2bea084c00481771ca254ec16080f7065207ec39c8cd2810709ec01a830d064e010c0418275057e20ec032823b050a03bc216849d0ad60a0c2f085e50e4503be02183fa810709ec021883b0476019401a82790106) (ReplayFast.packedGroup 6 0x1022034c371009a059400c801700d20d4cb8281cf034206cc00d837703ca04940638dbf1c4e019c07e846480d301a40d1804d0032059400b81b10366073c0f2937e80d3049c0268165002e01a41ab82cf00322c940e780c3007616c2061c04d02ca01a41ab8371018d01a6026801902ca005c093806906e206040e780c704c21a340cf859880d3007c0938013023a00744358245063609a412f822306e2013400c81691a2e42ec8568fb50b8e01a2055cef702623bd2051c01f009a13cc0b6404d803e006406180a3079e013436a81d9002e12dc07a833a8147007c05180ab01b61da2055c01f0146030c29788670eda525c409920f009a068495583770155030e0268687003e028c06f876d0ed215d429d8585102e203c9d6801f0146037c3b685750ed214ec2c28813241e030c026923910c60e4c00d40df90ce007c05180db94d615d41b889f68187028c06d80c316d629e2061d6670185036e0618817101e1e64ac887688187007c00b840b0526028a060c1a1017f0e4c05540a3802e028c53e88670ecd028e343804d809a02fc0608371003e030c05f80db01462b4a06dd2b9017d031e0e0801881870b3c00e80c329824a4409c8549211a1bbc08c80008187007c0a080be8183013405f839d017e0dc405f80171fc502fe00b8057003a030405f94c10dd644343a681d3102d02fe00f87ef0aea02fc00087b70d1205c2060c01f002e07ea026c01f002e01343b386e52a5e1db2026c01f002e013479740bf88760002026c01f1206282c50a857513e1001e00c8007002f007c2bf81d5028e005c05f885c802f006400b80c3222605e200bc04d03aa005c3a68543018203e42c940c1818607543eb85450181030e0ea82070186005c3db40c3840e030c00b87d48187081c2bf81170245013600b801f03ea051c0ea8207003201343f787fb22261db2026c207009a15fc0ea87b7022e1f52026c1f5028e075400c80c325e61b942a08071018201342a2885f0fc659341e280c6809b075400c81f501864bcc3a781470dca01c42a093a90d125594064874d018215149a693530e1a1ddc02683772556153c43640c38fe21f7440781f507da051c0ea801901861b942a08071199e593437583c50a8a031e91786e3018b4eac3a640c3803e1fdc0a381d502ee1e1c59e40c1803e1fbc00c86eb0aee0f1c05084e30dc6058a056c01f125900660938019059e187405681f706e502b600c81830c3a0b3c05640b18eea4f8c3bb40ad80fa0dca04bc4c10305015e39f801f00ae1f62043c1f30e7d015e08b865c80330b3c00c8097023a0aac02b85dd01c204a202bc01f04e2021c00c841703d607cc04b84ab003a06ec22780ad021a015c1bb82bb01620dc404f825b0a7e59a437b89210e7d02c626583bd1126223c0b480c722fe0934688405781620dc41be80568163007c04f825b2cd21cfc37285750fbe506c3bb804d0e1902b600f801d059e034c0628acd053209c408380b30586121c07d93f502fa15c204bc0870226025c08e811a812f021c0898097015a0ada04bc0870226007400080b1012e0b0410840b1896a07ac1ab81f3010e04740608270812f007c043801d0226039c06d819301be105c00c82cf023a049c13885dd0502121c19884430e460584122826b042e136c8b7854b18920b6200cc1eb012e007c08e80192656021c04e801d000202c407c81e9021a049c13880c31e0a48bc076835306ae4dfc122816906e2096c04f96690dee1baca1586e481db168c0ac89d0818716bc11f82bb060203b41a982f28033047404e8087003a0004061823f0bf603b41a981e904ba006408682bb1c5241ec6e090770e0e41f2061c087013a00740008eff023a0b3c04b81e91e0a04340ba84f5024e08dc3044097810e027400e8001016203e408e80e1012e09741ab80c1803e044c11e84170582096c1be8b788163047439284cb1dfe025c2fd84df06ae372c84c95ad0695021e08e8086813f1d34101865c810f02c41678109021e0aac138866d010e027416182bf018604ec060804304fe13fc0a891990686149c1a68a1f002a07ac04f4151830e0d5a09dc0b1027639ec0c3834e827702c40848087013a030c13882bf0586043c3b7813b01db105c43240c3803e09c415f82c30cda0aac16794c90bba1cbc076833104fe024c03f8023223e030c432887b1ff641f483b84151b81021e08781e90312021a058c10f0162047403281e8816300740588269041e027404882cf021e0864835837102a2082c23740b1841e022403e82cf0212043c15582b301620b0c6c5827f0046447c43290cc841f049c1078211823a09c2107c231011201f4167801d04fe086401180c30231082e087820b03e6080a105c01f082e1fbc035811d024e09a411e4203803e06dc0fdd52f04b504ee7d28e291ff641ec09d917e83f307fc04c81c50699079e087818280bb0b1402e41e58396006a0f0c1c502b5009635286a28033009400c41db8d4a10ba0ebc6a52a39073635282a083931a9421641a78d4a130a0d2c6a52961065e3528354831f088400c4189872e006206ac6a501a906060c780188247048c00c4179842200620bbc531003105d616980188237046c00c4169832e00620b1c3d90031005e00b801882b3216400c415590c2006204dc09b0031054620e801882870db400c412787f6)))) (q (q (ReplayFast.packedGroup 6 0x24e70f82bd1f2d01ae00e80c70e3617241ef824500d6024c1ab9008818f17240c2801d018e02941ef824500d6024c1ab83c8818f031c70c810b201d031e0638e1f01bb043c6ff40c7821602f618a902c809f013c12540ab86ce0f7a04cc7d7094e0262051c1c70cea48ba04cc3f703b901ce1fb81c880db03f419c4017802e01b403983790f6a0554069407386f203743da80bd035a030a036c06d002e037c07e80732de6031a039c08301fa026432b80e080db01b400b80fd028e075402c865701a501b600b814f01fa573200bc01700da01cc05580e10146496402c40ab828e0b3c04c80c7014703f417b4099828e076407581a680e702640a380aa80db01b403980a280db005c036966d018501b62bf802501b20df40954025859e4a4403686f1009a106a001c025000504ce0f78002803f007c09941db803e076c00141d78006007c0eb41cd8006007c0e6415382a6000a0e4c003003e07220d3c003003e069a0f1c01f06e9040e00f810283bb007c24441a5834a000a0cbc1970005074e00f84348103007c04040d58006007c06a41c38a6a000a0e0c1e3000501ce0398002806700cc00141bb8b4e000a0d4c01f09f9067e00f825a8327007c128412b8256000a0c7c483000506262ab8002830f007c79741819916000a0bec3b7000505e6190800282ef5b2400141758e96000a0b8c01f10b905ae43f800282d3156400141639ec2000a0b0c1a9000505661cf800282ab155400141518456000a0a4d62b000502ce00f80b282874bec00141419372000a09fcb33000504eeacc800282634c040014129937e000a093d2650005048e8b48002823b007ca28411b803e451a08cc6ab0005041e174800281fb0bac00140fb85ce000a07cc68f000503b6353800281cb007c22a40e1803e299a06fc01f178d036e00f87fa81b3007c07240d3803e2b4a063c01f159d030e00f8a6a817f007c45b40bd803e259a055c01f147d028e00f8b74813b007c3f6409b803e1faa04cc01f16e1021600f87d88107007c4b040758d5e000a035c617000501a6309800280c3007c3b64059803e282a026c0850005006635a8002802f007c00b801916ea007c92c8ad307e6000a00bc01f002e01645b88b75009a570c55540598006007c0e480590a8601841ae8003003e0bacb3b8ace80c3007c00189b50391016600f8bc701b226d4569404d803e2dc45ba87b500730ddc0774017802e007c25b801903be2a045694019ac4e000a00bc00305d60214817401386e2403a003c01f002e1db2001c04d0026001c00c9109102e203c29e80030dc601a406280072a5e006600f8013009a01a400bc7ef028a4e243f64013800e013400186e323e2007c02680070a7a000c37180692206205c407801327561fb2009c0070aea00640269103102e491c0098069002e00e44da867902925c8c9b1822f0eea019c25a81c7017a016201cc0070aea0b3c0098017007201a400186f10dde0074026910310264bac29e87d508820464a0d926f000219e41bb93810036032427a9341038d00e603480130032013400382cf0afa143437e93c70cf21dd400f801d003201340039103102e491c29e816b045e4d8409281c700ce020427a4017800e15d402681a100061b8c56b91b08027007c00380030dc601a407295f70f25001e03480170cba001c01c806700d2005c00186e3009a015c38e89b50ba1001e00f806b000e01a400b87d9009a197437b942b0f2a0184009406b80d2005c02b400780d6007c00b80190676001a035c1a1017e004a003c04d02ca001a030c393003e006c01c81c700d613d201cc069002e015c026865d0a86000c37193ab10a6483c00992ab06ee020a009c01700d2114c02640038136047439187110e4a0e1c01c80750006063c07080608007007c04d811d0e4a000c069806101320dac00981268133007c04d811d0e4a000c069801900c2030c026816500d619b404c81f9002a071c09f83571d0e40fc184906a80c301340b280ab0031000e08e83870e461c4401c80750136007402681650032000425285eb06ae018403881ff0005018604d804d02ca007408e83870e461c4401c807506ae030c18e821b000217049958019017a0184037800303ba026491793650365018600f8069002e1dd441287fd106220bc3de82ef0dee3cb40de86930d221ecc37388288073007c04d811d15d21c9400e8069009a005c00c809d000200e425280c703860184033806f02b6209429781c70b1a13cc24f83e480c304749958ae9013602743928039094a031c00e80010e4615842b3804d02ca036c0ee922f0366005c0268165081602740348019024a050c0308701014617444af882481b7070c0ad858d069e000a063c01f002e01340b28019067606bc07a81cf030500e60268165003200e407080ab80e207fc882409b803e047439187130e22007400b8019070e11d405580c7081e046404d84a502aa0cec0e140c7803e007410c85eb00d65782055c01d023a0e1c06187230e2201340b280ab00ea08641a9891c815704749958017009a059400c827d003e007404e8001023a0e1c23a82351e0a48bc252824515d2005c02681650032031c06d81e501ea0cec1a980aa81b7007c092801d013a000400b8069009a059400c81af06760efc03380a308dd031e08e92048187047499587230e22) (q (ReplayFast.packedGroup 6 0xe003801f03e60154038806f00ce0b3c2a2857900b659a43ba805f005a06ac02c83c504a6046c2438723129e19541e880031112181c8f587e5108e119c08080188007000c3ea402d800e01540338545003e07cc038806f00b659a43ba82cf003a15e40b2802c80b7007c0f9805500e201bc03381df059e151400e857902ca1ddc02d802d89ea010c016808106a5016e02a80670a8a007c0f9807100de077c3bb805f0e9a1bdc1678579024a06ac02c83c504a6046c2438723129e19541e8805b0c0e02643db80038006039407c80af0c69016e00385431d7a04c43f4810108cd016609a813d066e028c0e2833f0045015600f81df0a8a016488280b500aa48ba02cc01f03be00740f9803500b60156abb86e3024a05bc3a681670a861d3c42f80c4803f001c00f805524f206c40da8061033204942698577031e01dc3a687d500b2509c8f587f880ef001c00f805524f201842bb84d3036206640c781b5024a4f8c3db8059027601c421184b680d7001c3a681690fa901863c993e30dd5016625384b280ab001c00f817f000e059400f840b292e205489e857524f206c40da814d27ca049437194430dd5007e00f8059059e524400e81b12b4a59140da856307aa141c02a854522f2529401a805b00c207340f081110a8a00740ca82810681018616781b5027a06c40d18445003e044202ac04d1e32106c0e480f3035d007e0038059059e524403380b524f206d40928507003e015c2ba816c803f05942bf91792abe015437186f525921d3400f817501f2129c3db4059859e52440da850700b201f40c14059a9220b3c0da81f70a0d005ea4881b5090a01ec0fb4007800e075400b805900c202148818813241e01ac98e809a80d7005c02c8061010a001c0d0843726fe036c06481c2800f005c0038059802e051c02c80d9242a067a02cc017028e02148868815227a067c00b8147010a55bc09290930139005e00b841700d6016454080770106038406f80170152449406c4077828e030c0a380bf0dee005c0f9883701920014088405980b22a04035c86701a5016600b805901b201ac2bf81a880b3573c02c80d3002e07acb24406b859e02a2002c1f30009018e4da931d0cf1017603b90ae80b748bcaaf81db038d01460ed8035037d013e0f981b4809707040dd83131f163e3c0768f8c8083175c017c5f5034900ae01581131bde0074817802f00823e1c024d0b5062a0c4c18390ef1d3e34b482f40419a6606147f480a7051a1d7c3ad8743233608b4a888fbd059643b201bc18d06d500be015811304e20b14099402b805600bc84782ab087e1c92017c02f0056423c7ae83568063000415985e30f0100be015908f04d209bc159800121cd00ae08782cf000b01440c14001803a00c42e4800104aa00143a38119005e00ac6eb8dd1006a373c10087892376167c15f8d8c805f007401885c900020954002874702321c6c6f78df7006a379c15f8037009e363a015c01d006217240008255000a1d1c0178ded006a00aa017c315006100ae00e80310b92000412a80050e8e0c4c1838d5b1b9236ec6f2812104023bb43c58ddf0f5a0e641764005800a01040f3808900fa043c1068372800b00740208035000200c412a81190092016c002802b081a2d2c3c491bb057e1f3470a402b8082001400e8049006a181c16f871b0062321c18a8c8e800b007400081190062095402080350092016c2e482bf0056318c63f802f07be0014125402b8b922d2c015878f0eae02ac03c804b1a7d016e3038c8d1c7639146a580630ba501260c28607018d0106000803104aa172408c801d0092016c462802f0f1e1d5c02080ab00ba34ba020c0010232010402e90da8083000401881190c0e02b4020805d02a60c4c74e405b80ba37aa024c031030a01ac7188e430e360c547204031809202d40008119003a061402d8f831b063dec15f8f2b012600c47084093830a016c024806b82120b8202dc049000204640c2810f1d76012408780b5030a3adc15f8049021e000400e818500b63aa40188d5c80b70614024810f021637f2024c001023200740c286070092016c01a84a100d60afc08881f303ae11fc049840d18fa319c4a88cb481273ca46c089511c1d01ae08682cb0429016e0008119030a016a024c00102320614024805b80ba3e0a024c001003a0614303803500d6012415f8cc900b631f465f8c67196a00c601889a323ad016e30388b900b634f47058da11c1d016e4aa87510ea646ec3ae91d70991012608c8f7d198a384c6c4803104b20fba000c01d030a181c0008f43006a3d040248cb7081a0a7c059805b00d704340c282bd0429016e00e80351e8232dc7a5871b1e9235ec6098c151c1a0444482875f2316111c72b8f750e2e3d2a024c001030a3d0c0878eac800300046d6804918d6043c6b14049803a00046d680351b56103412b87a9009235040868d6280030074303806b00b60a2402e800080b701ac2e48185003a181c01a809300b6172430385d307be2074a7b8313060e0c546498cdf19da0484114405b803a01ac01a80a501ba016c70e810d1dad03760c2860704ae207415e8c8080b702940028607003a01ac01a80dd081a016c0868c9e81bb00740c287a91902031e086815c81270c6467181d1201a018c1ef406b803a00bc0358005014a092c049810b01b9) (ReplayFast.packedGroup 6 0x4e494894c10dde010c0fe81730756003c42440018002000c07e80128003000c1678001011a105c015809701c6025403f808b02121204218812508a2141c026902f128203ec3718a8f109a2a32000c0e300020aac01d80010556010c1678027220e00f42404001804600bc8738001211e0acc0188043006d00be016804c804700fc0178023220e039c24c402380820b3c20b80e7022601f4032826d04de02241598055211e1c5c0114041807e039c024403f8bae1774155402d83e60452015c1b700560aac01682b30002012c02a803f032e017201fc00300560aac01682b30002012c0db805500821c5c32a82cf01ce044c033808900fa1204011868900ea211c42791730fc241cc8fb40238af600fc8b1849b0a4e008c09083fd0571010600182ab216a439c06789410082104424c405580060aac32a86e30e3607b485a80cf211e0c8c2ec404b800600b4046804d06e242d2015c043005a00ac883803d1ca2255c167857b05b200ec0684049849e0cc2015c4b7004e178c015908f0e6e1e0401b403f8a3624fa015c02d03e60132013c02b0006001c01382710732012411e8737058607a2016c00301fa00b401f80430055012600390c7219611846ee402b805636b201fc003000e00b407e8185008630dc8108dad1f8e0ee405b80b908be116c102803f1cea441c1bd819d009220141b480c901961dfc21891f7078e052c0974049800606749cc96a0807f00b4024803f030a082402581210889012e00180fd1f8e403c1af8ff08093000c07e8043201e12dc0db811f02f6073c817871b205a557c18596091fe100b6155800301fa3d0c807902f0e3602f2013c02d004d00e61b88002805b001c6e88461214d00ae00395b9205100860da82cf090a02440fb400d83b601ca001c0070056000c0ec800d10ee0e540a3801d005a433401a94c1004215dc04f913100ad00b6001814700990036003800302ae0b3c00683cf0056051c0ec809f009a015c37b92fd0a764fe42ba801f24de1edc40983770af60fdc90787270d1248ac0168701047e3ad426e95c8805b00741f080d7043a1c94a0185e7026e012a006c02b0006051c0ec809f00ae1bdc0934003800600ac01681df001900b600380030ece15d400f93e512361f3c37289b50ec900ae001802b005a1e6401c87670f0a443437288130342483c99a8862807307540158003001900b6001802b005a1d9c01c800c805b00b40da8135027a000c01588010f0a007c37287cf02be2cd4078402d800600ac3b2802d0073000c01581b5026a04f440094910d2d00b60158003253e1b92015c80b004200b48868813241e0b3c00f8785003a00ac3db874d25f21a240d8856d026e06d2015c021005a4434409920f003e00aa016c147005a4edc02b402d828e20242e881ad253e1cfa015c1a10daa4cd407a81f08043051c3ca8785003e1baca9887d2803f001c2ba8441025100362bf81708007001c00684170006007c010802d010e14f4a4b881302f21edc14f804d005500b60068003082e1e1402b4021804200b40068003082e027c0a08056805b001c006841700061baca978794804304b400383c7001a105c00194270aba1fe48f5873e801b001c001802d00e2003401083c703b64414081804d21b90086003800d004200b42a0800302ca007c0e781a10f2a525c40992eb086e048c3e9400d800600b40ed8049001a00e407c87ab02821f52006c00302ca007c0e78021005a076c1c99381058a013400640498006059400f81cf136a008201cc04d21d900860038003005a076c038854102ca007c06681cf00aa00e40248575292e127c40b87dd24be03d402c86890316126c28a852705220084434879680b3001c0168541009215d424f94971026483c97c867880ab001c00180f9037a05842e84039800e000c3d587af0aea127a016c007005a00e402a857500b2246c1f24059800e01542ba803911ca062433c4055807201260018452807300b40018165003e073c0d09381086e032401c88250f56041c03781770ed500e60c081c30f7900b60038003009a00b40b2801f039e0684024803900aa21bc3f98059039203543d5902f01fe058a02cc00302ca007c0e7802d009a03d41d34055a63a05442e884370f5500e60038575007244c2024c0070006059400f81cf034219742ba853d292e127c409867902f210dc3ea4011802200d40ad402d80ce000c0b2801f039e00b402480ef06ee01540018165003e073c02c92ab00c501664368871248e48b488185d1269a197202ac1c9009a122c72140498006059400f81cf039603ba016c01d011e000c0b2801f039e06849c08437072603a402681c9216a38d402481b9097a3e1a001c007003e077c001806100aa001c016801f03be000c030857709a607cc0b2966900d601643ba810700de44140ff83f70712066c8a0810480b3001c00f81f303be000c030966900d600b402c87d701320fdc02d804304da0cda02dc007003e077c0018061025a59a40f9802d00b201ac04c821f00b6019c0b7405b87ee1f5c0f99105066e047488385730706125202cc64d000d00b6003801f03be000c030802d00ab4c2c3a6402d800e007c0ef800300c215dc0f99669028a01ac25383c7025a0b6a001c01d003e07cc0ef8545059e0154033806f00e2000c2c88035185e101c06b83bf0161))) (q (ReplayFast.packedGroup 4 0x76c000800b0012008456a800f15b6078c003400b8052051c167802d004a00e400581db0019002e005800101ee0642006c01d079e051c0128021059e00b401c8029006a0034028801115b6181c05d8045151e015c3e3880f2c5e2b8a005c00b090100a600e814700420b3c0168485006200bc01481c8805f000456a803900c100b60ec845c804b0b3c01281d90daa55bca488053090900960a380210062018c5714007807614cc01e80330082001c18b84e28043008401b803900560172011c03900b900860f5949100d500163c28005036e061c012802f00961dec8b987c500aa2c840108031004500860f594910041009600e804b036e2dfc012819d00b2064c02d8bcd005200b40f5806a805b00c403240058afe012c0a3806500620b3c0f9808d009e524401681250846001453981f70066141c53c406d894e0002035c02103050016167800480cf00c401c95be800701b4001406585ee000a003c0a1000d00ce019800680c75704001406182fa000a02fcbc1000501760ac800280b744d4003405998f6000a02bc149000501560a180028097045c0034049827e001a020d3f1000d00feab98002807b0f1c003403b8aee001a01bc575000d00c607e8002805f0dfc001402b86fa000a013c3a30005008e1d080028027076425b400f828e) (q (ReplayFast.packedGroup 3 0x11a000c0050006001c50a8001009a00ac004816b00d900260028003000e002450a4001805600140018007142a0004004ca0d003e0124508808d0062018a000c0050006001c50a86f7007e21b4437880f1096000450880372261000600080050006001c50a806d084601a429f80310e0a168400c400383aa030420b81a1000e06cc00d83770006105c01b80228007000c5214007800a051c0108007082e07ac4768016800f0074010814700620b3c012800b0012005400383cf038a0044303800d006a0724a6080eb15b600e4571962f10be1f2c013400d879e074c19b92910272010c89c83aa800f051c0ed8013028e) (ReplayFast.packedGroup 0 0x600140278125000200ac01c805e800b019c001c04d0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35637 : (runProg 6 (evenMask 217) (s35637,get4 s35637 0) p35637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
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
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h40 h63 h64 h70 h78 h87 h88 h90 h94 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R (R Z7647 u28 28) u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4921,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),(R Z6244 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),(R Z7057 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z175,Z3990,(R (R Z7747 u28 28) u64 64),Z175⟩,⟨(R u87 Z1072 87),Z5193,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2008,(R Z6736 u88 88),Z2008,Z2008⟩,⟨(R u126 Z2778 126),Z7246,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z365,Z4275,Z365,Z365⟩,⟨(R (R Z1302 u90 90) u93 93),Z5376,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2213 43),(R Z6843 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z605,Z4734,Z605,Z605⟩,⟨(R u63 Z1579 63),(R Z5702 u124 124),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z6939 u70 70),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3463,(R Z7475 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R (R Z7667 u40 40) u88 88),(R u65 Z32 65)⟩,⟨Z932,Z4946,Z932,Z932⟩,⟨Z1874,Z6332,Z1874,Z1874⟩,⟨Z2660,(R Z7113 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z192,(R Z4038 u124 124),(R Z7772 u94 94),Z192⟩,⟨Z1108,Z5217,Z1108,Z1108⟩,⟨Z2077,(R (R Z6769 u16 16) u28 28),Z2077,Z2077⟩,⟨(R u87 Z2832 87),(R Z7286 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4354,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1385 u28 28),(R Z5409 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2235 107),Z6860,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7392 u16 16),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4777,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5774,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6970 u64 64) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3517,Z7520,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R Z7693 u28 28),(R u65 Z70 65)⟩,⟨(R u87 Z981 87),Z4996,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u45 Z1892 45),(R (R Z6492 u64 64) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2700 49),(R Z7161 u40 40),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z270,Z4103,(R (R Z7793 u64 64) u94 94),Z270⟩,⟨(R u87 Z1188 87),Z5273,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2093,(R Z6787 u40 40),Z2093,Z2093⟩,⟨Z2874,(R (R Z7308 u16 16) u88 88),Z2874,Z2874⟩⟩,⟨⟨Z512,Z4558,Z512,Z512⟩,⟨Z1410,Z5475,Z1410,Z1410⟩,⟨(R u43 Z2251 43),(R (R Z6889 u70 70) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3321,(R Z7427 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z750 u47 47),Z4804,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5824,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R (R Z6993 u28 28) u70 70),Z2522,Z2522⟩,⟨Z3596,(R (R Z7568 u28 28) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R Z7726 u64 64),(R u65 Z128 65)⟩,⟨Z1018,(R Z5026 u124 124),Z1018,Z1018⟩,⟨Z1962,(R (R Z6672 u40 40) u64 64),Z1962,Z1962⟩,⟨Z2757,(R Z7196 u40 40),Z2757,Z2757⟩⟩,⟨⟨Z333,Z4218,(R Z7833 u40 40),Z333⟩,⟨Z1216,Z5303,Z1216,Z1216⟩,⟨Z2175,(R (R Z6819 u28 28) u88 88),Z2175,Z2175⟩,⟨Z2942,(R (R Z7341 u16 16) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),Z4630,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1474 29),Z5665,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R (R Z6919 u16 16) u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,(R Z7450 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z808,(R Z4865 u124 124),Z808,Z808⟩,⟨Z1778,(R Z5984 u88 88),Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3658,(R Z7601 u94 94),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R (R (R Z7651 u28 28) u64 64) u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4928,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1841,(R Z6264 u16 16),Z1841,Z1841⟩,⟨Z2633,(R (R Z7067 u16 16) u64 64),Z2633,Z2633⟩⟩,⟨⟨Z179,Z4010,(R (R Z7754 u28 28) u40 40),Z179⟩,⟨Z1096,Z5200,Z1096,Z1096⟩,⟨(R (R Z2021 u40 40) u47 47),Z6740,(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2787,(R Z7253 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z384,(R Z4304 u124 124),Z384,Z384⟩,⟨(R u26 Z1313 26),Z5382,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2222 43),(R (R Z6847 u28 28) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7371 u16 16) u40 40),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z610,Z4742,Z610,Z610⟩,⟨(R u63 (R u29 Z1588 29) 63),Z5756,(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6943 u70 70),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3488,Z7481,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R (R Z7674 u40 40) u88 88),(R u1 Z37 1)⟩,⟨(R Z957 u23 23),Z4954,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1878,(R Z6364 u28 28),Z1878,Z1878⟩,⟨Z2667,(R Z7129 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z206 1),Z4061,(R Z7778 u94 94),(R u1 Z206 1)⟩,⟨Z1112,Z5249,Z1112,Z1112⟩,⟨Z2081,(R (R Z6773 u16 16) u40 40),Z2081,Z2081⟩,⟨Z2844,(R Z7293 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u26 Z473 26),Z4474,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1390,Z5447,Z1390,Z1390⟩,⟨(R u107 Z2239 107),(R Z6868 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7404,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4781 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1661,(R Z5780 u124 124),Z1661,Z1661⟩,⟨(R u113 Z2509 113),(R (R Z6974 u70 70) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3525,(R Z7526 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3828,(R Z7697 u94 94),(R u1 Z89 1)⟩,⟨Z992,Z5012,Z992,Z992⟩,⟨(R u109 Z1918 109),(R Z6540 u28 28),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R Z7173 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4189,(R Z7802 u64 64),Z300⟩,⟨(R u87 Z1192 87),Z5281,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2097,(R Z6794 u88 88),Z2097,Z2097⟩,⟨Z2883,(R (R Z7323 u16 16) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u43 Z522 43),Z4568,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1445,Z5483,Z1445,Z1445⟩,⟨(R u107 Z2272 107),(R (R Z6895 u40 40) u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,(R Z7432 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z755,Z4809,Z755,Z755⟩,⟨Z1743,(R Z5832 u124 124),Z1743,Z1743⟩,⟨(R u49 Z2526 49),(R (R Z6999 u28 28) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3618,(R Z7573 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z146,Z3881,(R (R Z7734 u28 28) u94 94),Z146⟩,⟨Z1029,Z5032,Z1029,Z1029⟩,⟨(R Z1967 u40 40),(R Z6718 u70 70),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u126 Z2762 126),(R Z7215 u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u87 Z340 87),Z4230,(R Z7837 u40 40),(R u87 Z340 87)⟩,⟨Z1220,Z5317,Z1220,Z1220⟩,⟨Z2179,(R Z6824 u88 88),Z2179,Z2179⟩,⟨Z2960,(R Z7345 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z587 u16 16),(R Z4640 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5669 u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R (R Z6924 u16 16) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3388,(R (R Z7455 u40 40) u94 94),Z3388,Z3388⟩⟩,⟨⟨Z813,Z4877,Z813,Z813⟩,⟨Z1782,(R Z6006 u40 40),Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R (R Z7023 u40 40) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3674,(R (R Z7622 u40 40) u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7655 u88 88) u94 94),(R u65 Z23 65)⟩,⟨Z883,Z4932,Z883,Z883⟩,⟨(R Z1859 u40 40),Z6296,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2643,(R Z7076 u40 40),Z2643,Z2643⟩⟩,⟨⟨Z184,Z4016,(R Z7759 u28 28),Z184⟩,⟨Z1100,Z5204,Z1100,Z1100⟩,⟨Z2032,(R Z6747 u64 64),Z2032,Z2032⟩,⟨(R u63 Z2801 63),(R (R Z7259 u40 40) u94 94),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4331,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1317 26),Z5390,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2226 107),(R Z6851 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7379 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z614,Z4747,Z614,Z614⟩,⟨(R u87 Z1606 87),Z5762,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2481,(R (R Z6959 u70 70) u88 88),Z2481,Z2481⟩,⟨Z3496,(R Z7488 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R Z7678 u88 88),(R u1 Z42 1)⟩,⟨(R u87 Z967 87),Z4959,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1882,(R (R Z6456 u28 28) u88 88),Z1882,Z1882⟩,⟨(R Z2676 u124 124),(R (R Z7139 u40 40) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z4082,(R (R Z7783 u40 40) u94 94),(R u65 Z237 65)⟩,⟨Z1128,Z5253,Z1128,Z1128⟩,⟨Z2085,(R Z6777 u16 16),Z2085,Z2085⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7297 u16 16) u28 28),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z486 78),Z4492,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1394,Z5464,Z1394,Z1394⟩,⟨(R u43 Z2243 43),(R Z6872 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3304 126),(R Z7411 u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4791,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R Z1674 u94 94),(R Z5799 u124 124),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2513 113),(R (R Z6978 u70 70) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3550,(R Z7534 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R Z7703 u94 94),(R u1 Z104 1)⟩,⟨Z999,Z5016,Z999,Z999⟩,⟨(R u109 Z1931 109),(R Z6552 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R Z7180 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z315,Z4194,(R Z7811 u64 64),Z315⟩,⟨(R (R u87 Z1196 87) u88 88),Z5288,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2101,Z6801,Z2101,Z2101⟩,⟨(R Z2891 u88 88),(R (R (R Z7333 u16 16) u28 28) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u107 Z542 107),Z4576,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5491 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),(R (R Z6905 u70 70) u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3351,Z7436,Z3351,Z3351⟩⟩,⟨⟨Z773,Z4844,Z773,Z773⟩,⟨Z1768,Z5853,Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R (R (R Z7003 u40 40) u70 70) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R Z7578 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z159,Z3885,(R (R Z7738 u28 28) u94 94),Z159⟩,⟨(R Z1036 u88 88),Z5038,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1975,(R Z6723 u70 70),Z1975,Z1975⟩,⟨Z2770,(R (R Z7229 u88 88) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z344,Z4238,(R Z7845 u64 64),Z344⟩,⟨(R Z1224 u23 23),(R Z5324 u124 124),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2201,(R Z6829 u28 28),Z2201,Z2201⟩,⟨(R u126 Z2989 126),(R (R Z7354 u16 16) u28 28),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4674,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 (R u26 Z1520 26) 29),Z5682,(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6929 u16 16) u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3432,(R (R Z7460 u64 64) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u78 Z817 78),Z4883,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u43 Z1801 43),(R Z6042 u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2579 49),(R Z7027 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3683,(R (R Z7637 u40 40) u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R (R (R Z7659 u64 64) u88 88) u94 94),(R u65 Z27 65)⟩,⟨Z922,Z4942,Z922,Z922⟩,⟨Z1864,(R Z6312 u28 28),Z1864,Z1864⟩,⟨Z2648,(R (R Z7109 u88 88) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z188,Z4031,(R (R Z7765 u28 28) u64 64),Z188⟩,⟨Z1104,Z5213,Z1104,Z1104⟩,⟨Z2046,(R Z6764 u16 16),Z2046,Z2046⟩,⟨(R u87 Z2817 87),(R (R Z7264 u64 64) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4340,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u26 Z1327 26),(R Z5394 u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2230 107),Z6856,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3189 126),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z618,Z4772,Z618,Z618⟩,⟨Z1627,Z5768,Z1627,Z1627⟩,⟨(R Z2485 u110 110),(R Z6964 u70 70),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3505,(R Z7507 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R (R Z7687 u64 64) u88 88),(R u65 Z63 65)⟩,⟨Z971,(R Z4963 u124 124),Z971,Z971⟩,⟨Z1887,(R Z6474 u88 88),Z1887,Z1887⟩,⟨(R Z2680 u124 124),(R Z7151 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z260,Z4092,(R Z7788 u94 94),Z260⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z5269,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2089,(R Z6783 u28 28),Z2089,Z2089⟩,⟨Z2868,(R (R Z7301 u16 16) u40 40),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z498 78),Z4553,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1403,Z5468,Z1403,Z1403⟩,⟨(R u43 Z2247 43),(R Z6880 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7423 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4795,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5808 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6984 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R Z7546 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,Z7709,(R u65 Z118 65)⟩,⟨Z1008,Z5022,Z1008,Z1008⟩,⟨Z1949,(R (R Z6598 u64 64) u94 94),Z1949,Z1949⟩,⟨Z2746,Z7191,Z2746,Z2746⟩⟩,⟨⟨Z328,Z4207,(R Z7817 u64 64),Z328⟩,⟨Z1212,(R Z5295 u124 124),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),(R (R (R Z7337 u16 16) u40 40) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4604,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1467 29),(R Z5500 u124 124),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2308 45),(R (R Z6911 u40 40) u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3359,(R (R Z7444 u28 28) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z804 78),Z4861,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1773,Z5970,Z1773,Z1773⟩,⟨(R u113 Z2550 113),(R (R Z7007 u70 70) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3652,(R Z7595 u28 28),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z164,Z3976,(R (R Z7742 u28 28) u40 40),Z164⟩,⟨(R Z1041 u88 88),(R Z5044 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z6730 u64 64) u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u126 Z2774 126),(R Z7238 u28 28),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z353,(R Z4243 u124 124),Z353,Z353⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5360 u124 124),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2205,(R (R Z6839 u28 28) u94 94),Z2205,Z2205⟩,⟨(R u43 Z3009 43),(R (R Z7359 u16 16) u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z599,Z4696,Z599,Z599⟩,⟨(R u29 Z1573 29),Z5694,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6933 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3437,(R Z7467 u64 64),Z3437,Z3437⟩⟩,⟨⟨Z821,Z4890,Z821,Z821⟩,⟨(R u107 Z1818 107),(R (R Z6056 u70 70) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3707,(R (R (R Z7643 u28 28) u88 88) u94 94),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R (R Z7648 u28 28) u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4922,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R (R Z6246 u16 16) u88 88),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R (R Z7058 u16 16) u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z176,Z3991,(R (R Z7748 u28 28) u40 40),Z176⟩,⟨Z1078,Z5196,Z1078,Z1078⟩,⟨(R (R Z2017 u40 40) u47 47),Z6737,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2779,(R Z7247 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4276,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1304 u90 90),Z5377,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),(R Z6844 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7366 u16 16) u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z606,Z4735,Z606,Z606⟩,⟨(R u63 Z1582 63),Z5753,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R Z6940 u40 40) u70 70),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3464,(R Z7476 u40 40),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R Z7669 u88 88),(R u65 Z34 65)⟩,⟨(R Z933 u90 90),Z4947,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1875,Z6336,Z1875,Z1875⟩,⟨Z2661,(R (R Z7117 u64 64) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z193,(R Z4039 u124 124),(R Z7774 u94 94),Z193⟩,⟨Z1109,Z5218,Z1109,Z1109⟩,⟨Z2078,(R (R Z6770 u16 16) u94 94),Z2078,Z2078⟩,⟨(R Z2834 u127 127),(R Z7289 u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1387,Z5444,Z1387,Z1387⟩,⟨(R u107 Z2236 107),(R Z6862 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7397 u16 16) u64 64),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4778,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5775,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6971 u70 70) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3519,(R (R Z7522 u28 28) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R Z7694 u28 28),(R u65 Z71 65)⟩,⟨Z986,Z4997,Z986,Z986⟩,⟨(R u45 Z1898 45),(R Z6500 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2705 u61 61),(R (R Z7162 u40 40) u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z271 u14 14),Z4104,(R (R Z7795 u64 64) u94 94),(R Z271 u14 14)⟩,⟨(R u87 Z1189 87),(R Z5274 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2094,Z6788,Z2094,Z2094⟩,⟨Z2877,(R (R Z7319 u16 16) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u43 Z516 43),Z4560,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1411,Z5477,Z1411,Z1411⟩,⟨(R u43 Z2252 43),(R Z6890 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3322,(R (R Z7428 u40 40) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z751,Z4805,Z751,Z751⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5825 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R (R (R Z6995 u28 28) u40 40) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,(R (R Z7569 u88 88) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R Z7731 u64 64),(R u65 Z130 65)⟩,⟨Z1019,Z5029,Z1019,Z1019⟩,⟨(R Z1964 u40 40),(R Z6713 u70 70),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2758 u62 62),Z7197,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u87 Z334 87),Z4220,(R Z7834 u40 40),(R u87 Z334 87)⟩,⟨Z1217,(R Z5304 u124 124),Z1217,Z1217⟩,⟨Z2176,(R (R Z6820 u88 88) u94 94),Z2176,Z2176⟩,⟨Z2946,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z559,Z4632,Z559,Z559⟩,⟨(R u29 Z1477 29),Z5666,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3380,(R Z7451 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z810,Z4868,Z810,Z810⟩,⟨Z1779,(R Z5989 u28 28),Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R Z7018 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3660,(R Z7603 u94 94),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R (R Z7652 u88 88) u94 94),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4929,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1847,(R (R Z6270 u16 16) u40 40),Z1847,Z1847⟩,⟨Z2636,Z7068,Z2636,Z2636⟩⟩,⟨⟨Z180,Z4011,(R (R Z7755 u28 28) u40 40),Z180⟩,⟨Z1097,Z5201,Z1097,Z1097⟩,⟨(R Z2022 u47 47),(R Z6742 u40 40),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u63 Z2789 63),(R Z7255 u28 28),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z386,Z4322,Z386,Z386⟩,⟨(R u26 Z1314 26),Z5385,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2223 43),(R Z6848 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3076 u28 28),(R Z7375 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z611,Z4743,Z611,Z611⟩,⟨(R u63 Z1591 63),Z5757,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2478,(R (R Z6945 u64 64) u70 70),Z2478,Z2478⟩,⟨Z3489,(R Z7482 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R (R Z7675 u40 40) u88 88),(R u1 Z38 1)⟩,⟨(R Z958 u23 23),Z4956,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1879,Z6384,Z1879,Z1879⟩,⟨Z2670,(R (R Z7131 u28 28) u40 40),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z231 65),Z4062,(R Z7779 u94 94),(R u65 Z231 65)⟩,⟨Z1113,Z5250,Z1113,Z1113⟩,⟨Z2082,(R Z6774 u16 16),Z2082,Z2082⟩,⟨Z2847,(R Z7294 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z474,Z4476,Z474,Z474⟩,⟨Z1391,Z5448,Z1391,Z1391⟩,⟨(R u107 Z2240 107),(R Z6869 u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7405 u40 40),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4784,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1670,(R Z5783 u124 124),Z1670,Z1670⟩,⟨(R u113 Z2510 113),(R (R Z6975 u70 70) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R Z7527 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R (R Z7699 u40 40) u94 94),(R u1 Z91 1)⟩,⟨Z993,Z5013,Z993,Z993⟩,⟨(R u109 Z1924 109),(R (R Z6545 u28 28) u40 40),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R Z7177 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z305,Z4190,(R Z7804 u40 40),Z305⟩,⟨(R u87 Z1193 87),(R Z5282 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2098,(R Z6796 u28 28),Z2098,Z2098⟩,⟨(R Z2888 u88 88),(R Z7324 u16 16),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u43 Z525 43),Z4570,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1447,Z5484,Z1447,Z1447⟩,⟨(R u107 Z2273 107),(R Z6898 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3335,(R (R Z7433 u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z758,(R Z4810 u124 124),Z758,Z758⟩,⟨Z1754,Z5838,Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3619,(R Z7574 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z150,Z3882,(R (R (R Z7735 u28 28) u40 40) u94 94),Z150⟩,⟨Z1030,(R Z5033 u124 124),Z1030,Z1030⟩,⟨(R Z1969 u40 40),(R (R Z6719 u70 70) u88 88),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2764,(R Z7217 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z341,Z4232,(R (R Z7839 u40 40) u64 64),Z341⟩,⟨Z1221,Z5318,Z1221,Z1221⟩,⟨Z2195,(R Z6825 u88 88),Z2195,Z2195⟩,⟨(R u26 Z2961 26),(R Z7351 u16 16),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4652,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R u29 Z1489 29) u61 61),Z5676,(R (R u29 Z1489 29) u61 61),(R (R u29 Z1489 29) u61 61)⟩,⟨(R u109 Z2325 109),(R (R (R Z6926 u16 16) u40 40) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3392,(R Z7456 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u78 Z814 78),Z4878,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1784,(R Z6008 u40 40),Z1784,Z1784⟩,⟨Z2574,(R (R Z7024 u40 40) u70 70),Z2574,Z2574⟩,⟨Z3675,(R (R Z7633 u28 28) u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R (R Z7656 u88 88) u94 94),(R u65 Z24 65)⟩,⟨(R u26 Z894 26),Z4933,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1861,(R Z6302 u88 88),Z1861,Z1861⟩,⟨Z2645,Z7079,Z2645,Z2645⟩⟩,⟨⟨Z185,Z4019,(R (R Z7762 u28 28) u64 64),Z185⟩,⟨Z1101,(R Z5205 u124 124),Z1101,Z1101⟩,⟨Z2038,(R Z6752 u88 88),Z2038,Z2038⟩,⟨(R u63 Z2804 63),(R Z7260 u94 94),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4332,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1324 26),Z5391,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2227 107),(R Z6852 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7382 u16 16) u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z615,(R Z4748 u124 124),Z615,Z615⟩,⟨(R u87 Z1615 87),Z5763,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2482 u110 110),(R Z6960 u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3498,(R (R Z7502 u28 28) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R (R Z7681 u64 64) u88 88),(R u1 Z43 1)⟩,⟨(R u87 Z968 87),Z4960,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1884,(R (R Z6458 u88 88) u94 94),Z1884,Z1884⟩,⟨Z2677,(R Z7141 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z239 65),Z4084,(R (R Z7784 u40 40) u94 94),(R u65 Z239 65)⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z5254,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2086,(R (R Z6778 u16 16) u64 64),Z2086,Z2086⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7298 u16 16) u94 94),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z489,Z4494,Z489,Z489⟩,⟨Z1395,Z5465,Z1395,Z1395⟩,⟨(R u43 Z2244 43),(R (R Z6873 u40 40) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3305 126),(R Z7413 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4792,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5802,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2514 113),(R (R Z6980 u70 70) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3551,(R Z7535 u94 94),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R (R Z7704 u64 64) u94 94),(R u65 Z115 65)⟩,⟨Z1001,Z5017,Z1001,Z1001⟩,⟨(R u109 Z1936 109),(R Z6588 u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),(R (R Z7182 u16 16) u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4196,Z7813,(R Z321 u23 23)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5289 u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6805 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2892 u88 88),(R (R (R Z7334 u16 16) u88 88) u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4580 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5494,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z6907 u28 28) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R Z7438 u40 40),Z3352,Z3352⟩⟩,⟨⟨Z774,(R Z4846 u124 124),Z774,Z774⟩,⟨Z1770,(R Z5854 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R (R Z7004 u70 70) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R Z7587 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z160,Z3886,(R (R Z7739 u28 28) u94 94),Z160⟩,⟨(R Z1037 u88 88),(R Z5039 u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1981,(R Z6724 u70 70),Z1981,Z1981⟩,⟨(R u126 Z2771 126),(R Z7230 u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u87 Z345 87),Z4240,(R Z7847 u64 64),(R u87 Z345 87)⟩,⟨(R Z1226 u23 23),Z5353,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R Z2202 u110 110),Z6831,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R (R Z7356 u16 16) u28 28) u40 40),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z592,Z4676,Z592,Z592⟩,⟨(R u29 Z1521 29),Z5683,(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R u45 Z2330 45),(R (R Z6930 u16 16) u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,Z7463,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z818 78),Z4885,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u43 Z1802 43),(R Z6044 u70 70),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2588 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3684,(R Z7638 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7663 u88 88),(R u65 Z28 65)⟩,⟨Z928,Z4943,Z928,Z928⟩,⟨Z1866,(R Z6314 u94 94),Z1866,Z1866⟩,⟨Z2649,(R Z7110 u88 88),Z2649,Z2649⟩⟩,⟨⟨Z189,Z4032,(R (R Z7768 u28 28) u64 64),Z189⟩,⟨Z1105,Z5214,Z1105,Z1105⟩,⟨Z2047,(R Z6765 u16 16),Z2047,Z2047⟩,⟨Z2819,(R Z7271 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),Z4342,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,(R Z5400 u124 124),Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R Z6857 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3195 126),(R Z7388 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u45 Z631 45),Z4774,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5769,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2491 49),(R Z6966 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3506,(R Z7508 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R (R Z7688 u28 28) u94 94),(R u65 Z64 65)⟩,⟨Z972,Z4992,Z972,Z972⟩,⟨Z1888,(R Z6476 u88 88),Z1888,Z1888⟩,⟨(R u49 Z2682 49),Z7155,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z263,Z4096,(R (R Z7790 u64 64) u94 94),Z263⟩,⟨(R u87 Z1185 87),Z5270,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2090,(R Z6784 u94 94),Z2090,Z2090⟩,⟨Z2869,(R Z7304 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z500,Z4554,Z500,Z500⟩,⟨Z1404,Z5469,Z1404,Z1404⟩,⟨(R u43 Z2248 43),(R (R Z6885 u16 16) u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3317,(R (R Z7424 u28 28) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4796 u124 124),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5811 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6990 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,(R Z7551 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,Z7710,(R u65 Z125 65)⟩,⟨(R Z1010 u28 28),Z5023,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1950,(R (R Z6600 u64 64) u94 94),Z1950,Z1950⟩,⟨Z2750,(R Z7192 u28 28),Z2750,Z2750⟩⟩,⟨⟨(R u87 Z329 87),Z4208,(R Z7820 u40 40),(R u87 Z329 87)⟩,⟨Z1213,Z5298,Z1213,Z1213⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6812 u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2930 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4612 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1468 29),(R Z5503 u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2310 45),(R Z6915 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3372,(R (R Z7447 u28 28) u40 40),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z805 78),Z4862,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1774,Z5972,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3653,(R Z7598 u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z172,Z3983,(R Z7743 u28 28),Z172⟩,⟨Z1042,Z5047,Z1042,Z1042⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6732 u16 16),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u126 Z2775 126),(R Z7239 u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z354,(R Z4244 u124 124),Z354,Z354⟩,⟨(R u29 (R u26 Z1261 26) 29),Z5373,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R Z2206 u110 110),(R Z6840 u28 28),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7360 u16 16) u28 28),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z602,(R Z4698 u124 124),Z602,Z602⟩,⟨(R u29 Z1575 29),(R Z5695 u124 124),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6934 u70 70) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3439,(R Z7468 u40 40),Z3439,Z3439⟩⟩,⟨⟨Z822,(R Z4891 u124 124),Z822,Z822⟩,⟨(R u107 Z1819 107),(R (R Z6066 u70 70) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R Z7047 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3708,(R (R Z7644 u28 28) u88 88),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,(R (R Z7649 u28 28) u88 88),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4925,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R (R Z6260 u16 16) u94 94),Z1837,Z1837⟩,⟨Z2626,(R (R Z7059 u16 16) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z177,Z4003,(R Z7751 u28 28),Z177⟩,⟨(R Z1093 u93 93),Z5198,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R (R Z2018 u40 40) u47 47),(R Z6738 u28 28),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨(R u126 Z2780 126),(R (R Z7248 u28 28) u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4288,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5378,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2216 43),(R Z6845 u28 28),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3073 u64 64),(R (R Z7368 u16 16) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z607,Z4736,Z607,Z607⟩,⟨(R u29 Z1584 29),Z5754,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6941 u70 70),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3465,(R Z7477 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3769,(R (R Z7672 u64 64) u88 88),Z35⟩,⟨(R Z934 u90 90),Z4948,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1876,Z6344,Z1876,Z1876⟩,⟨Z2664,(R Z7127 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z195 1),(R Z4040 u124 124),(R (R Z7775 u64 64) u94 94),(R u1 Z195 1)⟩,⟨Z1110,(R Z5219 u124 124),Z1110,Z1110⟩,⟨Z2079,(R Z6771 u16 16),Z2079,Z2079⟩,⟨Z2840,(R Z7291 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z459,(R Z4358 u124 124),Z459,Z459⟩,⟨Z1388,Z5445,Z1388,Z1388⟩,⟨(R u107 Z2237 107),(R Z6863 u40 40),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7399 u88 88),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4779,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1657,(R Z5776 u124 124),Z1657,Z1657⟩,⟨(R u113 Z2507 113),(R (R (R Z6972 u28 28) u70 70) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3521,(R Z7523 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3820,(R Z7695 u28 28),(R Z87 u70 70)⟩,⟨Z989,Z4998,Z989,Z989⟩,⟨(R u45 Z1899 45),Z6528,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),Z7164,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4108,(R (R Z7796 u64 64) u94 94),(R Z272 u14 14)⟩,⟨(R u87 Z1190 87),Z5279,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2095,Z6790,Z2095,Z2095⟩,⟨Z2878,(R (R Z7320 u16 16) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z519 43),Z4564,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1412,(R Z5478 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2269 107),(R (R Z6892 u70 70) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3325,(R Z7429 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z752,Z4806,Z752,Z752⟩,⟨Z1731,Z5828,Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R (R Z6997 u28 28) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,(R Z7571 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3875,(R Z7732 u64 64),Z139⟩,⟨Z1024,Z5030,Z1024,Z1024⟩,⟨(R Z1965 u40 40),(R (R Z6715 u16 16) u70 70),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2759 u62 62),Z7200,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z335,Z4224,(R Z7835 u40 40),Z335⟩,⟨Z1218,(R Z5307 u124 124),Z1218,Z1218⟩,⟨Z2177,(R Z6821 u88 88),Z2177,Z2177⟩,⟨Z2949,(R (R Z7343 u16 16) u28 28),Z2949,Z2949⟩⟩,⟨⟨Z565,Z4636,Z565,Z565⟩,⟨(R u29 Z1478 29),Z5667,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z6922 u16 16) u28 28) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R (R Z7452 u28 28) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z811,Z4870,Z811,Z811⟩,⟨Z1780,(R Z5992 u28 28),Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R Z7020 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3671,(R (R Z7604 u64 64) u94 94),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R Z7653 u88 88) u94 94),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4930,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R (R Z6272 u16 16) u40 40),Z1853,Z1853⟩,⟨Z2639,(R Z7070 u88 88),Z2639,Z2639⟩⟩,⟨⟨Z181,Z4012,(R (R Z7757 u28 28) u40 40),Z181⟩,⟨Z1098,Z5202,Z1098,Z1098⟩,⟨Z2023,Z6745,Z2023,Z2023⟩,⟨Z2790,(R (R Z7256 u28 28) u64 64),Z2790,Z2790⟩⟩,⟨⟨Z388,Z4329,Z388,Z388⟩,⟨(R u26 Z1315 26),Z5386,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2224 43),(R Z6849 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7376 u16 16) u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z612,Z4745,Z612,Z612⟩,⟨(R u87 Z1603 87),(R Z5758 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2479,(R (R Z6950 u70 70) u94 94),Z2479,Z2479⟩,⟨Z3491,(R Z7485 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R (R Z7676 u40 40) u88 88),(R u1 Z39 1)⟩,⟨(R Z959 u23 23),Z4957,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1880,(R Z6404 u88 88),Z1880,Z1880⟩,⟨Z2673,(R Z7133 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),Z4063,(R (R Z7781 u64 64) u94 94),(R u65 Z232 65)⟩,⟨Z1114,Z5251,Z1114,Z1114⟩,⟨Z2083,(R Z6775 u16 16),Z2083,Z2083⟩,⟨Z2853,(R (R Z7295 u16 16) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u26 Z475 26),Z4484,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1392,Z5449,Z1392,Z1392⟩,⟨(R u107 Z2241 107),(R Z6870 u40 40),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7406,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4789,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5790,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2511 113),(R (R (R Z6976 u40 40) u70 70) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,(R Z7531 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R Z7700 u94 94),(R u1 Z92 1)⟩,⟨Z995,Z5014,Z995,Z995⟩,⟨(R u109 Z1925 109),(R (R Z6548 u28 28) u40 40),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R (R Z7178 u16 16) u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z307,Z4191,(R (R Z7807 u40 40) u64 64),Z307⟩,⟨(R u87 Z1194 87),Z5286,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2099,(R Z6797 u94 94),Z2099,Z2099⟩,⟨(R Z2889 u88 88),(R Z7328 u16 16),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u43 Z530 43),Z4572,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1456,(R Z5485 u124 124),Z1456,Z1456⟩,⟨(R u107 Z2275 107),(R (R Z6900 u64 64) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3337,(R Z7434 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z764,Z4839,Z764,Z764⟩,⟨Z1755,(R Z5844 u124 124),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R (R Z7001 u70 70) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,(R Z7576 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z152,Z3883,(R (R Z7736 u28 28) u94 94),Z152⟩,⟨Z1031,Z5036,Z1031,Z1031⟩,⟨Z1970,(R (R Z6721 u28 28) u70 70),Z1970,Z1970⟩,⟨(R u126 Z2768 126),(R Z7218 u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u87 Z342 87),Z4234,(R (R Z7841 u40 40) u64 64),(R u87 Z342 87)⟩,⟨(R Z1222 u23 23),Z5321,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2196,(R Z6827 u88 88),Z2196,Z2196⟩,⟨(R u26 Z2962 26),(R (R Z7352 u16 16) u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z589 u28 28),Z4656,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R u29 Z1490 29) u61 61),(R Z5677 u124 124),(R (R u29 Z1490 29) u61 61),(R (R u29 Z1490 29) u61 61)⟩,⟨(R u109 Z2326 109),(R (R Z6927 u16 16) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,(R Z7457 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z815 78),Z4879,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u43 Z1789 43),Z6010,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R (R Z7025 u40 40) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3680,(R (R Z7634 u88 88) u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R (R Z7657 u88 88) u94 94),(R u65 Z25 65)⟩,⟨Z906,(R Z4934 u124 124),Z906,Z906⟩,⟨(R Z1862 u40 40),(R Z6304 u88 88),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2646,Z7088,Z2646,Z2646⟩⟩,⟨⟨Z186,Z4020,(R Z7763 u28 28),Z186⟩,⟨Z1102,Z5210,Z1102,Z1102⟩,⟨Z2043,Z6756,Z2043,Z2043⟩,⟨(R Z2810 u23 23),(R Z7261 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4336,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1325 26),Z5392,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2228 107),(R Z6853 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3185 126),(R (R Z7383 u16 16) u40 40),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z616,Z4768,Z616,Z616⟩,⟨(R (R Z1621 u93 93) u127 127),Z5764,(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R Z2483 u110 110),(R (R Z6961 u28 28) u70 70),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3500,(R (R Z7503 u88 88) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R (R Z7684 u64 64) u88 88),(R u1 Z44 1)⟩,⟨(R u87 Z969 87),Z4961,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1885,(R (R Z6460 u88 88) u94 94),Z1885,Z1885⟩,⟨(R Z2678 u124 124),(R (R Z7144 u64 64) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z244 u70 70),Z4088,(R (R (R Z7786 u40 40) u64 64) u94 94),(R Z244 u70 70)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R Z5255 u124 124),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2087,Z6779,Z2087,Z2087⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7299 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4496,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1399,Z5466,Z1399,Z1399⟩,⟨(R u43 Z2245 43),Z6875,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3306 126),(R Z7414 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4793,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5803,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u113 Z2515 113),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R (R Z7538 u64 64) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,Z7707,(R u65 Z116 65)⟩,⟨Z1002,(R Z5018 u124 124),Z1002,Z1002⟩,⟨Z1939,(R Z6596 u94 94),Z1939,Z1939⟩,⟨Z2734,(R (R Z7187 u16 16) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z323 u23 23),Z4205,(R Z7814 u64 64),(R Z323 u23 23)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5293,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u49 Z2902 49),(R (R Z7335 u16 16) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4592,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5495,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z6908 u70 70) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3353,Z7442,Z3353,Z3353⟩⟩,⟨⟨Z775,Z4859,Z775,Z775⟩,⟨Z1771,(R Z5857 u124 124),Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R (R Z7005 u70 70) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,(R (R Z7588 u28 28) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z161,Z3934,(R (R (R Z7740 u28 28) u64 64) u94 94),Z161⟩,⟨(R Z1038 u88 88),Z5042,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1990 u110 110),(R (R Z6725 u40 40) u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2772,(R (R Z7232 u40 40) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z346 87),(R Z4241 u124 124),(R Z7848 u64 64),(R u87 Z346 87)⟩,⟨Z1227,Z5357,Z1227,Z1227⟩,⟨(R Z2203 u110 110),(R Z6833 u40 40),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2999,(R (R Z7357 u16 16) u28 28),Z2999,Z2999⟩⟩,⟨⟨Z594,Z4680,Z594,Z594⟩,⟨(R u29 (R u26 Z1524 26) 29),(R Z5684 u124 124),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,Z7464,Z3434,Z3434⟩⟩,⟨⟨(R u78 Z819 78),(R Z4886 u124 124),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1807,(R Z6052 u70 70),Z1807,Z1807⟩,⟨(R u113 Z2602 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3686,(R Z7641 u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7665 u88 88),(R u65 Z29 65)⟩,⟨(R Z930 u90 90),Z4944,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1867,(R Z6316 u94 94),Z1867,Z1867⟩,⟨Z2650,(R Z7111 u88 88),Z2650,Z2650⟩⟩,⟨⟨Z190,Z4035,(R Z7769 u94 94),Z190⟩,⟨Z1106,Z5215,Z1106,Z1106⟩,⟨Z2048,(R Z6766 u16 16),Z2048,Z2048⟩,⟨(R u87 Z2820 87),(R Z7280 u40 40),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4344,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1383 u28 28),Z5403,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2233 107),Z6858,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7389 u16 16),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4775,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5770,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6967 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3510,(R (R Z7511 u64 64) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R Z7689 u28 28),(R u65 Z65 65)⟩,⟨(R u87 Z979 87),Z4993,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1889,(R Z6480 u88 88),Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R Z7157 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z268 u14 14),Z4101,(R Z7791 u94 94),(R Z268 u14 14)⟩,⟨(R u87 Z1186 87),Z5271,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2091,Z6785,Z2091,Z2091⟩,⟨Z2871,(R Z7305 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z503 78),Z4555,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1407,(R Z5470 u124 124),Z1407,Z1407⟩,⟨(R u43 Z2249 43),(R Z6886 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3318,(R (R Z7425 u88 88) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4801,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5817,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3579,(R (R Z7556 u40 40) u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R Z7711 u64 64),(R u65 Z126 65)⟩,⟨(R Z1015 u28 28),Z5024,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1960,(R Z6626 u64 64),Z1960,Z1960⟩,⟨(R Z2755 u62 62),(R Z7193 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z331,Z4214,(R (R Z7822 u40 40) u64 64),Z331⟩,⟨Z1214,Z5299,Z1214,Z1214⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6817 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4626,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1469 29),Z5663,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z6917 u16 16) u70 70),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3373,(R Z7448 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z806 78),Z4863,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1775,Z5976,Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R (R Z7010 u40 40) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3654,(R (R Z7599 u40 40) u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z173,Z3984,(R Z7744 u28 28),Z173⟩,⟨(R Z1065 u23 23),(R Z5048 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R (R Z1995 u70 70) u110 110),Z6733,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2776,Z7240,Z2776,Z2776⟩⟩,⟨⟨Z356,Z4273,Z356,Z356⟩,⟨Z1296,Z5374,Z1296,Z1296⟩,⟨(R u43 Z2210 43),(R Z6841 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z603,(R Z4700 u124 124),Z603,Z603⟩,⟨(R u63 (R u29 Z1576 29) 63),Z5698,(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6936 u28 28) u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3460,Z7471,Z3460,Z3460⟩⟩,⟨⟨Z823,(R Z4895 u124 124),Z823,Z823⟩,⟨(R u107 Z1827 107),(R (R Z6068 u70 70) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R Z7053 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3712,(R (R Z7645 u28 28) u88 88),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R (R Z7650 u28 28) u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4927,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1840,(R Z6262 u16 16),Z1840,Z1840⟩,⟨Z2628,(R (R Z7062 u16 16) u40 40),Z2628,Z2628⟩⟩,⟨⟨Z178,Z4004,(R (R Z7753 u28 28) u64 64),Z178⟩,⟨Z1095,Z5199,Z1095,Z1095⟩,⟨(R (R Z2020 u40 40) u47 47),(R Z6739 u94 94),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2783,(R (R Z7251 u28 28) u40 40),Z2783,Z2783⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4296,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u26 Z1312 26),(R Z5379 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2218 43),(R Z6846 u28 28),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z7369 u16 16) u64 64) u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z608,Z4741,Z608,Z608⟩,⟨(R u63 (R u29 Z1585 29) 63),Z5755,(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z6942 u70 70),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3467,(R (R Z7478 u40 40) u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R (R Z7673 u40 40) u88 88),(R u1 Z36 1)⟩,⟨Z936,(R Z4949 u124 124),Z936,Z936⟩,⟨Z1877,(R Z6356 u88 88),Z1877,Z1877⟩,⟨Z2666,(R (R Z7128 u28 28) u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z200 1),Z4056,(R (R Z7776 u40 40) u94 94),(R u1 Z200 1)⟩,⟨Z1111,Z5248,Z1111,Z1111⟩,⟨Z2080,(R Z6772 u16 16),Z2080,Z2080⟩,⟨Z2841,(R Z7292 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u26 Z462 26),(R Z4360 u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1389,Z5446,Z1389,Z1389⟩,⟨(R u107 Z2238 107),Z6864,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7401 u28 28),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4780,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1658,Z5779,Z1658,Z1658⟩,⟨(R u113 Z2508 113),(R (R (R Z6973 u70 70) u88 88) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3524,(R Z7524 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R (R Z7696 u28 28) u64 64),Z88⟩,⟨Z990,(R Z4999 u124 124),Z990,Z990⟩,⟨(R u45 Z1904 45),(R Z6530 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2712 113),(R Z7166 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4112 u124 124),(R Z7797 u40 40),(R Z273 u14 14)⟩,⟨(R u87 Z1191 87),Z5280,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2096,(R Z6792 u64 64),Z2096,Z2096⟩,⟨Z2880,(R Z7321 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u43 Z521 43),Z4566,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1444,Z5481,Z1444,Z1444⟩,⟨(R u107 Z2270 107),(R Z6893 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3327,(R Z7430 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z753,Z4807,Z753,Z753⟩,⟨Z1742,(R Z5829 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R (R Z6998 u28 28) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3616,(R (R Z7572 u40 40) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R (R Z7733 u28 28) u94 94),Z141⟩,⟨Z1025,Z5031,Z1025,Z1025⟩,⟨(R Z1966 u40 40),(R Z6716 u70 70),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R Z2760 u62 62),(R Z7201 u64 64),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u87 Z336 87),Z4228,(R (R Z7836 u40 40) u64 64),(R u87 Z336 87)⟩,⟨Z1219,Z5315,Z1219,Z1219⟩,⟨Z2178,(R (R Z6823 u40 40) u88 88),Z2178,Z2178⟩,⟨(R u26 Z2950 26),(R (R Z7344 u16 16) u94 94),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4638 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 Z1480 29),Z5668,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3384,(R Z7453 u94 94),Z3384,Z3384⟩⟩,⟨⟨Z812,(R Z4873 u124 124),Z812,Z812⟩,⟨Z1781,Z5997,Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3672,(R Z7611 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R (R (R Z7654 u40 40) u88 88) u94 94),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4931,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1858 u40 40),(R (R Z6289 u16 16) u64 64),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2642,Z7075,Z2642,Z2642⟩⟩,⟨⟨Z183,Z4015,(R (R (R Z7758 u28 28) u40 40) u64 64),Z183⟩,⟨Z1099,Z5203,Z1099,Z1099⟩,⟨Z2026,Z6746,Z2026,Z2026⟩,⟨(R u63 Z2795 63),(R Z7257 u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z397,Z4330,Z397,Z397⟩,⟨(R u26 Z1316 26),(R Z5387 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z6850 u40 40) u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7377 u16 16) u40 40),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z613,Z4746,Z613,Z613⟩,⟨Z1604,Z5761,Z1604,Z1604⟩,⟨Z2480,(R (R Z6958 u64 64) u70 70),Z2480,Z2480⟩,⟨Z3495,(R Z7487 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R (R (R Z7677 u40 40) u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z960,Z4958,Z960,Z960⟩,⟨Z1881,(R Z6416 u94 94),Z1881,Z1881⟩,⟨(R Z2675 u124 124),(R Z7138 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4064,(R (R Z7782 u40 40) u94 94),(R u65 Z233 65)⟩,⟨Z1115,Z5252,Z1115,Z1115⟩,⟨Z2084,(R Z6776 u16 16),Z2084,Z2084⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7296 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z481 u14 14),Z4488,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1393,(R Z5451 u124 124),Z1393,Z1393⟩,⟨Z2242,(R Z6871 u40 40),Z2242,Z2242⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7410 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4790,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5792,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2512 113),(R (R Z6977 u70 70) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,(R Z7532 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R Z7701 u94 94),(R u1 Z100 1)⟩,⟨Z996,Z5015,Z996,Z996⟩,⟨(R u109 Z1930 109),(R Z6549 u28 28),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,Z4192,Z7810,Z309⟩,⟨(R (R u87 Z1195 87) u88 88),Z5287,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2100,(R Z6800 u40 40),Z2100,Z2100⟩,⟨(R Z2890 u88 88),(R (R Z7332 u16 16) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u43 Z531 43),Z4574,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1460 u90 90),Z5488,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2277 107),(R Z6904 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3339,(R Z7435 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z772,Z4843,Z772,Z772⟩,⟨Z1756,(R Z5847 u124 124),Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R (R Z7002 u70 70) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R (R Z7577 u64 64) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z158,Z3884,(R (R Z7737 u28 28) u94 94),Z158⟩,⟨Z1035,Z5037,Z1035,Z1035⟩,⟨Z1972,(R (R Z6722 u70 70) u94 94),Z1972,Z1972⟩,⟨(R u126 Z2769 126),(R (R Z7228 u28 28) u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u87 Z343 87),Z4236,(R (R Z7842 u40 40) u64 64),(R u87 Z343 87)⟩,⟨(R Z1223 u23 23),Z5322,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2197,(R (R Z6828 u64 64) u88 88),Z2197,Z2197⟩,⟨(R u126 Z2978 126),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4664 u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R u29 Z1492 29) u61 61),Z5681,(R (R u29 Z1492 29) u61 61),(R (R u29 Z1492 29) u61 61)⟩,⟨(R u109 Z2327 109),(R (R Z6928 u16 16) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3412,(R Z7459 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z816 78),(R Z4880 u124 124),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u43 Z1792 43),Z6012,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2578 49),(R (R (R Z7026 u40 40) u64 64) u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3682,(R Z7635 u88 88),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R (R Z7658 u88 88) u94 94),(R u65 Z26 65)⟩,⟨Z921,Z4937,Z921,Z921⟩,⟨(R Z1863 u40 40),Z6308,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2647,(R (R Z7108 u28 28) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z187,Z4023,(R Z7764 u28 28),Z187⟩,⟨Z1103,Z5212,Z1103,Z1103⟩,⟨Z2044,(R Z6758 u40 40),Z2044,Z2044⟩,⟨Z2816,(R Z7263 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R Z404 u88 88),Z4338,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1326 26),Z5393,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2229 107),(R (R Z6855 u64 64) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3186 126),(R (R Z7385 u16 16) u40 40),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z617,Z4769,Z617,Z617⟩,⟨Z1625,(R Z5765 u124 124),Z1625,Z1625⟩,⟨(R Z2484 u110 110),(R (R Z6962 u70 70) u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3501,(R (R Z7506 u40 40) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R (R Z7686 u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z970,Z4962,Z970,Z970⟩,⟨Z1886,(R (R Z6469 u40 40) u88 88),Z1886,Z1886⟩,⟨(R Z2679 u124 124),(R Z7146 u40 40),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z251,Z4090,(R Z7787 u94 94),Z251⟩,⟨(R (R Z1146 u70 70) u94 94),Z5268,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2088,(R Z6781 u88 88),Z2088,Z2088⟩,⟨Z2867,(R Z7300 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z496 78),(R Z4504 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1400,Z5467,Z1400,Z1400⟩,⟨(R u43 Z2246 43),(R Z6877 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3310,Z7419,Z3310,Z3310⟩⟩,⟨⟨Z724,Z4794,Z724,Z724⟩,⟨Z1678,(R Z5804 u124 124),Z1678,Z1678⟩,⟨(R u113 Z2516 113),(R (R Z6982 u28 28) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R Z7545 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,Z7708,(R u65 Z117 65)⟩,⟨Z1005,Z5021,Z1005,Z1005⟩,⟨Z1943,(R (R Z6597 u64 64) u94 94),Z1943,Z1943⟩,⟨Z2737,(R Z7190 u88 88),Z2737,Z2737⟩⟩,⟨⟨(R Z326 u23 23),Z4206,(R Z7816 u64 64),(R Z326 u23 23)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5294,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6808 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4600,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5496 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6909 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R Z7443 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z776,Z4860,Z776,Z776⟩,⟨Z1772,(R Z5863 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R (R Z7006 u70 70) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3649,(R Z7593 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z162,Z3975,(R Z7741 u28 28),Z162⟩,⟨(R Z1040 u88 88),Z5043,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6727 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2773,(R Z7233 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z348,(R Z4242 u124 124),(R Z7850 u64 64),Z348⟩,⟨Z1254,Z5358,Z1254,Z1254⟩,⟨(R Z2204 u110 110),(R Z6838 u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7358 u16 16) u28 28),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z597,(R Z4684 u124 124),Z597,Z597⟩,⟨Z1572,Z5693,Z1572,Z1572⟩,⟨(R u45 Z2334 45),(R Z6932 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3436,Z7466,Z3436,Z3436⟩⟩,⟨⟨Z820,Z4889,Z820,Z820⟩,⟨(R u107 Z1815 107),(R (R Z6054 u70 70) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3688,(R (R Z7642 u64 64) u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,(R (R Z7666 u64 64) u88 88),(R u65 Z30 65)⟩,⟨(R Z931 u90 90),Z4945,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1869,Z6330,Z1869,Z1869⟩,⟨Z2651,(R (R Z7112 u40 40) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z191,Z4036,(R Z7771 u94 94),Z191⟩,⟨Z1107,Z5216,Z1107,Z1107⟩,⟨Z2076,(R (R Z6767 u16 16) u88 88),Z2076,Z2076⟩,⟨(R u87 Z2823 87),(R (R Z7282 u40 40) u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1384 u28 28),Z5404,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2234 107),Z6859,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z7391 u16 16) u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4776,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5771 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R Z6969 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3512,Z7514,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R (R Z7691 u28 28) u40 40),(R u65 Z69 65)⟩,⟨(R u87 Z980 87),Z4994,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1890,(R (R Z6490 u64 64) u88 88),Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z7160 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z269 u14 14),Z4102,(R Z7792 u94 94),(R Z269 u14 14)⟩,⟨(R u87 Z1187 87),Z5272,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2092,Z6786,Z2092,Z2092⟩,⟨Z2872,(R (R Z7306 u16 16) u64 64),Z2872,Z2872⟩⟩,⟨⟨(R Z509 u90 90),Z4556,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1408,Z5473,Z1408,Z1408⟩,⟨(R u43 Z2250 43),(R Z6887 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3319,(R Z7426 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4803,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5823,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R (R (R Z6992 u28 28) u70 70) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R Z7567 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R (R Z7722 u40 40) u64 64),(R u65 Z127 65)⟩,⟨Z1017,Z5025,Z1017,Z1017⟩,⟨Z1961,(R Z6650 u64 64),Z1961,Z1961⟩,⟨(R Z2756 u62 62),Z7194,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u87 Z332 87),Z4216,(R Z7826 u64 64),(R u87 Z332 87)⟩,⟨Z1215,(R Z5300 u124 124),Z1215,Z1215⟩,⟨Z2155,(R Z6818 u88 88),Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4628,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1471 29),Z5664,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),(R (R Z6918 u16 16) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z7449 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z807 78),Z4864,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1777,(R Z5982 u88 88),Z1777,Z1777⟩,⟨(R u113 Z2553 113),(R Z7014 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3656,(R Z7600 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z174,Z3989,(R Z7746 u28 28),Z174⟩,⟨(R u87 Z1071 87),(R Z5051 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1996,Z6734,Z1996,Z1996⟩,⟨(R u126 Z2777 126),(R Z7242 u40 40),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z359,Z4274,Z359,Z359⟩,⟨(R (R Z1301 u90 90) u93 93),Z5375,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2212 43),(R (R Z6842 u28 28) u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),(R (R Z7362 u16 16) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z604,(R Z4712 u124 124),Z604,Z604⟩,⟨Z1578,(R Z5699 u124 124),Z1578,Z1578⟩,⟨Z2435,(R (R Z6937 u70 70) u94 94),Z2435,Z2435⟩,⟨Z3462,(R Z7474 u40 40),Z3462,Z3462⟩⟩,⟨⟨Z828,(R Z4898 u124 124),Z828,Z828⟩,⟨(R u107 Z1828 107),(R Z6169 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3715,(R (R (R Z7646 u28 28) u40 40) u88 88),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35637 ok35637)
