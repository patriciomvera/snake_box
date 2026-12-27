import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s13040 : Store4 := (node (node (node (node (node (lf 155653) (lf 12322785372643846045710) (lf 3449251) (lf 12214599734)) (node (lf 1315106069256880132) (lf 614427) (lf 3424599) (lf 1004403882979688484)) (node (lf 8929061901273685835922) (lf 136904835915977) (lf 107214597963806) (lf 130849266335752)) (node (lf 4362592315) (lf 2023543) (lf 1080977173353726030) (lf 4362592315))) (node (node (lf 4764803079) (lf 1745107) (lf 3178789) (lf 786496)) (node (lf 57727112241189) (lf 193520556802128) (lf 3211625) (lf 5570691120)) (node (lf 93696104730988573316399126) (lf 7315742763) (lf 92365419511843) (lf 882806687403638840)) (node (lf 1441187619047669808) (lf 141303956300009) (lf 786456) (lf 1441187619047669808))) (node (node (lf 46730922074131) (lf 974919) (lf 3309873) (lf 16107044960)) (node (lf 128104447402149) (lf 7852597349) (lf 3449251) (lf 14965932092)) (node (lf 66524816023577) (lf 7584211023) (lf 1597536) (lf 66524816023577)) (node (lf 1630279) (lf 16980599019) (lf 12214255646) (lf 1630279))) (node (node (lf 3959676955) (lf 6510288981) (lf 3277117) (lf 122608700391432)) (node (lf 62126769446953) (lf 1892455) (lf 107214597963811) (lf 140753462091886)) (node (lf 94905178124558541550600218) (lf 132507124990184) (lf 109964249595968) (lf 94905178124558541550600218)) (node (lf 99135754527527676485877768) (lf 210014640652350) (lf 11274813480) (lf 99135754527527676485877768)))) (node (node (node (lf 77978150488493595035746308) (lf 1071978770998051014) (lf 3178773) (lf 12482773050)) (node (lf 10846928731713944436742) (lf 2056415) (lf 3375457) (lf 140752454975524)) (node (lf 16443187365) (lf 136904835899593) (lf 113262784528414) (lf 5369102356)) (node (lf 34638576148511) (lf 974903) (lf 1117009268907638868) (lf 34638576148511))) (node (node (lf 11208417415) (lf 64327672045589) (lf 3309861) (lf 13422395464)) (node (lf 31338833174537) (lf 942181) (lf 3244397) (lf 130856849883184)) (node (lf 105015642841255) (lf 15906726059) (lf 13087719478) (lf 105015642841255)) (node (lf 1614019) (lf 9445854497302812360888) (lf 900819985864507416) (lf 1614019))) (node (node (lf 2080579607) (lf 1827033) (lf 3227955) (lf 837769590544482358)) (node (lf 127555698237604) (lf 7852564549) (lf 3219847) (lf 134155384815676)) (node (lf 12416639145) (lf 16175194319) (lf 16644595832) (lf 12416639145)) (node (lf 13490512007) (lf 2072701) (lf 622622) (lf 13490512007))) (node (node (lf 1288063580368977934) (lf 6510288969) (lf 3506497) (lf 127558314950664)) (node (lf 167133284139057) (lf 7449927719) (lf 107214597963800) (lf 90163174998024)) (node (lf 137451705688242) (lf 2007157) (lf 136352529055808) (lf 137451705688242)) (node (lf 127556839325892) (lf 17249042672) (lf 116559507521576) (lf 127556839325892)))) (node (node (node (lf 106663500726406) (lf 62127843434569) (lf 3473689) (lf 12483035194)) (node (lf 12282306727) (lf 6510321741) (lf 3490145) (lf 1044957720237375526)) (node (lf 16376070308) (lf 132506789159081) (lf 136352529055774) (lf 129749620490260)) (node (lf 12819325111) (lf 66528440393833) (lf 245784) (lf 12819325111))) (node (node (lf 40134926082057) (lf 102762974726248130400632852) (lf 3227943) (lf 13825065036)) (node (lf 57727649128485) (lf 106994141370981130044981282) (lf 3178869) (lf 122607895019576)) (node (lf 9076626847213796245654) (lf 1941613) (lf 1335360) (lf 9076626847213796245654)) (node (lf 46734412161093) (lf 9445854496202495295672) (lf 102259682131992) (lf 46734412161093))) (node (node (lf 3691241495) (lf 1827015) (lf 3506487) (lf 1135020364117164108)) (node (lf 15772115115) (lf 16443580645) (lf 3359103) (lf 1062972120357503038)) (node (lf 136351858475176) (lf 62129856913457) (lf 107214598045750) (lf 136351858475176)) (node (lf 57729796874311) (lf 141304224719085) (lf 16107044894) (lf 57729796874311))) (node (node (lf 417827) (lf 14564368585) (lf 3375433) (lf 14965768206)) (node (lf 11289920813158002606098) (lf 15638257831) (lf 13086752792) (lf 5369102344)) (node (lf 173727132655674) (lf 13724936103172250681444) (lf 109964249792584) (lf 173727132655674)) (node (lf 5302231115) (lf 3187075) (lf 138549740404776) (lf 5302231115)))) (node (node (node (lf 2483200005) (lf 62128917192781) (lf 3408159) (lf 13422362688)) (node (lf 15503646887) (lf 1827023) (lf 3195235) (lf 122607894986800)) (node (lf 34638441930791) (lf 9150634525732254580904) (lf 878304193193394216) (lf 828752496758816804)) (node (lf 35738356228145) (lf 13872496543863466164280) (lf 12482723864) (lf 35738356228145))) (node (node (lf 43432789794827) (lf 134154714497220) (lf 3244331) (lf 13825212494)) (node (lf 31339370061833) (lf 1925315) (lf 3342709) (lf 1071979319209607224)) (node (lf 31339772715033) (lf 1135039063399416036) (lf 13826023502) (lf 31339772715033)) (node (lf 97926681115941660810297348) (lf 1007731) (lf 138546787385368) (lf 97926681115941660810297348))) (node (node (lf 10330573028832560988180) (lf 1630359) (lf 3506491) (lf 14965669896)) (node (lf 16040583339) (lf 15906676901) (lf 3506559) (lf 1099000917779185732)) (node (lf 33539064487979) (lf 132507192107241) (lf 107214598307894) (lf 33539064487979)) (node (lf 57729796874249) (lf 140754468897004) (lf 100059853537310) (lf 57729796874249))) (node (node (lf 1466531) (lf 1007709) (lf 3359055) (lf 14965768212)) (node (lf 12550824083) (lf 108807751488355205487820840) (lf 107213658325022) (lf 104458973855752)) (node (lf 173731159212093) (lf 16980582645) (lf 131954482479180) (lf 173731159212093)) (node (lf 61028331806735) (lf 3260675) (lf 109963377180726) (lf 61028331806735))))) (node (node (node (node (lf 90119) (lf 122059683872966) (lf 3547567) (lf 131953610063926)) (node (lf 15369314469) (lf 1007643) (lf 3359067) (lf 122606552842276)) (node (lf 12416606373) (lf 136904835915945) (lf 13086752798) (lf 134148203872264)) (node (lf 35738356211743) (lf 991351) (lf 1117005970372755534) (lf 35738356211743))) (node (node (lf 2617368583) (lf 1990867) (lf 3195173) (lf 16107044928)) (node (lf 31339370061863) (lf 193520556769360) (lf 3228009) (lf 14965932080)) (node (lf 105015777091763) (lf 7449960491) (lf 107213658783784) (lf 1098979471933440056)) (node (lf 1597507) (lf 141303956185305) (lf 16643981336) (lf 1597507))) (node (node (lf 46730922074117) (lf 581655) (lf 3326257) (lf 16643981408)) (node (lf 128105521160359) (lf 7047258181) (lf 3473785) (lf 127558314950716)) (node (lf 66524279021593) (lf 7449960527) (lf 16107044931) (lf 66524279021593)) (node (lf 5302198343) (lf 16980598971) (lf 12482723870) (lf 5302198343))) (node (node (lf 1288046537603203086) (lf 5973385289) (lf 3326269) (lf 5570691080)) (node (lf 167130062790696) (lf 7449944167) (lf 107214866432035) (lf 140753864745076)) (node (lf 105015911276715) (lf 7852679219) (lf 13086851136) (lf 105015911276715)) (node (lf 128106595147973) (lf 141304224751857) (lf 109962437656616) (lf 128106595147973)))) (node (node (node (lf 1204359) (lf 44535523156041) (lf 3293461) (lf 109963645616186)) (node (lf 10847144912192706764834) (lf 2056395) (lf 3408225) (lf 122606686961702)) (node (lf 12349489316) (lf 136904835899561) (lf 116561319460894) (lf 101160438923284)) (node (lf 4228341815) (lf 16712130791) (lf 131954482479200) (lf 4228341815))) (node (node (lf 13356032135) (lf 64327135043605) (lf 3326245) (lf 113263120072776)) (node (lf 57727112241161) (lf 876647) (lf 3342701) (lf 134155384815664)) (node (lf 7010591510958326464662) (lf 16040943787) (lf 12483584058) (lf 7010591510958326464662)) (node (lf 1630403) (lf 9445854497302812229816) (lf 100060658843672) (lf 1630403))) (node (node (lf 3691192343) (lf 1777863) (lf 3359031) (lf 1135007169977778230)) (node (lf 1342104577679573002) (lf 7852564517) (lf 3375485) (lf 17181696060)) (node (lf 16711622839) (lf 1080995317913796814) (lf 16912449571) (lf 16711622839)) (node (lf 13893165191) (lf 68727329366077) (lf 13825064990) (lf 13893165191))) (node (node (lf 303139) (lf 8120967257) (lf 3522881) (lf 17181696008)) (node (lf 1369155863667154984) (lf 7986798631) (lf 102258473984024) (lf 90165322481672)) (node (lf 137451705688234) (lf 68727597867123) (lf 109964249628744) (lf 137451705688234)) (node (lf 127557845983430) (lf 17249009904) (lf 11275075624) (lf 127557845983430)))) (node (node (node (lf 1409359877) (lf 62128917192783) (lf 3490073) (lf 131953878499386)) (node (lf 11342766215) (lf 8389402717) (lf 3514795) (lf 140752454991910)) (node (lf 1499191) (lf 136904835670185) (lf 138551552344094) (lf 130849266335764)) (node (lf 12819316918) (lf 66528440393785) (lf 11274616856) (lf 12819316918))) (node (node (lf 9740205152082650513412) (lf 1098997070630109380) (lf 3309863) (lf 14227767372)) (node (lf 31338833158153) (lf 1990885) (lf 3195253) (lf 1004407182856798264)) (node (lf 1515577) (lf 13429788193594314408036) (lf 548928) (lf 1515577)) (node (lf 55530505183301) (lf 2056315) (lf 927843783054671896) (lf 55530505183301))) (node (node (lf 12282159251) (lf 2023647) (lf 3178809) (lf 138546787385420)) (node (lf 128655344099490) (lf 15638241445) (lf 3383707) (lf 1071979319612260414)) (node (lf 1531963) (lf 62129856716849) (lf 900827140072210486) (lf 1531963)) (node (lf 57729259986953) (lf 1153060609606975724) (lf 16643981342) (lf 57729259986953))) (node (node (lf 1351843) (lf 16711885013) (lf 3424585) (lf 122608297689102)) (node (lf 11289920815357025861650) (lf 1908841) (lf 13087014936) (lf 97861903990792)) (node (lf 1423205656265465914) (lf 13724936101522781798484) (lf 1117002671837872200) (lf 1423205656265465914)) (node (lf 59928820162629) (lf 3195139) (lf 837761893963087912) (lf 59928820162629)))) (node (node (node (lf 4630814725) (lf 62128917192777) (lf 3440927) (lf 622656)) (node (lf 8486322021408760414342) (lf 1585320401323098192) (lf 3309923) (lf 14965768240)) (node (lf 34638307680295) (lf 1925227) (lf 107213658521640) (lf 5369200688)) (node (lf 35738222010417) (lf 13872496543863466033208) (lf 524312) (lf 35738222010417))) (node (node (lf 43432789794823) (lf 974937) (lf 3178801) (lf 14227865684)) (node (lf 57728186064937) (lf 8929278100447367282850) (lf 3252619) (lf 140752455139384)) (node (lf 66524279136281) (lf 131957302051044) (lf 786467) (lf 66524279136281)) (node (lf 116561655931074) (lf 1007723) (lf 11274616862) (lf 116561655931074))) (node (node (lf 10330573028832560988168) (lf 2023575) (lf 3178813) (lf 122607894986760)) (node (lf 16040583335) (lf 16443547845) (lf 3539327) (lf 140752455237700)) (node (lf 33539064422427) (lf 141303419363565) (lf 107214866481210) (lf 33539064422427)) (node (lf 99135754527527676485877828) (lf 210014909153390) (lf 102258876825630) (lf 99135754527527676485877828))) (node (node (lf 1315073083908046852) (lf 761883) (lf 3457359) (lf 5570691092)) (node (lf 16308986035) (lf 108807456308923179341512744) (lf 1335326) (lf 107757508788232)) (node (lf 1564735) (lf 16712114405) (lf 136352529055820) (lf 1564735)) (node (lf 61028197556239) (lf 3293443) (lf 12214435894) (lf 61028197556239))))) (node (node (node (node (lf 155655) (lf 130856783569098) (lf 3211529) (lf 136351656640566)) (node (lf 125355601207458) (lf 12765696388744587329562) (lf 3391835) (lf 1004407181514620964)) (node (lf 16443187379) (lf 136905372803301) (lf 109964249595934) (lf 17180524552)) (node (lf 4362592311) (lf 8121147447) (lf 116561319559252) (lf 4362592311))) (node (node (lf 2617434119) (lf 1728659) (lf 3227941) (lf 16643981376)) (node (lf 26940786663433) (lf 843877) (lf 3342697) (lf 127558314950704)) (node (lf 101717107957927) (lf 7181262891) (lf 12214255651) (lf 140749837041720)) (node (lf 565315) (lf 141303956185273) (lf 16912449560) (lf 565315))) (node (node (lf 1243039678052057092) (lf 974871) (lf 3162419) (lf 16912449632)) (node (lf 128105521160357) (lf 7852630117) (lf 3506553) (lf 129757338239036)) (node (lf 11511056563710617518104) (lf 7449927759) (lf 16107724912) (lf 11511056563710617518104)) (node (lf 6912811079) (lf 16846315707) (lf 524318) (lf 6912811079))) (node (node (lf 1288063580369010710) (lf 8120901717) (lf 3350935) (lf 14160625672)) (node (lf 1369155863667154984) (lf 7047274567) (lf 13086474264) (lf 5368823816)) (node (lf 138001260109995) (lf 16577880243) (lf 116561319460928) (lf 138001260109995)) (node (lf 128107668906181) (lf 141304157634800) (lf 11274911784) (lf 128107668906181)))) (node (node (node (lf 1597575) (lf 53331750412365) (lf 3375385) (lf 113262180548666)) (node (lf 10847144904496058220550) (lf 137453853360330) (lf 3440993) (lf 1004403883113906214)) (node (lf 16376070322) (lf 136905372803273) (lf 13087014942) (lf 5369200660)) (node (lf 4228341791) (lf 16712130743) (lf 136352529055840) (lf 4228341791))) (node (node (lf 108862792450183) (lf 102762974726248130400632900) (lf 3162407) (lf 13422559304)) (node (lf 31339370061861) (lf 942183) (lf 3285391) (lf 17181696048)) (node (lf 9076653869361651925158) (lf 15772246187) (lf 13087752250) (lf 9076653869361651925158)) (node (lf 1663171) (lf 9187586568371679461560) (lf 954863182198259736) (lf 1663171))) (node (node (lf 2080563219) (lf 2023641) (lf 3408183) (lf 1135009369001033786)) (node (lf 1342130966965346338) (lf 6778560549) (lf 3391869) (lf 122608297836606)) (node (lf 136901614297257) (lf 1974385) (lf 16912449603) (lf 136901614297257)) (node (lf 1646665) (lf 14020088513050675216444) (lf 14227767326) (lf 1646665))) (node (node (lf 319523) (lf 6510288921) (lf 3547567) (lf 14965669902)) (node (lf 1466419) (lf 6912794663) (lf 102259078152216) (lf 91264834125832)) (node (lf 137451504287914) (lf 68727597867109) (lf 927851487487967304) (lf 137451504287914)) (node (lf 127557845983428) (lf 141304157634800) (lf 131952670539816) (lf 127557845983428)))) (node (node (node (lf 2483101701) (lf 53331750395977) (lf 3522841) (lf 136351925076026)) (node (lf 15503532199) (lf 6241820749) (lf 3539297) (lf 1004407181917274154)) (node (lf 34638441930803) (lf 9150666052579048063144) (lf 11275624488) (lf 134148203872276)) (node (lf 35738356260921) (lf 66528306077753) (lf 819747494782369816) (lf 35738356260921))) (node (node (lf 2885804043) (lf 118761551708356) (lf 3162411) (lf 786508)) (node (lf 57728185999397) (lf 1876163) (lf 3277173) (lf 122607895183416)) (node (lf 35737953558553) (lf 139104396091627) (lf 1597504) (lf 35737953558553)) (node (lf 55531042086981) (lf 1024123) (lf 954865381221548056) (lf 55531042086981))) (node (node (lf 12282159239) (lf 1826967) (lf 3359035) (lf 122606552645640)) (node (lf 12819194023) (lf 16443613413) (lf 3408255) (lf 140752455188542)) (node (lf 34638710399027) (lf 62129722695729) (lf 107214598144054) (lf 34638710399027)) (node (lf 57729796874309) (lf 140754468946164) (lf 16912449566) (lf 57729796874309))) (node (node (lf 1368227) (lf 16711885001) (lf 3457353) (lf 17181696014)) (node (lf 12550856883) (lf 66528037642313) (lf 131954482479128) (lf 101160438923272)) (node (lf 1423205656265465914) (lf 16980549875) (lf 113262784528460) (lf 1423205656265465914)) (node (lf 100344827939109294114947140) (lf 3219847) (lf 1134999473396383784) (lf 100344827939109294114947140)))) (node (node (node (lf 1006706695) (lf 696403) (lf 3490079) (lf 13825065024)) (node (lf 1384489) (lf 1585320401323098192) (lf 3342691) (lf 122608297689136)) (node (lf 93696104730989123407855638) (lf 7449976939) (lf 900827139132686376) (lf 107757508788272)) (node (lf 1441187619047702584) (lf 13872496543862660726840) (lf 622616) (lf 1441187619047702584))) (node (node (lf 3422724115) (lf 729111) (lf 3211569) (lf 136353669906516)) (node (lf 57727649128457) (lf 1876069) (lf 3375481) (lf 122608297689148)) (node (lf 35737953443865) (lf 138554371817700) (lf 1335392) (lf 35737953443865)) (node (lf 125357748953282) (lf 1007675) (lf 837761893560287262) (lf 125357748953282))) (node (node (lf 2080595987) (lf 9076798002143725928598) (lf 3195197) (lf 14965768200)) (node (lf 15973302438) (lf 16443547813) (lf 13086515230) (lf 17181696080)) (node (lf 67624059232299) (lf 141303419363561) (lf 900827140340645946) (lf 67624059232299)) (node (lf 99135164195684672269221896) (lf 210014909153342) (lf 100066832859176) (lf 99135164195684672269221896))) (node (node (lf 1315106069458231330) (lf 679963) (lf 3391829) (lf 1004393987374891044)) (node (lf 16308920467) (lf 136905372803303) (lf 1597470) (lf 127550328799240)) (node (lf 35738356244535) (lf 16712114389) (lf 138551552344140) (lf 35738356244535)) (node (lf 61028197523471) (lf 3318163) (lf 113261912113206) (lf 61028197523471))))) (node (node (node (node (lf 155659) (lf 130856783569094) (lf 3293449) (lf 138550679928886)) (node (lf 1368103) (lf 1827019) (lf 3318163) (lf 1044957720103157796)) (node (lf 16443138213) (lf 132506789388457) (lf 13086851102) (lf 91264834125844)) (node (lf 4362592287) (lf 974963) (lf 1080980471888609364) (lf 4362592287))) (node (node (lf 4765048839) (lf 1744981) (lf 3260709) (lf 16912449600)) (node (lf 57727649128487) (lf 876645) (lf 3178861) (lf 129757338239024)) (node (lf 105015777091751) (lf 16040960235) (lf 12214362166) (lf 140750239694910)) (node (lf 581699) (lf 136904835801273) (lf 837769590141796376) (lf 581699))) (node (node (lf 1237015) (lf 12618104419557378146326) (lf 3195187) (lf 138555109113976)) (node (lf 127555698237606) (lf 7315693605) (lf 3187075) (lf 130856849883196)) (node (lf 11511308769138242404392) (lf 16175194347) (lf 16644333688) (lf 11511308769138242404392)) (node (lf 13893181639) (lf 16846250171) (lf 13422362654) (lf 13893181639))) (node (node (lf 1288063580369010702) (lf 5973385241) (lf 3375425) (lf 14965932040)) (node (lf 167133284016168) (lf 7047274535) (lf 1597464) (lf 5368872968)) (node (lf 104466155454634) (lf 9224480056519836713138) (lf 13087014976) (lf 104466155454634)) (node (lf 1044953874296258756) (lf 17249042680) (lf 113260972589096) (lf 1044953874296258756)))) (node (node (node (lf 1597587) (lf 53331750412361) (lf 3424537) (lf 116560715481146)) (node (lf 88859811120682653817520134) (lf 6510321749) (lf 3473761) (lf 122606687060006)) (node (lf 16376021156) (lf 136905372803241) (lf 131954482479134) (lf 127550328799252)) (node (lf 4228309023) (lf 2039929) (lf 1135039060579942512) (lf 4228309023))) (node (node (lf 40133852209157) (lf 102762089264516544363790356) (lf 3211559) (lf 136352864600136)) (node (lf 26940786647049) (lf 942187) (lf 3482023) (lf 122607492366386)) (node (lf 9076653869361651925142) (lf 9224444023324234301610) (lf 524323) (lf 9076653869361651925142)) (node (lf 1613893) (lf 9445854497302006923448) (lf 900822184887795736) (lf 1613893))) (node (node (lf 2080563207) (lf 1777815) (lf 3424567) (lf 1135017065582264392)) (node (lf 1342130965958639626) (lf 15906709733) (lf 3416479) (lf 1044957721847988286)) (node (lf 16711622825) (lf 62129856946225) (lf 878304194132918326) (lf 16711622825)) (node (lf 40136939708425) (lf 14020088513050138345532) (lf 786462) (lf 40136939708425))) (node (node (lf 352291) (lf 8120901657) (lf 3293509) (lf 122607894986766)) (node (lf 11289920815357227327522) (lf 16040927463) (lf 107214866432024) (lf 93463857414152)) (node (lf 68723839311931) (lf 68727597867093) (lf 954873085252239432) (lf 68723839311931)) (node (lf 1663051) (lf 3162371) (lf 136350717116456) (lf 1663051)))) (node (node (node (lf 4630585349) (lf 62127843418185) (lf 3359007) (lf 138550948364346)) (node (lf 12282290311) (lf 8389369941) (lf 3162467) (lf 140752455024682)) (node (lf 31339772796967) (lf 8855486620552901755048) (lf 13087604776) (lf 17180524564)) (node (lf 35738356260913) (lf 13872496543863466164312) (lf 12214255640) (lf 35738356260913))) (node (node (lf 5033517067) (lf 134154915848402) (lf 3195179) (lf 16643981388)) (node (lf 57727112224777) (lf 1990891) (lf 3309941) (lf 1044957721445335096)) (node (lf 66524816023607) (lf 139104396091621) (lf 13423370312) (lf 66524816023607)) (node (lf 46734412128261) (lf 8389615675) (lf 116553870311448) (lf 46734412128261))) (node (node (lf 31337759285257) (lf 2023623) (lf 3391803) (lf 122606686879752)) (node (lf 16040419495) (lf 15906676933) (lf 3441023) (lf 116011630723140)) (node (lf 34638710399019) (lf 62129454063665) (lf 927848737836482614) (lf 34638710399019)) (node (lf 57729259970569) (lf 139105000128748) (lf 837769590141796382) (lf 57729259970569))) (node (node (lf 1400995) (lf 761939) (lf 3391821) (lf 14965669908)) (node (lf 12282388627) (lf 66527500509225) (lf 136352529055768) (lf 5369200648)) (node (lf 173731159187514) (lf 139104933028053) (lf 116561319460940) (lf 173731159187514)) (node (lf 12249052440094493458500) (lf 3252619) (lf 12214337590) (lf 12249052440094493458500)))) (node (node (node (lf 2617319431) (lf 679955) (lf 3522847) (lf 14227767360)) (node (lf 26940786663461) (lf 193520556802136) (lf 3178857) (lf 122608700391472)) (node (lf 93696104730989123407757334) (lf 7315742795) (lf 107213658619944) (lf 1153025970560024632)) (node (lf 1441187619047702576) (lf 13872496542763149099064) (lf 14227767320) (lf 1441187619047702576))) (node (node (lf 115460667523219) (lf 679959) (lf 3244337) (lf 138552693194836)) (node (lf 101716168335525) (lf 7315726437) (lf 3424633) (lf 122608700391484)) (node (lf 66524816023593) (lf 1957999) (lf 786499) (lf 66524816023593)) (node (lf 125358554259650) (lf 16980599027) (lf 92363272028190) (lf 125358554259650))) (node (node (lf 2080595979) (lf 1777753) (lf 3244349) (lf 122608297689096)) (node (lf 15973466278) (lf 15369543845) (lf 107213658325027) (lf 140753327874156)) (node (lf 94905178124558541550665754) (lf 141303419347177) (lf 107214866579514) (lf 94905178124558541550665754)) (node (lf 99135754527523827993837576) (lf 210014909087806) (lf 102265856147496) (lf 99135754527523827993837576))) (node (node (lf 10773348921001831055364) (lf 1007691) (lf 3359063) (lf 122606552743972)) (node (lf 133603213631667) (lf 132506789404841) (lf 100066497314846) (lf 129749620490248)) (node (lf 35738356244511) (lf 16980549845) (lf 113262784675918) (lf 35738356244511)) (node (lf 12322920481182758551622) (lf 3350935) (lf 116560447045686) (lf 12322920481182758551622))))))
set_option maxRecDepth 524288 in
private def p13040 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc8c380831b055e0a9c162800501821bf405f86f50de2066c07e86f902ae1d7419c870507920f440b9870308c60e541b883ff097103f600280950dde001c19180db0e01001e162800501821bf407e82e30e021bdc00381150df1041e1d4824d076103f637b82c5000a030437e80bf0dea0274378819b01fa041c38182c1072a001c37c81150e020d4407282f9087e12ec251411581b60012003c0950dde1d5400340fd812a1bbc3798159000f0b1404186f1000a02fc37a819b01821bf404a86ef00de0274066843507e210ec22d80e502e60d341a8835507921c0437f83270671001600281030de61bb4162809d012a1bbc00280c50dfa0b9c003843707ea10bc3a186e4800f1bb41628005018a1bf417380950dde027400380ef82b21bda003c06f019a032c1578003000e02343a780f2800b025437686ef00de0b1404e86f5000a03f43798117011610bc1fa8437088e1bdc0ac80ef055e033207ec6f50de2045400280950dda1bbc162809d0dee041c38180fd0dfe0c841e583f3022503f616280c705a603f41938359067503f600282c50dea025437686ef013a1bc4380832301fa0e8c089c06f085a10d40468003019d03f608a86f0800b1bdc15580950dde01bc1e286f10dea066c07e82c5018e0b4c37682e90e020bac17682ad05560a9404a86ef00de02743318435086e0fc41fa8453085e051c0a2808904de000c0128247000a12043798401020e135c373870305921d540ae83de81fb01cc16280c705a61bb4174870105c20aac37a80950dde01bc37881170de6041c37b87030336044c00780fd05760c9c37f83cb07de033c21a83f387e2116c0bc43ef812a0adc3774113812a0a9415586ef00de044c1f88435078b033c15bc0350dc9044e37a82c5018e0b4c37681170de61bdc08387030226116c24f82b685931bc40cd80950dde01bc066843507e2116c24f84b102e60594162809d064e129c20a8372856f1bc40cd82c5013a01cc0b8817902a60f2c08086ff056e1052002c0950dda1bbc03782c5013a0aac15682e7019e1bf421b8439018a0fd41fb86f5085e112408b8005011105961e586fe82330fbc00440958de20b2437a8095022b066c37b4095812a1be43b1806d012a1be416486f5058a027437880d90dca05d421683f10876116c072834d07e61ca204ac2c90dea0b1404e844507e210b404a87450dd9025604a8115058a059416280c10dfa046437841658122180a08ac2c501821bf404a808305921bd437881150de6041c37b870302ca1bfc1aa86228233035c1a88700812b11141f8842d02320d340bd82c501060b2437a809d0de201cc06981530e8a0394376843d087e0304049809101ae02541fa83f70dfa0d8422e84a3078a045437981070dee1c0c0b982c108290f162948011057603e41e2411985921bd4162809d06520cac380836101821bb4036811905d2022a222c43b08890fce162808300e60ca4069833902a60f241f94445858a027407186f087e705cc37b43c5878a05a2077c06d022e03ba0bac74500461be40ba808c8747131c21d80e285930e8c19582c887470b1405f86ed00da031437e86f10e020d4408481030dee1c0c37982c106c60b2419486ff06c20f2c2a183a285930b240a9807301a50b7e1f9800885930b7c16482c5017e1bb403681090e061b9c1b1803d01e50b26162809d017e1bb406286fd05ce111c1fa842f037f01b4164808c82eb0ba43b741658cca0ca403980d302a60b1404e866702ea0fc42168445037e1bcc0b280f902c61be43a286ed012600440d6828c8e8b01b408c80890593008c37241bf80e20d8c3b380ee82eb1bc40cd8665065206fc37d82c900e6034c0a982c5013a116c24f8175082b0f2419c8705069a0d6c1af87010dfa0e543a241bf835206fc19e837f08291d9e08a81170df21d8e06a86ec896712cc26484a0894f089c115876b0df510560d481bf0e9a102a201c05b08061052162c7630e061d9c37a82c506c60b7a162c7670dea0b1416fc1030de50b1625387630e061bdc37f83cb058a1b9c3788071007a1db41f8844501e605640aa86ef0df21d8416982df0dfa1bec1aa81a507461dbe06c8700896f0dcc02283fd096d1db63b187030dee129c37f83cb058a1b9c2588373044e08ac37d81a905be06fa253c07305b2021224bc449097610e21d1c31d05c60ccc15884a7098e125a1d0c2f101360c54014802b07460e8412e476b835206fa3b4c0db0df11d9e37886f7033601cc04282d30dfa02ec2f04765899210f23b1c2dd0ec301cc04244ab87fe12aa3afc4c708591d761ad870488630fdc218449d85620ffc24e475b864203323acc42d098e10ea3abc4c9086d1d560ab86f6881706a416f81bc87fb0ff4205475380e60b4c0424751898e10d23a7c42f0992111a002c00501e11d3613882368e9701cc16f80848e9312ec2124747858e0064040432d865a034a3a2c2e305f11d0e037802301191cee26984168b2b04fc09b81410b290f1e00f82e70119079614c873a83c707940f1825c83db0f1c1e282ba83d307b412581e88e83122c39fc4cf08f91cf612283dc8e77071c103473987860f5a39bc41709a6103239ac3dd0e67107424984d88e6309bc09d839a8e5f060c395472d84c20a3c14f472b80a20192394c7010dfe0d3c378429b84da0a6a03fc06b00fd) (q (ReplayFast.packedGroup 6 0x640ae85dd071a0eb42dd8593009209b42f08187039a086c151848909a6105c26880ef00ca177c14183c303220f7c1eb833f059e037c178831682bb17840c2815d0b750b4e1de806102e60ab614885e484bf0bf416983bf07a909762f585e100320a9408382f305c2177c15585f1076a0ab414985dd04ba0e34244848d0756134c26082490496097c1398275082e134423985930bd2178c2dd818700920f741ef806904820cfc10385e703f2076c0d885e485c30a9400c83bd030216ec0ae80610bba035c1c684d307561224139872d0bd10b4e18282bb066a0f041e942af876a0abc39542d1822e012424a8065059311b420f42c58982113a15bc48d0567130420742a58bc216ec15281870bd6057600c815d028a134426c84d30926122420e825d04f61caa157c73302890ab600c83b5052605540ac825c85570f0c1ea42a988ce11a42698493082e124403282a784f60a7a0aec019050609e4395815d04b9044e0c2811302a900a601484d0854b052c2ee415d82ba105a0dcc1b900c90976396829f0bd2097c126c221046d08a602880ee83c7088411941bf892612420dcc73700b1069602480ee82eb0edc0b783cc81d303d40b44019803203a20aec4d3091100660ae85df06d20df42f480190bc105ce14f848902cb134c06bc41709a2032a00cc297030205bc00c80d7099a08ec267848b053e17aa0aec0e906fa17a42dd816506f605742ee80f50a2a0216042810a82cb16ec1be85e906f2052c2f885dd02bb17ac0adc3b50e5a05140acc48902af134c268412f81ea052c0974155871206141ee414789121cb20a2c389031e0f7208dc0d10575045e136829e822b0f74089c4d101fb134c233819c81f7133c26640ef82fe018403240e986f217c2072c21d04c208c43a0872c81af0ed400c83dd099a133c26a40cb8e7a019204dc0f5025d022e249841c8113124424984c48103105c014c4d308cd00661da83cc800b0504137805a8007131424984128003000400c86f90de2065c37b40018dca1bc400c86f900061bcc00286eb00d60004376811b013e008c07187590111000604086f50e0a00a425d80008053020437a870500521bc400286eb087210fc06680e301d21bbc04e80b1069a035c37e872905e20e941678314800300a437880030de60014375806b084a112404d80b10dfa0bc400083a501360274168831506be022c37f40818de2001437580ad01c603f404d40018e060b2c1b180008053006437c800300521bca000c00101e500a60aa86f6800300040404019803200a437740198032001437580d50de2027c376402980320014375806b005212ec21c86f1013e1bb406d80ca81170014375806b01c900a60148425011503963a386e681170014375806b01160202014c44900061bcc00286eb00d60aa4373803d01de03ca00cc0050dd601ac00c86ed01aa036c37787010dca00a421c84bb084a026a00cc0e50dde001400c86ea81cb036438082e9037e03942164003800a1bac03580030dea1bc405680fb0842131c21681130dda045437781750dc9045608986ed00061bd400286eb0de202b400cc0190dc9044e08986f901f610842638435000a1bac03580d501b6032c377411381f6108c264843d00061bd400286eb0de202b40cc80e282030ca406940fd8eca108a07dc0030dea001437586f1015a026a072c4c70842026a065c7010dca00a6191802881370014375806b01350066011806b0196023415282ab00fa006401440cb80d610b421784c70992108421b807d054e00a204dc08b00f500ae2568460805300d4067402584ea0c4c1d640198ea21082005c75f0841000e03c80050dd601ac33286670de2000c04e809f01621bb437e812505e2026c005802b00520094080810505660d94373870304ba00641658081074e10a418c8487039a078c23786fb034a08ac0dc40258de200143758003013e1bb404e812500f202c437e82f101361b94006806b02a603ec08286e70e06006416580250dde02040688421084a0aec26384bb059e10d422f81150dfd00960358035019610e425d84250101000e00180250de2000c09280790cca199c06b80d50e021be437b80e5069a1ca41a886fd0e0a0b3c06183a0819b00d407e40258dde1bdc0128421098e10d415b80cc81cb00940cb84230eca0392066c0050dd601ac06780fd0646055c3b487008007000c2638421004b00143758025020a1c0a045c0050dd60064373402580d60b2c03e40038dda04cc0768079000a1bac035842d086a041437386f70e06045c0a286ef019a05740ab815b028e000c1e48705004a1c041748323022500963ae83e5074a1b9437e82e70e85000e00286eb00d6006403d8427095a12d416586630006033c15582af064a022c046837106e600941c28229023a0a1422684cf0909000e00286eb059601ac001808d055a0b9c1b986fd059e129a0a3c0050dd601ac37f83210789051600286eb00d61bdc00c807b084a12ec25482cb01a60cac19481650dfe1c04394831d0665045e00286eb00d61bc4373801900f6109425d845f0dda054c06681170ddd033621a842d019a032c15580030119045e0a981630df2065c0b8411582a60014375806b0eb61bbc0b186f90dee065c1e5817281fb01ac065409584e20972003c2c70665001637b80950dde001c19086ff05b2) (ReplayFast.packedGroup 6 0x4204dc3e30135039614780e4815702ac1e3406b80d61d1a038c07101e1033e03880f2811b01b4046406f80de033a03ec06b00f908c610e8230845b0874116407b80d601ea11cc4c904710b7e26482de865b132422e43098992108a119c4c104650ac626084be846b133c11a4285899e11da11bc4d3046d097e269845484b711942524257890e101a08cc4c70231091e24d82b084731264158423789060a1211ac485050908ce240824680130fe400442258706088e1de806104b5023e036808e84130e14398420784460d9a01fc225007d081611082388407088411a41bb835206ea0dec1a90379056e14c820281a701dc069413985320812096c299040d041e14c8208820301dc08040e980ee0cb2042c2190c45000e0748003010a166a04dc37904be041a042c62101361864096872d091a1304207848909a60064018826d078a016c09c85f7010a08ca096c61f01af09cc11b409b84ea026c18680d7075e095c0f540d7861a09d41f1833b0c42189c14985c5043a09b414f848b099e11f424484d304ea012409685f7071a07a41d681af06d208b204dc2750c42035c19d85310a6a026c313827506f20eac08383d507160c241d1409b8e5a122426985c50136056c30480850bed035e13a833b01ae1712121c34107bd035e310872d0912134c02482430c4e026c304812d0bee0de406b40858a6203d4042412d8712063c096424387920fa2100c1b103b903a63108003048603a4100833b8c3e08de11082368403189c0a5833b0bed018e031828104010d560e381ea8677056c2e2423786fa08da12cc26d00b60adc14d42438b3609d430c82730c3e04cc0a58019006217dc025814384da077c39640e981d209cc30f859b0032050c30c8031026609b40a585f70e5a012c0efc4030929050e13a80e98b36052c19285f70c3e1cb424484d3071203a2001c6210b36006431281df0006189c149824306760a4c0a1826d0a6214d414f83b10922187c2498221098a0efc11b839f020a0bcc0f58259039200fc008433b84e20ec430f40038c4a166c00c833b0006186219dc62106aa18942cd83250c3e1cb424484d306750d5631083550c49077e0ef83c10b36006430c862500070e0c00183c5809217121aac27106aa187a1e0c2710c3e1894310859b00320f041d88626878318941aac72d0912134c2cd833b870603a62e28049013604b4304817b031e03a42fb41df8032166c312862103be0d5431382930762187c11083bf044200640a1826d053e1244246849309821314207839b073e0914179805b016e08d430d874b0e3207ac106833a87630874149826d0e5a122c24884cf092611f426283b086ab0d540ef86250706188414780190b36050c136829f0922124c262839d05e61884147859b04da0a7c24484d308fe08742cd862104da17140248247038207aa1dfc369046d0ec60a1836f045a0e7c0d782f303d10d56192861e8467182404d85c483bf00642cd86250c42186417b823303be187a119c6190c4a166c00c82330e59090e30c811704671244246849309821314207835483bf0884018826f0286090c122824100b6104420984af092611d426281df073e06bc1b4823286ab09bc0a1803105ee0d52121c22104de050c17b8003073a090c26184af08ea077c0d78234800709bc0a1803105ee016c001839c8753012403243a7841e0782014c0290341067e233819e87470f041df82ba87431304239435586aa016a1bdc20b0c690dc61de818b07120f720b9c173047b08f411d830486cb0e141ce422f843a08ba1aac245073907860e181e08677071c30e4339882e134c25e839c855b09cc15643358362076a10cc2190c350a360c38383027e0124137828d02590cce004848707f50c961bf824c8637012402c4319831e1caa18bc19101d10c562698478859f0f0c1bc83d4855b08841bb8236851b134c23384bd081a06841ce80bd00b502060bf8049033a0204077425b831a0c120f7c1ef0519006600c85ef0bd61784135838304b6177c1de818107ba134426982ac84b7096c2f585e1059e061c2dd42cf803217bc1c1826b059e057407485f084b705ec00c85ef0bd609ac167838302ba17c412d85df077a0f7426884d309121cb42f4822106fe08e43a581110246043a12dc191059d057614983b502b904b620b84d100ca0a0c1ee4085810a043416e810a825704ac12d812c860b1cd403240e9878603a204dc3bd01350c060b7819c85fb0e0c1de83dc85e308843a642eb899e115a170c4d308950abe02c82af08190b4e0ab84bc8453134c23f824681fb060c07e8228859f17742dd85e1030617ac16784d3082e1344395828302a90b3e00c85ef04d60ab624482ad053d0aae1558192855f134c20b84d10e560a96141814481fb105c0b780fc84bb11b423541ed895e11ea0b5c18f055d05761ee811b82b20a7a00cc0190bd5035e07a810c8137063403080d680330a942f0815d0bba0e3400c824f04e6164c2f4872d0912134c20b85bb009203bc2ef8191013500660ae85dd071a178412e82a50032145428b83ad0b76061c2c9826d023617c41f483b505260c1417e817300c2177c07fc1ed01fd046e2c9826d0bc216ec0c382d30bbe0a9400c815d0bba0e341d682cf0bc60c0418485150a2e0f0c07fc19102d205ac07f811a859f09741f185ed054a))) (q (ReplayFast.packedGroup 6 0x3de061819304aa094c0518091026203dc03c825101a60ae41c940a381460062080c6a30d82066c35a40a38186064c1b680a3025202e43a9810a81730c8c3b082d905ba02e2061c0c306aa027432f869d06fa02bc3a98684818702cc0c58019029e19cc34e86d507d60d34061869501ce00d421d82a50ea21b4c037835b06421b42061c10101a60cac06f80c306c1062e0c5814905d102ce0ca80b2857b0af416682cb0ed61b621c9c02d00210e463378671033619b21aac1870302170a1a3c0a100310cbe36a81970d9507ce03083a8817b0f9c18783e881730a24129824907ae0d52059c69d0d66066c35e40b1816219a40578686816302c405e40a9853207cc3288653041e193a051c0a30d321964054868a815b0cbc056867f01661962056c0b9015a1952197c6990d0202bc32d40a3865e028c052865a865f1a3405c8656850f0a241438347065d0d76177835d058d0e2e1288255012e00b205bc67f0cb202dc352437787ce1ab21b6c36d0d95062e1bb818b06ee17640c6864880d71d2403540bd817a19521bec65f017a1b3a04fc37d013e029432a437d8cae02bc33e42db8d061a6c04f868e83330b6c36540a18142066433e80b10d210666053809f0d0d028633f86a501421a2a071c38901c506560cc869b032a1a621bbc187030a06042eb436d8d76066c356435987a20fa21a5c6c70d52066c35c42e9869606040c685be8317063c0c585da803f007c1744355875a0f9a163c28907d20fac1bc83d680fb1b1c06c86bc80171b1433882c706aa002c03e4199832e0664358435580460ba21a5c3550be50c9e011808c85df0bbc14c832706b20d2a1b3c43101190ba6174808c86cb0cb421e4355830e16f219dc2890675095e1308256867703d40b6432386461adc34c80b10d010486028818f049a0482191c3230d4a02d433f4323815a02ec34342a58646039c152806e84e7008c17380e70eb202320f1c27306ee078a185c26905450b4e18583ac8423162c2b882110afd0226044839c85370a4414e41a780a20e14135818f05a6011614d829e8043004c1d4806904fa017c02e801d046601140d38020863309bc02c425b80fe0bec12d842a85f30e240ae42f5862207a20dcc04903710b7e13c829e85b71b7c1e586e28113022414e42d384f609e418242a58eae10f213ac18300a20aa40ce41e784ea0c340f3429b843e122212bc28f053903ae10480eb097a0a0c39d8318849b1144162808b0433135c10c424780c206341de817281c701440714239837e0a7a0b8c1c302e105e61478261042a06c40bc4231812600b20f6c1ed091d0626106817080570624030872a801300ac00440e380c2038a117c4d7009608ca10fc73b02ae0866152831883a70ed41c183da828b064439340eb828a0b4c104405380a603aa001c18f000605120e3c38307b904ee09d836482b7071c0ad41c184e20c920d7c38302b903c617c82390941021602a80f080071364045806880030004310861b042a186400180850622083430e81c10c4a166c13681e9035e0d54138861f03a6189c0e3815b051607fe3b582d705b60f5a0ebc36907ad074e147836f0e5a07163a0822c810b18840428000838318840e081c50c39073e13a831306a907160008003038a188c18781cf0c32085430d41cf84ea0d520e2c21900010706000820d0c3505e6117873f09160a7208cc383076a0f72075c0f7007d038e1de81890609023e0e0820480c70ccc12340338122031a010c1190811000600080e30066166c2e280490c42018c312826f0006073c02b813b03a61224010837f07ce1c5a010c67b0c4a027438a824d07260e5413882290e1e1c5c30c8021038a03ac1e4870d022205e4060845f0e0e10c404740eb8c4a0274299852f0c4e0fb41b6836b069a0d7c1ae87090e221c4c075831d093a110a0e7c0e30066166c2e280490c42018c312826f0006074c0e7837f07ce1c920e7c48d07421c2c113824d0e46081413881af0c32073c120839103b5038e2cd85c500921884031862504de04cc0eb805b01c601620ebc59b0c4a09bc159848d0545038e01980e30c3204cc113859b0b8a012431080630c4a09bc00181490bee0e140e781d384de0a8a0e7c489091a0ac41ce8013013a0bd40e98229043e1a8402280eb07fa1102071c6210b36018c312826f04e2093430d836905220a7424682b101c505c60f881fe81c7000c2cd8149041217da019c59b0b8a012431080630c4a09bc001809d0c3e000410e828f053a1224245848d0e7e0ac415980e302e208bc1188059002e0dbc1c982290042073c0198405065a05e438641718c3e0a3c2cd826f0006015c0b88369045a06bc12b861903ae0e7a12bc1e905e60e7a0b8c61f0e4608ac39081cd0221038e2cd80630c4a09bc310861f051e0a7424682b30562122439d821d000217140248003026601640a485f7070a08a401080e303a60e72071c59b00260124001809d0a6614bc079803300be101412b8065065a11040c4817101c61c6a095c0f502550736041876a80c7000431085c501ae166c13680030c3e0a3c14d848909161cec18a873f00c6186430d81b1045e08b402b8369029e1c840e0c40b0221018e2cd804900060274299852f039a09d4189835503d607a430e81c1035e018c1178039007603ce009804100660b7c20240f180a6) (q (ReplayFast.packedGroup 6 0x1c614982d080df0dcc25982fa806b00d41358121092a097424682b109120b8439d8385026e060c028811d00421cbc08f839d034201a41b5805d00460b9c05380cf0e9e023201ac0fd04d6048424580fb0912097c39d829300c205fc0b783b702ea024c077816100ce057c1e7836b063e013401a806f00e104ee1058170817f09ac0c38383009202fc00a8489054e0c12095c29702e903f609b80fc823b0e14028811d08a206fc045812a8043008425e84c50e7606fc095c2a70e5d0486149829e80df125c03740ab870a04dc0c18051023e0e740d080ab00d10466135813704e904261328295045903de0c8809101bd02c61b480b081d70da41cb40c1842e0cd2054c187023101b60a48091016d00f611a841880430e1409b839a802f1684000812102a600840c3838300921804002c0f702820ac415982c50152082400b8005023a047c1b1803d00d90086010831702410086000812b030e008408481530c960e140a0804904de03ac05e8127049a030425e840d06c600f408f80a9000a01b6067874f00d904ae0008141071e04b4084819107ce04ac0a4871e82130424010c0010a760082096c187000104ae14685f50a42008202cc333086500860a0804904de0e0c0c383b507ba02f426b84d9097a1034045839b000a01641b78020817b1cec0ab80bc825305040614127849a063c08e412381aa184204ac1c9012903ae2dc80eb0c95048630880d50b41042606a864c820b0f4406dc0db05aa0b5c1024103841a0a6a080c18f018103e619f80de819b0bc406640f788360862073c0ed0219036e17881bd040903661a4813881ab012411240d3831a0bf2005c00b03d1034610a81b1038a0a72066c40b0409023e1bf808e819700541ee40c9856e045a063c33103ad03160248222818705bc04040bf8e76055c05f40c180960aba05fc187017b071c14183a881731cec0ab80670506071a05bc191025502ce0e680c8805b025c0e4802c81630e6411d839e815f038400c40ad89fe140400840ab814e09ca001c051000502a6137813a81470ed40aa40a1877a06040e3407f82be1164175808b09aa01fa04fc12d0396004204ac2210129024e39d83b701de018411f8236810f06a4101408384da099c2c2407f80c201f60c680ca80f709140324073861e031a035c01b007f00fc10682150ad900fe2ba820f0ad5006e0d481ab03cd005e0a08318802b09e414182d080170b5c3b540078002002c003836d003202b43a980b88017001c059836d0202002c1a5835d01b6031a005c0070166002c00a80d5018d0056051828902da03e40768079000e0cec00a809f0021005619f8299072203740fc80870aae14241c481208017002c003836d01460a6414480bd06be0c3c18382ff07ae0dd400b816d06760a1c03c8014802f001c1b680bd0512002c1af83d706ea0bfc183830f0166028c14c825304aa01dc0b1810b018204c4068801585760e440fc85570b0615fc0d385088017001c059836d01460a24129824901ee0fac16382d3075a0c0c18982ef06960e44080800b002a01dc0b18329040e0aea00ac00706da03dc124825307d60eb416382ef01ba0304088400b853207e41088581043615b2003c0a3000e02740a980930016005c356866b0d121b7433a801500f610841848751087a0334073869706a603643704017800e028c005809f007e024c0a48251049201cc0418109018a004415581eb057206a419e86db0dba066405486de8017001c0a7824907ce0f24192806b0016040c08480c5039a1abc33c86c90d86197435f8363007a08ac1608017096d002e0358249000e053c1f3832507d60d3404e868300160d6c1af83d1066e1b1c36182bd0d821dac17186bf03aa006c12d400b80d6028c3418007029e0f9c049817b013a0a241eb8105014205b4347800b00f901ae1248007029e0f9c19283c907d6028c0a98289015e01fc1eb86a7021205dc33f867700d6117a03fc34d013a0d6c1af83d1066e1a8c35486a50d561dac17182c10d3e075417d849f09421d7c18480ab0cfe006c03f40ab817e1a2c32c806d80da02aa057c007029e0f9c1e483eb069a028c04e815301ce0d940bb409f84a20954118403f84aa03e401f40938146001c0a7828904a209240b48079020a03e405783eb07ce0f5c1ad835f066e037c0f581bd0126004405b80b1032e1b3c366809f0a6d02c6128824903d60a6436186710d8202c436340b784a209240f582990d521a8c33686a5016307e404f856c815f0a241ea832f06ed001e00c8007018602bc06980b7074a1ab2057c0d3000e030c0578689074a02c2057c0af016e0e9433540d3800e028c05080f502a102de05880b681430a2405040c381460a2408180a182d203540b6409f83b2075433040078032030c003801901460a241d280a102061d840b4816d05b203641b082c6800f0064051815302520fac1f383c901a60b6c0bb84630956027c00340d3820604240ca4007869a028433f835d06be1aa4353831d000d030e34986ad014a19aa051c0c30326028c09381490246052c0c5838b00a6034c09483e7032a04240cd40d380ee034c15c8010833703741ae8346832b0a241eb810f066e1d820c5c0c30326028c0a4814b07d6049c094c6ad0d2619ac052801881ef0d6416340a386da03dc06181930146024406e835d018d) (ReplayFast.packedGroup 6 0x20609e805b006214da03fc04904da0ad42b085630522040c24683a101ee146c3b0803103c2096405d80b50dd101c600d855f0aba156c148826902061224246815707420acc1a28343008a153c277818704d2138c1a681a30092032c1c3808b006203fc28c406b803601fc038856b0ac20a4403582a080e302cc038407f803601fa007c01b007e14e419f800f00ff141c0598504801f006c007856b067e00fc038c563061601ae03d8488801f006c01f853901ae0cfc00d834d00d601c418a84890206095c134800e80e30cfc1a6813b00ce003a035c5610aca04ec0f6825680ab03c416182bf03e9003629c805500fe0034038826b03020e0c05f80d302ba0834147857d038215da006c00d00aa163403f84f700d6162439684890e760694288407f80aa003429c807f0ae615c413580a109b206fc081856a80ff01c403f8539052201540068081048e1442040c269018e040a03fc53900e20154006820f017e15ea038c00d0b1a005c286406b84e2021a02ac00d0ad2140c010856680670984068400f8b0e006c2b7400d801a140c00684f10ace0634030826d00e20ea439d82c90912136c29c80b70e5a0a8c035800e801b00cc00684f280670034272817f015214e4109806b09e9003e0d4858703c6163a006c539001a06040b783b701020e340078133027a00cc030807f00fa02f403880ed09960d0429180910262162c06b824f061e161406483ac8067003c09e81330102060428684f904da04842448157016e00cc287400f830205bc1db80c3033a0454286846904760152006c0830a2606041de80830a720e3c0d481a3001e00340f184dd0a16099c286872d091212340ab83a105660f7c1ee8371016e1cf41a28343070e02b4287801b0a0a022c01884f901ff0534019408b8386083c045805b03ba0b0c09e80f0810714e40bf81a50592136c04180b7877a090a041c1a50e76122406b80830a821cb4151806b0b0d0206007800d010202b405b850c810305bc0bf8061010201c409a855881930da4095406f899602f41a7806e811709a41d34005870a060c02880e30009002632280c9000216940458019027a0022045c08b0193191c01085d48117022c30b80010b4a17540d2873b01ae1224396863e8117022c0368606811719142ea80350b49019e03d81468027014412680b880131754322826d0a9a152c024818701160054064804d00b6067406b80130c7e1cb41478041091205cc123806700be05dc00e800881fb01b400c40fb81f6083c1bd40fb8c5a0834314407b830e01ea077c4d508320ef439e80ee8113061c03e816f033d01de09f82f70706022203ac07500ee0372070c26b035d037e11d823881b70e3409740b7852609b403280b68137052c04d40d384d6046c05040cf826a044a054c0a900fa122205bc135016d03361c48126811309ac04440bf817e031e0ac80a0817f09ac15140bd830e0ed41ef8733075102e61c4811e816f05f418040ab830e019a054c061077a08f4151406782ae1cec033409985260a8203ec06102ae1cec1de807c811f061c1a0807a80f3087c03c4069830e0592033c06700d20a0c39e407b8e76055c1ef83e1050601ea045c18708ce11a41548157037e0b7c39e407989120a82037c3b5079d01560df812080670c3c019404d881a0acc39d848d0099013e0df808b009b045c13d83a8806b09b4024818f0712011400a80de8047064404c80fe804300840118001006a09ac03c808f05220a7c2448157030e01341d981c6809b00040118035004201e4135808f05220a7c244815700de061c054826b05220a7c245873f050a12240ab80bf0706091c0e383e101720ee41dd805509d613b413f833f009e01340f285b3041a02ac0db81b5016300e41a280628157042406381f480df09ac0008023006a008403c808f05220a7c244815700de0ecc09681c680df023c0c3826b05220a7c24481570152122c39f8285017e091c0e385af04fe08540d881f5066201ba054c0bf01a5023e054828f017e091c2d8407980a60704192837f011e092c12780cd040a043c0d48079024a0e4a010c0230002061c135802101560a4414f848902ae02f405085a6804700d418b8022815302fc2db402384d6000401080ab05220a7c24682b109160a1401a83c3000e029c0ff80fd015202dc0f482f301620bd401140b185e60e3c3a981510b2a02c408840a9852202a205bc0bf0b5102ae05f85aa815308540d881f70dae07ba053c0db06fe041439c4035806a169405f8000806b00041358035024101be13580bf01a6075c07d40358912055c054402b8022025c05b4023871e0e0c1f580ce8043008409b826b00a2060c15481a1023200d41c280e100460a7c151827b06ae0ce43974023870a0144244848d0e760b84158802b00d2047c1ce817700460b9c1b3845e804309ac0108137030604741b180510552068401a838501560a7c39682a304f609dc397841b05620b14119839d023e074416082e5014e01ba055c489091a1cec17082b1015503f605f85ac81f70a3c11640d381a616d206fc27b0609026604c80de81d70cb421740db86fe036c1ec40cf81d60f52064c1b9063609ec06440b383860c2c24483150311019611c8468803f029400f405582ae1cec0c381c705060192016c0550059024e03c807702cd023618880b305e9)))) (q (q (ReplayFast.packedGroup 5 0x684233821f00270c5c30040038002173c2d0853b0a7e004c04e80290c02000c002803501ae190a014c0170025009e06b80348027173c00085a1003204f40618611002601e43004013851a190c09e83b50092004c10f8029081a029406b805b04ce00d2001c3b504ce087409a801300ca04040b58003004e0bb4020804300be016419340178b9e16840008017001200ac321812900f21842015c0170012035c01a8297000216842e7809d00da1844030807d011205bc03783b5030e0a5c10e806100aa02240b7803d017a0bac01b8068802f00042d085cf0a7a150400b86390056190c04d864100f200fc308402b80da048a00bc5cf0056005c321402b8b42173c000853d0a82035c04d81cf006a1904015862d030e18440f980c500fa0ef4164824108e2136c1ef86350376085c03581b106a21c7203cc5a1032201b400c85cf000214f42a0828d0c86021406d402b8296014c29e85410055013600c80af027a068200fc26d05f2012c09a804d01720dc40d0805b02ee03ac00f40358c76173403c85ff006a167a03cc07b00120c5c03c407b8002167c1368121091201e4010863d00f60cfc0a580f50047042c08682dd004501e63078079048d00f601e81f280ff0da4086407985220a3c319407584da01240ef811680e30114302406b84c60302011c03b004501a61de8160806f00dc1524065871208bc0514063812e014c008403d80c200f2009c18f0025017601d809e80ab0634077403f834a1ccc01f4029830a00a2026c135009901461458168809b0614136819d019e09e4032402982aa04d4014403f831a02da01dc1ab035a041c006403981f618e431882150c5500c6018814280670ef40c0819d022a037c234402f852200ca011c0750045006e02880cc801f09b418d400d801e13f400b800c801f13f4010800d8a82152429c800d09fa003c2bc85630682084c0d4808f00ce12242bb809903c615f2007c00d0a8a14e427e820d05220a84244808f0001003627e8539001a152400d803f001e01ac0388039005e15842b18551038609a4028818f0712040c244873b045209f4395402f8a92006c01f834d0a7200bc01d856b0aa60a4403c403b803600fc1858489043e13a2017c18706860d140d1826d009200d400a804f009a0a8c2aa84e10aa61364244848b091a07c414881c3019602ac034828507420e1c01d805d011600c4017403980360d34273807f01ee00e2017c055005e076c0d980b08073012413681a3068a0d0c0c380150546013c02684890916123426c80ab00d20a141d080cb007600e40fe81fb04f601741c380810a3e147426f8055011600bc03181b303b5) (q (ReplayFast.packedGroup 4 0x2c1b04017827a0984147829f092a097424482e1030a012c05c81a1014a050a002c003051e001400b82470b22006c0018001051e091c130829f0912055c05085d3029a0244000818100060984147829f0912055c1de83df067e091c05085d300e617441a085cb01ba03a409c401b80060004147824704c20a7c24481570142174c27d84fd0302125412e8019027a00cc0d0816f015e002404d85d0802f000c00280010b861664296852b0092014c00b80190026182c0168010802f000c010861502960984147829f09120004033833f0122037407480730c26023c09c860c801b019c19f81e4800b005c00280f500a60644016809300a2056c0068010802f000c07a80170b22008c2e581910036014410d80d90ba1008e001820f00370004001828f032201b400c80770026174c02380da802f03d40018021002e168c2ce814b00fe00ba00bc0030002012407e8013827a00c2002c0f5000600042e3802100ce18bc19f814b0045000e2e780010006002400b801b0c2201b40018009002e18442d08601000a004a00dc0170c22168400c828d0027004c3214017830e168429e854101aa01f4071864308ce180404d8641009a038c00b8600802716841bc82cf07c61904014814f003604d4009401b862e1804073801a8053061c00c80af027a) (ReplayFast.packedGroup 3 0x2e0c381850b8100160018261051e00140058597008a1642005c0030002002c130828f053e125412e848d056612240ab82e1030a0e2400f83e08017002c04e800500060984147829f091a0e8424481570e76000429385250b8200840c380ab00e2032c1d485fb07020904140805f029e003c0098057001a17e410a8200801b000c130828f053e12240008227001a02342fe808f0c05004e00180e502f20da401285f8801f0984147829f091a0acc2458285001e01d400e80f3042a06c40fb400b800a000c130828f053e125412e8001044e006409e80170b8200840c3806700e201240d0833f002602bc2fc8603061a))) (q (ReplayFast.packedGroup 2 0x241498247000e001401a802101ae1852006c007000a00d400182ad0042185412382910c6d001e00280350006008400380d70b45001e0028035014e001401a8001030e000c00a804f09b20f7c19f80cb070209b40108009052600ec006854700e20f9c02980070022021404a805d00720512006c005004d) (q (ReplayFast.packedGroup 1 0x9b406b85d3001e002409080e1091205ec005815703a6018c07c400f800e001401a80d70ba6000400180a70b86034c14885c8801b1644003c003001a) (ReplayFast.packedGroup 0 0x1401a8003000e13f427d8001001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13040 : (runProg 5 (evenMask 217) (s13040,get4 s13040 0) p13040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h72 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u71 := (R u80 (R u72 (R u70 Z381 70) 72) 80)
  have u68 := (R u80 (R u72 (R u70 Z390 70) 72) 80)
  have u88 := (R u80 (R u72 (R u70 Z393 70) 72) 80)
  have u104 := (R u80 (R u72 (R u70 Z394 70) 72) 80)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13040 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2018 u47 47),Z3333,(R (R (R Z5449 u22 22) u86 86) u112 112)⟩,⟨(R (R Z908 u22 22) u26 26),(R u45 Z2310 45),Z3719,Z6312⟩,⟨Z1306,Z2662,(R Z4208 u79 79),(R (R Z6871 u68 68) u104 104)⟩,⟨(R u63 Z1576 63),Z2999,Z4660,(R u63 Z1576 63)⟩⟩,⟨⟨(R u1 Z92 1),(R u109 (R u107 Z2129 107) 109),Z3488,(R (R (R (R Z5468 u22 22) u86 86) u96 96) u112 112)⟩,⟨Z993,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3794,(R (R Z6469 u88 88) u104 104)⟩,⟨Z1386,(R u49 Z2688 49),(R Z4293 u112 112),(R Z7748 u104 104)⟩,⟨(R (R Z1650 u16 16) u64 64),Z3083,(R (R (R (R Z4961 u22 22) u76 76) u86 86) u112 112),(R (R Z1650 u16 16) u64 64)⟩⟩,⟨⟨Z463,(R u43 Z2222 43),Z3550,(R (R (R Z5499 u22 22) u86 86) u112 112)⟩,⟨Z1019,(R u49 Z2524 49),Z3861,(R (R Z6580 u94 94) u104 104)⟩,⟨Z1432,(R u63 Z2795 63),(R (R (R Z4352 u22 22) u86 86) u112 112),Z1432⟩,⟨Z1784,(R u109 Z3139 109),(R (R (R Z5210 u22 22) u79 79) u86 86),Z1784⟩⟩,⟨⟨(R u45 Z634 45),(R u43 Z2243 43),Z3602,(R Z6004 u68 68)⟩,⟨Z1219,Z2575,Z3926,(R Z6708 u64 64)⟩,⟨Z1490,(R (R Z2889 u88 88) u104 104),(R Z4556 u96 96),Z1490⟩,⟨Z1862,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R (R Z5317 u22 22) u86 86) u96 96),Z1862⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R Z2048 u71 71),Z3412,(R (R (R Z5454 u22 22) u86 86) u96 96)⟩,⟨(R Z957 u23 23),(R u109 Z2320 109),Z3758,(R Z6348 u64 64)⟩,⟨(R u90 Z1348 90),Z2668,(R Z4228 u79 79),(R (R (R Z7232 u74 74) u88 88) u104 104)⟩,⟨Z1584,(R u63 (R u43 Z3018 43) 63),Z4684,Z1584⟩⟩,⟨⟨(R u65 Z128 65),Z2174,Z3495,(R (R (R Z5473 u22 22) u86 86) u102 102)⟩,⟨Z997,(R u49 Z2492 49),Z3813,(R Z6484 u88 88)⟩,⟨Z1397,(R u113 Z2714 113),(R (R Z4324 u22 22) u86 86),Z1397⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3100,(R Z4993 u76 76),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u43 Z519 43),(R u107 Z2227 107),Z3557,(R Z5653 u96 96)⟩,⟨(R (R Z1041 u68 68) u88 88),(R u49 Z2530 49),Z3868,(R Z6596 u94 94)⟩,⟨(R u90 Z1441 90),(R u87 Z2823 87),(R (R Z4360 u22 22) u86 86),(R u90 Z1441 90)⟩,⟨(R u107 Z1819 107),Z3158,(R (R (R (R Z5214 u22 22) u79 79) u86 86) u102 102),(R u107 Z1819 107)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R u43 Z2247 43),Z3618,(R Z6012 u68 68)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R u49 Z2588 49),(R Z4076 u76 76),(R (R Z6781 u68 68) u88 88)⟩,⟨(R (R Z1515 u77 77) u94 94),Z2946,(R Z4580 u96 96),(R (R Z1515 u77 77) u94 94)⟩,⟨(R (R Z1886 u68 68) u104 104),(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R Z5321 u22 22) u86 86),(R (R Z1886 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z2055,Z3436,(R (R (R Z5459 u22 22) u86 86) u112 112)⟩,⟨(R u87 Z967 87),(R u45 Z2331 45),Z3762,Z6384⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),Z2673,(R Z4244 u79 79),(R (R Z7279 u74 74) u104 104)⟩,⟨(R u87 Z1609 87),Z3054,(R (R (R (R Z4922 u22 22) u76 76) u79 79) u86 86),(R u87 Z1609 87)⟩⟩,⟨⟨Z161,Z2178,Z3501,(R (R (R Z5481 u22 22) u86 86) u102 102)⟩,⟨Z1002,(R u49 Z2505 49),Z3842,(R Z6536 u94 94)⟩,⟨Z1410,Z2734,(R (R (R Z4330 u22 22) u86 86) u96 96),Z1410⟩,⟨Z1742,Z3104,(R (R Z5004 u76 76) u102 102),Z1742⟩⟩,⟨⟨(R u43 Z531 43),(R u107 Z2235 107),Z3578,(R Z5821 u102 102)⟩,⟨(R u87 Z1083 87),(R u113 Z2550 113),Z3880,Z6616⟩,⟨(R (R Z1464 u76 76) u96 96),Z2847,(R Z4476 u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z1843,Z3195,(R (R (R Z5218 u22 22) u79 79) u86 86),Z1843⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R u107 Z2270 107),Z3652,(R (R Z6136 u71 71) u94 94)⟩,⟨(R Z1278 u26 26),(R u113 Z2605 113),(R (R Z4084 u76 76) u96 96),(R (R (R Z6823 u68 68) u88 88) u104 104)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z2968 u26 26),(R Z4604 u112 112),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z1892 45),Z3318,(R (R Z5325 u22 22) u86 86),(R u45 Z1892 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2063,Z3462,(R (R (R Z5464 u22 22) u86 86) u96 96)⟩,⟨(R u87 Z980 87),(R u109 (R u107 Z2419 107) 109),Z3767,(R Z6456 u88 88)⟩,⟨Z1365,Z2678,Z4272,(R Z7447 u104 104)⟩,⟨Z1630,(R Z3074 u64 64),(R (R (R Z4955 u22 22) u76 76) u86 86),Z1630⟩⟩,⟨⟨Z315,(R (R Z2206 u74 74) u110 110),Z3521,(R (R (R Z5489 u22 22) u86 86) u112 112)⟩,⟨Z1006,(R u113 Z2516 113),Z3849,Z6560⟩,⟨Z1421,(R Z2782 u86 86),(R (R Z4344 u22 22) u86 86),Z1421⟩,⟨Z1755,(R u63 (R u45 Z3117 45) 63),(R (R Z5049 u76 76) u112 112),Z1755⟩⟩,⟨⟨(R Z588 u16 16),(R u107 Z2239 107),Z3595,(R (R Z5984 u68 68) u88 88)⟩,⟨(R u87 Z1189 87),(R u113 Z2555 113),Z3885,Z6648⟩,⟨Z1471,Z2867,(R Z4496 u112 112),Z1471⟩,⟨Z1856,(R (R Z3210 u94 94) u110 110),(R (R Z5248 u79 79) u96 96),Z1856⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2300 45),Z3680,(R (R Z6200 u74 74) u94 94)⟩,⟨(R u90 Z1286 90),Z2650,(R Z4192 u79 79),(R (R Z6857 u68 68) u104 104)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R u90 Z2985 90),(R Z4636 u102 102),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨Z2006,Z3323,(R (R Z5445 u22 22) u86 86),Z2006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z2044 u71 71) u104 104),Z3339,(R (R Z5450 u22 22) u86 86)⟩,⟨(R u90 Z924 90),(R u45 Z2311 45),Z3733,(R Z6316 u94 94)⟩,⟨(R u90 Z1335 90),Z2663,(R (R Z4216 u79 79) u96 96),(R (R Z6872 u68 68) u104 104)⟩,⟨Z1578,(R u63 (R u43 Z3005 43) 63),Z4664,Z1578⟩⟩,⟨⟨(R u1 Z100 1),(R u109 (R u107 Z2140 107) 109),Z3489,(R (R (R Z5469 u22 22) u86 86) u96 96)⟩,⟨Z994,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3795,(R (R Z6472 u88 88) u104 104)⟩,⟨Z1387,(R u49 Z2694 49),(R Z4296 u112 112),(R Z7757 u104 104)⟩,⟨Z1678,Z3095,(R (R (R Z4963 u22 22) u76 76) u86 86),Z1678⟩⟩,⟨⟨Z474,(R u43 Z2223 43),Z3551,(R (R (R Z5500 u22 22) u86 86) u112 112)⟩,⟨Z1024,(R u49 Z2525 49),Z3862,(R Z6584 u94 94)⟩,⟨Z1433,(R u63 Z2801 63),(R (R Z4355 u22 22) u86 86),Z1433⟩,⟨(R u43 Z1789 43),(R u109 Z3141 109),(R (R (R Z5211 u22 22) u79 79) u86 86),(R u43 Z1789 43)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R u43 Z2244 43),Z3604,(R (R Z6005 u68 68) u104 104)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R u49 Z2576 49),Z3930,(R Z6712 u64 64)⟩,⟨Z1503,(R u49 Z2902 49),(R (R Z4560 u96 96) u102 102),Z1503⟩,⟨Z1866,Z3301,(R (R Z5318 u22 22) u86 86),Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2050,Z3418,(R (R Z5455 u22 22) u86 86)⟩,⟨(R Z958 u23 23),(R u109 Z2325 109),Z3759,(R Z6356 u88 88)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),Z2669,(R Z4232 u79 79),(R (R Z7251 u74 74) u104 104)⟩,⟨(R u63 Z1585 63),(R u107 Z3033 107),(R Z4696 u112 112),(R u63 Z1585 63)⟩⟩,⟨⟨(R u65 Z130 65),Z2175,Z3496,(R (R Z5474 u22 22) u86 86)⟩,⟨Z999,(R u49 Z2495 49),Z3817,(R Z6488 u88 88)⟩,⟨Z1407,(R u113 Z2720 113),(R (R Z4326 u22 22) u86 86),Z1407⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3101,(R (R Z4994 u76 76) u102 102),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u43 Z522 43),(R u107 Z2228 107),Z3572,(R Z5700 u112 112)⟩,⟨(R (R Z1063 u22 22) u23 23),(R u49 Z2531 49),Z3873,(R (R Z6600 u64 64) u94 94)⟩,⟨(R u90 Z1443 90),(R Z2834 u127 127),(R (R Z4361 u22 22) u86 86),(R u90 Z1443 90)⟩,⟨(R u107 Z1828 107),Z3176,(R (R (R Z5215 u22 22) u79 79) u86 86),(R u107 Z1828 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2248 43),Z3619,(R (R Z6028 u64 64) u68 68)⟩,⟨(R (R Z1227 u8 8) u22 22),(R u49 Z2590 49),(R Z4077 u76 76),(R (R Z6787 u68 68) u104 104)⟩,⟨(R (R Z1516 u77 77) u94 94),Z2947,(R Z4592 u102 102),(R (R Z1516 u77 77) u94 94)⟩,⟨(R (R Z1888 u68 68) u104 104),(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R (R Z5322 u22 22) u86 86) u112 112),(R (R Z1888 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2057,Z3437,(R (R Z5460 u22 22) u86 86)⟩,⟨(R u87 Z968 87),(R u45 Z2332 45),Z3763,(R Z6400 u64 64)⟩,⟨Z1360,Z2674,(R Z4248 u79 79),(R (R Z7280 u74 74) u104 104)⟩,⟨(R (R (R Z1621 u79 79) u96 96) u127 127),Z3056,(R (R (R Z4937 u22 22) u76 76) u86 86),(R (R (R Z1621 u79 79) u96 96) u127 127)⟩⟩,⟨⟨(R Z164 u8 8),(R Z2202 u110 110),Z3505,(R (R (R Z5482 u22 22) u86 86) u102 102)⟩,⟨Z1003,(R u113 Z2508 113),Z3843,Z6540⟩,⟨Z1413,(R Z2756 u22 22),(R (R (R Z4331 u22 22) u86 86) u96 96),Z1413⟩,⟨Z1743,Z3105,(R Z5005 u76 76),Z1743⟩⟩,⟨⟨(R u107 Z554 107),(R u107 Z2236 107),Z3581,(R (R Z5830 u102 102) u112 112)⟩,⟨(R (R Z1093 u69 69) u86 86),(R u113 Z2552 113),Z3881,Z6620⟩,⟨Z1466,Z2850,Z4480,Z1466⟩,⟨Z1847,(R Z3205 u110 110),(R (R (R Z5219 u22 22) u79 79) u86 86),Z1847⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R u107 Z2271 107),Z3654,(R Z6140 u71 71)⟩,⟨(R Z1279 u26 26),Z2628,(R (R Z4104 u76 76) u112 112),(R (R Z6833 u68 68) u104 104)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z2971 u26 26),Z4612,(R (R Z1541 u22 22) u26 26)⟩,⟨Z1955,Z3319,(R Z5363 u96 96),Z1955⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2066,Z3463,(R (R (R (R Z5465 u22 22) u86 86) u96 96) u102 102)⟩,⟨Z986,(R (R Z2456 u47 47) u64 64),Z3773,(R (R Z6460 u88 88) u94 94)⟩,⟨Z1371,Z2681,(R Z4276 u96 96),(R (R (R Z7654 u88 88) u94 94) u104 104)⟩,⟨Z1636,(R Z3075 u64 64),(R (R (R (R Z4956 u22 22) u76 76) u86 86) u96 96),Z1636⟩⟩,⟨⟨Z318,(R u43 Z2213 43),Z3545,(R (R (R Z5494 u22 22) u86 86) u112 112)⟩,⟨Z1007,(R u113 Z2521 113),Z3854,(R Z6568 u64 64)⟩,⟨Z1423,(R (R Z2783 u86 86) u102 102),(R (R (R Z4349 u22 22) u86 86) u112 112),Z1423⟩,⟨(R (R Z1779 u66 66) u102 102),(R u63 (R u45 Z3119 45) 63),(R (R (R Z5193 u22 22) u79 79) u86 86),(R (R Z1779 u66 66) u102 102)⟩⟩,⟨⟨(R Z590 u16 16),(R u107 Z2240 107),Z3598,(R Z5992 u68 68)⟩,⟨(R u87 Z1192 87),(R u113 Z2556 113),Z3886,(R Z6652 u64 64)⟩,⟨Z1474,Z2868,(R Z4516 u96 96),Z1474⟩,⟨Z1858,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z5258 u79 79) u96 96),Z1858⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R u45 Z2301 45),Z3684,(R (R Z6209 u74 74) u104 104)⟩,⟨(R u90 Z1287 90),Z2651,(R (R (R Z4194 u22 22) u79 79) u86 86),(R (R Z6863 u68 68) u104 104)⟩,⟨Z1572,(R u90 Z2987 90),(R Z4640 u102 102),Z1572⟩,⟨Z2012,Z3325,(R (R (R Z5446 u22 22) u86 86) u102 102),Z2012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2046 u71 71) u104 104),Z3352,(R (R Z5451 u22 22) u86 86)⟩,⟨(R (R Z932 u66 66) u86 86),(R (R u45 Z2312 45) u47 47),Z3735,Z6320⟩,⟨(R u90 Z1337 90),Z2665,(R Z4220 u79 79),(R (R (R Z6873 u64 64) u68 68) u104 104)⟩,⟨(R u63 Z1579 63),(R u43 Z3009 43),(R Z4676 u112 112),(R u63 Z1579 63)⟩⟩,⟨⟨(R u1 Z102 1),(R u109 (R u107 Z2141 107) 109),Z3491,(R (R (R Z5470 u22 22) u86 86) u96 96)⟩,⟨Z995,(R u49 Z2490 49),Z3800,(R Z6476 u88 88)⟩,⟨Z1388,(R u49 Z2700 49),(R (R Z4321 u22 22) u86 86),(R (R Z7758 u64 64) u104 104)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3096,(R (R (R Z4964 u22 22) u76 76) u86 86),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R u43 Z2224 43),Z3553,(R (R (R Z5501 u22 22) u86 86) u112 112)⟩,⟨Z1030,(R u49 Z2527 49),Z3863,(R Z6588 u94 94)⟩,⟨(R Z1434 u26 26),(R u63 Z2804 63),(R (R Z4356 u22 22) u86 86),(R Z1434 u26 26)⟩,⟨(R u43 Z1792 43),(R u109 Z3150 109),(R (R (R (R Z5212 u22 22) u79 79) u86 86) u96 96),(R u43 Z1792 43)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R u43 Z2245 43),Z3613,(R (R Z6006 u68 68) u104 104)⟩,⟨(R (R Z1223 u22 22) u23 23),(R u49 Z2578 49),(R (R Z4056 u76 76) u79 79),(R (R (R Z6742 u68 68) u71 71) u104 104)⟩,⟨Z1510,(R u113 Z2934 113),(R Z4568 u96 96),Z1510⟩,⟨Z1877,(R (R Z3312 u96 96) u127 127),(R (R (R Z5319 u22 22) u86 86) u102 102),Z1877⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2051,Z3432,(R (R Z5457 u22 22) u86 86)⟩,⟨(R Z959 u23 23),(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3760,Z6364⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),Z2671,(R (R Z4236 u79 79) u112 112),(R (R (R Z7259 u74 74) u94 94) u104 104)⟩,⟨(R u63 Z1588 63),(R u107 Z3035 107),(R Z4700 u112 112),(R u63 Z1588 63)⟩⟩,⟨⟨(R (R Z139 u68 68) u71 71),Z2176,Z3498,(R (R (R Z5476 u22 22) u86 86) u112 112)⟩,⟨Z1000,(R u49 Z2496 49),Z3823,(R (R Z6492 u64 64) u88 88)⟩,⟨Z1408,(R u113 Z2726 113),(R (R Z4328 u22 22) u86 86),Z1408⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3102,(R Z4996 u76 76),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u43 Z525 43),(R u107 Z2229 107),Z3574,(R Z5745 u112 112)⟩,⟨(R (R Z1064 u22 22) u23 23),(R u49 Z2532 49),Z3874,(R Z6608 u104 104)⟩,⟨Z1448,Z2840,(R (R Z4363 u22 22) u86 86),Z1448⟩,⟨Z1837,(R Z3181 u64 64),(R (R (R Z5216 u22 22) u79 79) u86 86),Z1837⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R u43 Z2249 43),Z3620,(R (R Z6124 u71 71) u88 88)⟩,⟨Z1254,(R u49 Z2591 49),(R Z4079 u76 76),(R (R Z6800 u68 68) u104 104)⟩,⟨(R (R Z1517 u77 77) u94 94),Z2957,Z4596,(R (R Z1517 u77 77) u94 94)⟩,⟨(R (R Z1889 u68 68) u104 104),(R (R Z3316 u96 96) u112 112),(R (R Z5323 u22 22) u86 86),(R (R Z1889 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2060,Z3439,(R (R Z5461 u22 22) u86 86)⟩,⟨(R u87 Z969 87),(R u45 Z2334 45),Z3764,Z6420⟩,⟨Z1361,Z2676,(R (R Z4254 u22 22) u86 86),(R (R Z7281 u74 74) u104 104)⟩,⟨Z1626,Z3067,(R Z4940 u76 76),Z1626⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z2203 u74 74) u110 110),Z3517,(R (R (R (R Z5483 u22 22) u86 86) u102 102) u112 112)⟩,⟨Z1004,(R u113 Z2509 113),Z3847,(R Z6548 u104 104)⟩,⟨Z1419,Z2762,(R (R (R Z4332 u22 22) u86 86) u96 96),Z1419⟩,⟨Z1748,(R u63 (R u45 Z3108 45) 63),(R Z5006 u76 76),Z1748⟩⟩,⟨⟨(R u107 Z558 107),(R u107 Z2237 107),Z3589,(R Z5972 u68 68)⟩,⟨(R u87 Z1185 87),(R u113 Z2553 113),Z3882,(R Z6628 u64 64)⟩,⟨Z1467,Z2853,(R Z4484 u102 102),Z1467⟩,⟨Z1849,(R (R Z3207 u94 94) u110 110),(R (R (R Z5220 u22 22) u79 79) u86 86),Z1849⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R u107 Z2276 107),Z3656,(R (R Z6168 u64 64) u71 71)⟩,⟨(R u90 Z1281 90),Z2645,(R Z4108 u76 76),(R (R Z6842 u68 68) u104 104)⟩,⟨(R (R Z1542 u14 14) u26 26),(R u90 Z2979 90),(R Z4624 u102 102),(R (R Z1542 u14 14) u26 26)⟩,⟨Z1964,Z3320,(R Z5410 u112 112),Z1964⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 (R u43 Z2103 43) 45),Z3465,(R (R (R Z5466 u22 22) u86 86) u96 96)⟩,⟨Z989,(R (R Z2457 u16 16) u47 47),Z3774,(R Z6464 u88 88)⟩,⟨Z1383,(R u49 Z2682 49),Z4280,(R (R Z7667 u88 88) u104 104)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z3077 u64 64),(R (R (R (R Z4958 u22 22) u76 76) u86 86) u102 102),(R (R Z1648 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R u43 Z2214 43),Z3546,(R (R Z5496 u22 22) u86 86)⟩,⟨Z1008,Z2522,Z3858,(R Z6572 u94 94)⟩,⟨Z1430,(R (R Z2785 u86 86) u102 102),(R (R (R Z4350 u22 22) u86 86) u112 112),Z1430⟩,⟨(R (R Z1780 u66 66) u102 102),(R u63 (R u45 Z3121 45) 63),(R Z5197 u79 79),(R (R Z1780 u66 66) u102 102)⟩⟩,⟨⟨(R u45 Z631 45),(R u107 Z2241 107),Z3599,(R (R Z5996 u68 68) u94 94)⟩,⟨(R (R u87 (R Z1197 u71 71) 87) u88 88),(R u113 Z2557 113),(R Z3906 u79 79),(R (R Z6672 u64 64) u104 104)⟩,⟨Z1475,Z2871,Z4520,Z1475⟩,⟨Z1859,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z5315 u22 22) u86 86),Z1859⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R u45 Z2308 45),Z3708,Z6296⟩,⟨(R u90 Z1290 90),Z2659,(R (R (R Z4196 u22 22) u79 79) u86 86),(R (R Z6869 u68 68) u104 104)⟩,⟨Z1573,(R u90 Z2988 90),(R Z4644 u102 102),Z1573⟩,⟨Z2015,Z3326,(R (R Z5447 u22 22) u86 86),Z2015⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z2047 u71 71) u104 104),Z3357,(R (R Z5452 u22 22) u86 86)⟩,⟨Z936,(R u109 Z2319 109),Z3756,Z6332⟩,⟨(R u90 Z1342 90),Z2667,(R (R Z4224 u79 79) u102 102),(R (R Z7209 u74 74) u104 104)⟩,⟨(R u63 Z1582 63),(R u63 (R u43 Z3011 43) 63),Z4680,(R u63 Z1582 63)⟩⟩,⟨⟨(R u1 Z104 1),Z2155,Z3493,(R (R (R Z5471 u22 22) u86 86) u96 96)⟩,⟨Z996,(R u49 Z2491 49),Z3810,(R Z6480 u88 88)⟩,⟨Z1391,(R u113 Z2708 113),(R (R Z4323 u22 22) u86 86),(R (R Z7807 u64 64) u104 104)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z3098,(R Z4991 u76 76),(R u49 (R u1 Z1694 1) 49)⟩⟩,⟨⟨Z512,(R (R u43 Z2225 43) u47 47),Z3555,(R (R Z5506 u22 22) u86 86)⟩,⟨(R (R Z1040 u68 68) u88 88),(R u49 Z2529 49),Z3866,(R Z6592 u94 94)⟩,⟨(R Z1435 u26 26),(R u87 Z2817 87),(R (R Z4358 u22 22) u86 86),(R Z1435 u26 26)⟩,⟨(R u107 Z1815 107),(R u109 Z3151 109),(R (R (R Z5213 u22 22) u79 79) u86 86),(R u107 Z1815 107)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R u43 Z2246 43),Z3614,(R (R Z6008 u68 68) u104 104)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R u49 Z2579 49),(R (R (R Z4064 u22 22) u76 76) u86 86),(R (R (R Z6758 u68 68) u74 74) u104 104)⟩,⟨(R (R Z1513 u77 77) u94 94),Z2942,(R (R Z4572 u96 96) u112 112),(R (R Z1513 u77 77) u94 94)⟩,⟨(R Z1884 u104 104),(R (R (R Z3313 u96 96) u112 112) u127 127),(R (R Z5320 u22 22) u86 86),(R Z1884 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2054,Z3434,(R (R Z5458 u22 22) u86 86)⟩,⟨Z960,(R u45 Z2330 45),Z3761,(R Z6368 u94 94)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),Z2672,(R Z4240 u79 79),(R (R Z7278 u74 74) u104 104)⟩,⟨(R u63 Z1591 63),Z3052,Z4716,(R u63 Z1591 63)⟩⟩,⟨⟨Z156,Z2177,Z3500,(R (R Z5478 u22 22) u86 86)⟩,⟨Z1001,(R u49 Z2499 49),Z3830,(R Z6500 u94 94)⟩,⟨Z1409,Z2731,(R (R (R Z4329 u22 22) u86 86) u96 96),Z1409⟩,⟨Z1731,Z3103,(R Z5003 u76 76),Z1731⟩⟩,⟨⟨(R u43 Z530 43),(R u107 Z2230 107),Z3575,(R Z5794 u102 102)⟩,⟨(R (R Z1065 u22 22) u23 23),(R u113 Z2549 113),Z3875,Z6612⟩,⟨(R u90 Z1454 90),Z2844,Z4472,(R u90 Z1454 90)⟩,⟨Z1841,(R Z3182 u64 64),(R (R (R (R Z5217 u22 22) u79 79) u86 86) u112 112),Z1841⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2252 43),Z3639,(R Z6132 u71 71)⟩,⟨(R Z1276 u26 26),(R u113 Z2602 113),(R Z4080 u76 76),(R (R Z6812 u68 68) u104 104)⟩,⟨Z1523,Z2958,Z4600,Z1523⟩,⟨Z1890,Z3317,(R (R Z5324 u22 22) u86 86),Z1890⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2061,Z3460,(R (R Z5462 u22 22) u86 86)⟩,⟨(R u87 Z979 87),(R u45 Z2335 45),Z3765,(R Z6448 u64 64)⟩,⟨Z1362,Z2677,(R (R Z4256 u22 22) u86 86),(R (R (R Z7282 u64 64) u74 74) u104 104)⟩,⟨Z1627,(R Z3073 u64 64),(R (R (R Z4954 u22 22) u76 76) u86 86),Z1627⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z2204 u74 74) u110 110),Z3519,(R (R (R Z5485 u22 22) u86 86) u102 102)⟩,⟨Z1005,(R u113 Z2515 113),Z3848,Z6552⟩,⟨Z1420,Z2771,(R (R Z4336 u22 22) u86 86),Z1420⟩,⟨Z1749,(R u45 Z3115 45),(R (R Z5030 u76 76) u102 102),Z1749⟩⟩,⟨⟨Z579,(R u107 Z2238 107),Z3591,(R Z5976 u68 68)⟩,⟨(R u87 Z1187 87),(R u113 Z2554 113),Z3883,(R Z6630 u104 104)⟩,⟨Z1468,Z2859,Z4488,Z1468⟩,⟨Z1853,(R (R Z3209 u94 94) u110 110),(R Z5247 u79 79),Z1853⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2298 45),Z3672,(R (R Z6188 u74 74) u88 88)⟩,⟨(R u90 Z1283 90),Z2648,(R Z4112 u76 76),(R (R (R Z6850 u68 68) u94 94) u104 104)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z2984,(R Z4628 u102 102),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R Z1965 u6 6),Z3322,(R (R (R Z5444 u22 22) u86 86) u96 96),(R Z1965 u6 6)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 (R u43 Z2115 43) 45),Z3467,(R (R (R Z5467 u22 22) u86 86) u96 96)⟩,⟨Z990,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3793,(R Z6468 u88 88)⟩,⟨Z1385,(R u49 Z2687 49),(R Z4284 u102 102),(R Z7747 u64 64)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z3078 u64 64),(R (R (R Z4960 u22 22) u76 76) u86 86),(R (R Z1649 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R u43 Z2218 43),Z3547,(R (R Z5497 u22 22) u86 86)⟩,⟨Z1017,(R u49 Z2523 49),Z3860,(R Z6576 u94 94)⟩,⟨Z1431,Z2787,(R (R (R Z4351 u22 22) u86 86) u112 112),Z1431⟩,⟨(R (R Z1782 u66 66) u102 102),(R u109 Z3137 109),(R (R Z5198 u79 79) u96 96),(R (R Z1782 u66 66) u102 102)⟩⟩,⟨⟨(R u45 Z633 45),Z2242,Z3601,(R Z6000 u68 68)⟩,⟨(R (R u87 (R Z1199 u71 71) 87) u88 88),(R u113 Z2558 113),Z3910,(R Z6700 u64 64)⟩,⟨Z1489,Z2877,(R Z4524 u102 102),Z1489⟩,⟨Z1861,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z5316 u22 22) u86 86),Z1861⟩⟩,⟨⟨(R Z906 u22 22),(R u45 Z2309 45),Z3716,(R Z6304 u88 88)⟩,⟨Z1293,Z2661,(R Z4206 u79 79),(R (R Z6870 u68 68) u104 104)⟩,⟨Z1575,(R u90 Z2991 90),(R Z4656 u112 112),Z1575⟩,⟨(R Z2017 u47 47),Z3328,(R (R Z5448 u22 22) u86 86),(R Z2017 u47 47)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13040 ok13040)
