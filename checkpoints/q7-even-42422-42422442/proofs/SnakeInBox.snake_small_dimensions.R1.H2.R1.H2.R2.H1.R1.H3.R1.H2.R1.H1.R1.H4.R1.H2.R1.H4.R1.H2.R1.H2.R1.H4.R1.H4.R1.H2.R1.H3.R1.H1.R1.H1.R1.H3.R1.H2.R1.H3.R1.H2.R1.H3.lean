import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s33901 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457321) (lf 8707908139066776682552) (lf 90117)) (node (lf 1466531) (lf 8265096191712208519192) (lf 1466531) (lf 1466531)) (node (lf 69823350956063) (lf 1098994317488193556) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 7010501416418004992014) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3195245) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 138551351017536) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 1062972119417978928) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 130851816718356) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225005488064790536) (lf 13087801408) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 92487031301390908245950482) (lf 927847081589604392) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1646737) (lf 9002650693891923230728) (lf 1646737) (lf 1646737)) (node (lf 139104933028083) (lf 15973220462) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573028832560988180) (lf 98965710602256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515577) (lf 950356287525617672) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 8781289767206029213708) (lf 16711950553) (lf 16711950553)) (node (lf 17114816747) (lf 127554489745446) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597579) (lf 3309885) (lf 130857722298476) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 11543085096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139650863194294) (lf 950350791846445092) (lf 139650863194294) (lf 139650863194294)) (node (lf 7047258181) (lf 8781451897892126474254) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 123159127523406) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270217) (lf 1071972722139840568) (lf 14564270217) (lf 14564270217)) (node (lf 139104127639757) (lf 855775199403425830) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11879456909) (lf 16912769148) (lf 11879456909) (lf 11879456909)) (node (lf 64324987412517) (lf 8265069181109560524844) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 882793497022201864) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 6567833613938326896676) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 6789122479188201341064) (lf 6641602564839673528336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279119897) (lf 950340894631034892) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827037) (lf 8560027917512914272268) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902398014) (lf 7010591503803715354666) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074084997) (lf 3539273) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 112161729380396) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115624206496) (lf 14161313828) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443547813) (lf 747685509006147604) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 810737552788455440) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228210727) (lf 900806791724859422) (lf 4228210727) (lf 4228210727)) (node (lf 14832738501) (lf 1071984268823871592) (lf 14832738501) (lf 14832738501)) (node (lf 17114718443) (lf 11409817642) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190675) (lf 107215269134376) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 9150512902146787754038) (lf 134702591025317) (lf 134702591025317)) (node (lf 974871) (lf 6789149491433807593480) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 8707718976887310499876) (lf 17114783927) (lf 17114783927))) (node (node (lf 86441664369572064459407374) (lf 112160387203096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495992472) (lf 1098994316951322636) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321749) (lf 8707655913298387664908) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 8707664940288851722288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 128654404575394) (lf 139650057355316) (lf 128654404575394) (lf 128654404575394)) (node (lf 117111747289221) (lf 1004399485335765034) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 6494019607249497178132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955787) (lf 927848735823216664) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362477613) (lf 9371810767442782191646) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092016033906830) (lf 6272523563778688778248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130857723297968) (lf 1044936279357980728) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 3691241495) (lf 1008918479804039244) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091763) (lf 9298276011418640646208) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002143725928598) (lf 101164197019656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641107641) (lf 8707655927592038826022) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 106113677861009) (lf 1116976278524985368) (lf 106113677861009) (lf 106113677861009)) (node (lf 1024053) (lf 1044951121556996110) (lf 1024053) (lf 1024053)) (node (lf 1843423) (lf 134149814779916) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 129754184122416) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 134152767569976) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 94568603549726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516127) (lf 116010289201200) (lf 516127) (lf 516127)) (node (lf 1925351) (lf 6789149494732342476814) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3285391) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416781) (lf 116561655005256) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101460469257547055112) (lf 950360688390766642) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846250155) (lf 792723705108496420) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956877) (lf 13691805772) (lf 9731956877) (lf 9731956877)) (node (lf 1089971177462849698) (lf 1144019866924613672) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1745107) (lf 6124985639985762959368) (lf 1745107) (lf 1745107)) (node (lf 139104664576181) (lf 6789149506826970382372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462613) (lf 112159850332176) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136309) (lf 1004403881100640264) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711884953) (lf 6493920523659648335884) (lf 16711884953) (lf 16711884953)) (node (lf 8389501021) (lf 6567833617236861780010) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 126455045701766) (lf 13422362664) (lf 126455045701766) (lf 126455045701766)) (node (lf 139650796011678) (lf 950357388916310052) (lf 139650796011678) (lf 139650796011678)) (node (lf 7315693605) (lf 8781505941087655018510) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 123159530176596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214667) (lf 1044951124778221630) (lf 5302214667) (lf 5302214667)) (node (lf 16980484301) (lf 1071947981517602854) (lf 16980484301) (lf 16980484301))) (node (node (lf 6493974569610265067656) (lf 107212987236382) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852204085) (lf 7527136372163099492404) (lf 7852204085) (lf 7852204085)) (node (lf 9003002018649834406036) (lf 10738532360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 8707655926492527198244) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576584) (lf 9150359758868735950864) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279021593) (lf 1004393985764278284) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810587) (lf 8781397853597086302220) (lf 1810587) (lf 1810587)) (node (lf 140204310388927) (lf 7231979454286396899370) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 136350985551916) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 1004400584578973734) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 828750302298963988) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 918841536031588368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600043) (lf 7527046288075924013086) (lf 7449600043) (lf 7449600043)) (node (lf 15906480269) (lf 1071986468652433516) (lf 15906480269) (lf 15906480269)) (node (lf 17114718415) (lf 882802294725836848) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235077) (lf 819754099167117364) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476296319140) (lf 9371900852629469298742) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777863) (lf 91268592222216) (lf 1777863) (lf 1777863)) (node (lf 66528306077753) (lf 127554355527716) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014166282383) (lf 136349643374616) (lf 105014166282383) (lf 105014166282383)) (node (lf 1116998273120764056) (lf 122606285078542) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 8389369941) (lf 8707664920497642422284) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 8707691961886615994416) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 113261912113206) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 1062972119015325738) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 8707655917696434176020) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927820697673220230) (lf 13087522846) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477585) (lf 864790088797028392) (lf 4362477585) (lf 4362477585)) (node (lf 15101190345) (lf 720654014831771656) (lf 15101190345) (lf 15101190345)) (node (lf 16443662515) (lf 1044939577892864062) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282175639) (lf 1144052856904466556) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 9150593980134220103758) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 107761266884616) (lf 8120901717) (lf 8120901717)) (node (lf 9187586568371679461560) (lf 7010564480006927826982) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 864779649745617040) (lf 9150359763266782461976) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8389042221) (lf 9530138638) (lf 8389042221) (lf 8389042221)) (node (lf 1843297) (lf 738678309348737038) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 9002839868166017318962) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 130854635290686) (lf 1335429)) (node (lf 125905692565637) (lf 109961766567966) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341879) (lf 116010826072120) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 91268994875406) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 7315234829) (lf 139651399532616) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147973) (lf 1071972721737187378) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 1044925284241702948) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97317584773263) (lf 15033172003) (lf 97317584773263) (lf 97317584773263)) (node (lf 1482805) (lf 1117002666804314152) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9002677715489687502856) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 91270471270436) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88520954912905) (lf 136349106503696) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772715033) (lf 1044951121154342920) (lf 31339772715033) (lf 31339772715033)) (node (lf 761883) (lf 747685508469276684) (lf 761883) (lf 761883)) (node (lf 1139548161054703836) (lf 8560081977201117233194) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 15033172008) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047669808) (lf 1004407181514620964) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 107761669537806) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270329483274) (lf 3441023) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288686607) (lf 136354475212896) (lf 3288686607) (lf 3288686607)) (node (lf 8634004080183119200394) (lf 14966833214) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590573) (lf 801734202898137130) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 878307491057238046) (lf 12013707411) (lf 12013707411)) (node (lf 7852171285) (lf 9298023803242437673012) (lf 7852171285) (lf 7852171285)) (node (lf 974937) (lf 6567779555349635563528) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 8707664933691781955620) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 9298086833846011674640) (lf 10671579283) (lf 10671579283)) (node (lf 136901614297269) (lf 950360685840629772) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728715) (lf 6789167508031340363788) (lf 1728715) (lf 1728715)) (node (lf 1148553160883421374) (lf 104465013653546) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 7231862348606289805445) (lf 3490127) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728186064937) (lf 105565196386356) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734412161093) (lf 1004407181648838694) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 6789140490831622602772) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 13087473688) (lf 1171471) (lf 1171471)) (node (lf 7449403407) (lf 6715425577628246376478) (lf 7449403407) (lf 7449403407)) (node (lf 61028197523471) (lf 1099009165123027054) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960177) (lf 1098975076840013872) (lf 16040960177) (lf 16040960177))) (node (node (lf 954846693886673028) (lf 1008913531129298998) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 7600959383852160712768) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 6789194527430081380360) (lf 2023635) (lf 2023635)) (node (lf 113643491687329514818043960) (lf 6494019617145101828134) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191210140627843072142) (lf 6641539518842936737816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 417819) (lf 1004393985898496014) (lf 417819) (lf 417819)) (node (lf 16980386013) (lf 101164465455116) (lf 16980386013) (lf 16980386013)) (node (lf 3326221) (lf 8707718983484380266544) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416811) (lf 138550679928886) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302198343) (lf 950357389721616432) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915977) (lf 6789203541226405904404) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187857) (lf 11544059948) (lf 1187857) (lf 1187857)) (node (lf 11215908654132547092496) (lf 1116991671687872552) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101190289) (lf 6493893499862860808200) (lf 15101190289) (lf 15101190289)) (node (lf 2007157) (lf 12751994942) (lf 2007157) (lf 2007157))) (node (node (lf 12282224791) (lf 7379382255796850196496) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322675) (lf 950337595827666952) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288921) (lf 130851011411976) (lf 6510288921) (lf 6510288921)) (node (lf 8523849851) (lf 7010591501604692099110) (lf 8523849851) (lf 8523849851))) (node (node (lf 8265006124671624741008) (lf 9371765728147973521432) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 532543) (lf 950350790772703252) (lf 532543) (lf 532543)) (node (lf 193520556818524) (lf 801728704132038670) (lf 193520556818524) (lf 193520556818524)) (node (lf 3473695) (lf 8707718984583891894322) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 134153572876356) (lf 1335431)) (node (lf 1026919682161262724) (lf 123155906297886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140200686117047) (lf 127558315409512) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990819) (lf 6789194530728616263694) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 136353133035596) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564270277) (lf 950367285863284792) (lf 14564270277) (lf 14564270277)) (node (lf 110016824868412175078228012) (lf 765703206855852070) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 97316510998665) (lf 16643981347) (lf 97316510998665) (lf 97316510998665)) (node (lf 3557187621) (lf 1144037459110920232) (lf 3557187621) (lf 3557187621)) (node (lf 102762974726248130400632852) (lf 765699906710355976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 7231889378995314442276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007061) (lf 7084261372214724771856) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542169) (lf 1098994316682887176) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007691) (lf 10738565132) (lf 1007691) (lf 1007691)) (node (lf 1139548161054703836) (lf 8560090984400371990570) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630683653) (lf 3375433) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 98967589650476) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288670369) (lf 1062965521542905892) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443613413) (lf 129751902421006) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 878285499884830736) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449485351) (lf 139654620758136) (lf 7449485351) (lf 7449485351)) (node (lf 12249052438445024641036) (lf 1098994320709419076) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 1044928582776586282) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 107214463729704) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 9150449851752004452406) (lf 99517816152213) (lf 99517816152213)) (node (lf 679959) (lf 8781388844198808289288) (lf 679959) (lf 679959)) (node (lf 16712130743) (lf 8560118002699601379364) (lf 16712130743) (lf 16712130743))) (node (node (lf 10551960965571011592206) (lf 98966247473176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288703129) (lf 1044951121422778380) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 93467883945996) (lf 1663131) (lf 1663131)) (node (lf 3318163) (lf 130853293113386) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3473749) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 1071979318001647654) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 6789149498030877360148) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301854223) (lf 878300893584719896) (lf 5301854223) (lf 5301854223)) (node (lf 11142328850567661928462) (lf 7379562407478526738462) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 12322920488879339913230) (lf 5239505895649074839560) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1941737) (lf 1044932980823097394) (lf 1941737) (lf 1941737))) (node (node (lf 954862087250813060) (lf 1135014321366990912) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93694038668630720082395158) (lf 8265096213702441074752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826967) (lf 7010564463514253410312) (lf 1826967) (lf 1826967)) (node (lf 136905775554745) (lf 93469628776486) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 123705863954585) (lf 810731499300388888) (lf 123705863954585) (lf 123705863954585)) (node (lf 532533) (lf 1004403881503293454) (lf 532533) (lf 532533)) (node (lf 794719) (lf 107761535320076) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 107763951239216) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110510650499207) (lf 3211625) (lf 110510650499207) (lf 110510650499207)) (node (lf 3020251149) (lf 113262583201856) (lf 3020251149) (lf 3020251149)) (node (lf 15503843527) (lf 1004407182319927344) (lf 15503843527) (lf 15503843527)) (node (lf 1117020816129425608) (lf 101165002326036) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 26939175837705) (lf 13087703092) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460881) (lf 1116992771199516712) (lf 12953460881) (lf 12953460881)) (node (lf 1843405) (lf 7231763262812585050120) (lf 1843405) (lf 1843405)) (node (lf 68727329169461) (lf 1071984265401319528) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301641) (lf 9371630615761105649680) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 950349690455752712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 6124958620587021942796) (lf 15101272277) (lf 15101272277)) (node (lf 17114833147) (lf 8781505954281794551846) (lf 17114833147) (lf 17114833147))) (node (node (lf 417827) (lf 9150485864056349065240) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 950367283447365652) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 1071944681774759950) (lf 876645) (lf 876645)) (node (lf 3309861) (lf 8560145035292481929272) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 8781695115361749106744) (lf 155653)) (node (lf 1351717) (lf 9150539907251877609496) (lf 1351717) (lf 1351717)) (node (lf 516151) (lf 14161182740) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 8707601871202370748430) (lf 1990885) (lf 1990885))) (node (node (lf 684626317392527492) (lf 3244397) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416805) (lf 139650862661696) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 1098994319367241776) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 134150351650836) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 13423108168) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617462112403) (lf 954868679756480552) (lf 100617462112403) (lf 100617462112403)) (node (lf 1843345) (lf 78074452492296) (lf 1843345) (lf 1843345)) (node (lf 136905641320661) (lf 16375873652) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 84628054252196339615170568) (lf 100065222246416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558581) (lf 1004399483054063624) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272217) (lf 78074720927756) (lf 15101272217) (lf 15101272217)) (node (lf 1144052860663513322) (lf 8781713119864653971494) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 1335443) (lf 3350935) (lf 134156257230956) (lf 1335443)) (node (lf 127005875298439) (lf 12080021544) (lf 127005875298439) (lf 127005875298439)) (node (lf 1144019871287656606) (lf 1004393987374891044) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7047258149) (lf 8560117990604973473806) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 792728653582860428) (lf 136353267253326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15638012041) (lf 1098994319904112696) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639725) (lf 882796797167697958) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10805715081) (lf 16912449603) (lf 10805715081) (lf 10805715081)) (node (lf 64324987412501) (lf 8265096202707324796972) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 1044923083607834632) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 6789194542823244169252) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7969714099905612644488) (lf 7379472327789397770256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953443865) (lf 122606285062156) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643)) (node (lf 14093884496544365527102) (lf 8560118005998136262698) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 113261241024556) (lf 31339370061861) (lf 31339370061861)) (node (lf 869299194036617376) (lf 14966620196) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369543845) (lf 765699907515662356) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 878301992559493136) (lf 112711552835717) (lf 112711552835717)) (node (lf 2886000655) (lf 927828389891735582) (lf 2886000655) (lf 2886000655)) (node (lf 15906480325) (lf 1099005866588143720) (lf 15906480325) (lf 15906480325)) (node (lf 16040943823) (lf 801737501433020464) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108257235091) (lf 109964249595944) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 9371873831031705026614) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038938879508502) (lf 7010510420318724866056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 8781505953182282924068) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521357615255) (lf 113259898847256) (lf 88521357615255) (lf 88521357615255)) (node (lf 1116998273120780468) (lf 14161117196) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321741) (lf 9002803818478277361676) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 8781451916583824146480) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 1053936882281627786) (lf 105565330604086) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125908377182341) (lf 1004403883382341674) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 93468420816916) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955783) (lf 954870333587488792) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288702993) (lf 9150512888952648220702) (lf 3288702993) (lf 3288702993)) (node (lf 13893214409) (lf 6493884492663606050824) (lf 13893214409) (lf 13893214409)) (node (lf 7852679219) (lf 1071957877122252856) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 1008922877850550356) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 8265096218100487585864) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 8560145008904202862600) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 8781442903887011250214) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 123705863905425) (lf 1143997876691861528) (lf 123705863905425) (lf 123705863905425)) (node (lf 1024045) (lf 1044957718626762766) (lf 1024045) (lf 1024045)) (node (lf 1827023) (lf 720657313769357326) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 130853695766576) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 9002893917958615629886) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 98966650126366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1040447) (lf 122607358967856) (lf 1040447) (lf 1040447)) (node (lf 1990887) (lf 8560036925811680657422) (lf 1990887) (lf 1990887))) (node (node (lf 900803498022609030) (lf 3482023) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3020201997) (lf 123158724870216) (lf 3020201997) (lf 3020201997)) (node (lf 12101532535098123534344) (lf 950367285460631602) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15772246187) (lf 801730904363253796) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417992841) (lf 13826023502) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929043885775664726162) (lf 918844280247222312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728707) (lf 6789068426640514777096) (lf 1728707) (lf 1728707)) (node (lf 139104933028069) (lf 7010510435711887654948) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88520954929289) (lf 113259361976336) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953558569) (lf 950363984107126792) (lf 35737953558569) (lf 35737953558569)) (node (lf 9150593986187708924056) (lf 8707529812508821061644) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 14020088513050675347548) (lf 6789194546121779052586) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 13690830888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581121) (lf 950360687451242532) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 9002866869972572291086) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693858444) (lf 136353669906516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15772262603) (lf 1044957721847988286) (lf 15772262603) (lf 15772262603)) (node (lf 16980484269) (lf 1098969579281874982) (lf 16980484269) (lf 16980484269))) (node (node (lf 3422724115) (lf 878296495940796446) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 7600923348458071916596) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 6125057697579801018376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 96768029491236) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161560200) (lf 9371765723749927010320) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 94300641436780481776779288) (lf 950356287794053132) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1827019) (lf 91268860657676) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 8560145027595900534826) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 138550008840236) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 950360687585460262) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1044923084413141012) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401546) (lf 1008913528579162128) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449436175) (lf 7600833264370896437278) (lf 7449436175) (lf 7449436175)) (node (lf 130305886822541) (lf 1099008065611399276) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983758) (lf 1044931881311469616) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136316053) (lf 878301994975412276) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098979476296319124) (lf 9371954895824997842998) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023641) (lf 6494019600652427411464) (lf 2023641) (lf 2023641)) (node (lf 13872496543863466164312) (lf 129753378816036) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191075032088930599054) (lf 138548666662936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516147) (lf 950349690858405902) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 97865930522636) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 101166881374256) (lf 3195149) (lf 3195149)))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131685) (lf 116560447045686) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 1071979318270083114) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751456828358694338600) (lf 8781442893991406600212) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927828394321764490) (lf 1335336) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 26941055115281) (lf 918833285130780712) (lf 26941055115281) (lf 26941055115281)) (node (lf 1695945) (lf 6051171642093026263048) (lf 1695945) (lf 1695945)) (node (lf 16577880243) (lf 1062953976402378814) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 83572547584016) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 9150593983432754987092) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 8781695088973470040072) (lf 5973385241) (lf 5973385241)) (node (lf 1121531562716496056) (lf 8560090982201348735014) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1008894837821472912) (lf 7600869289869380583448) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1423205656265392172) (lf 14161133582) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 1585320401457348696) (lf 747685508603494414) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359007) (lf 101167015591986) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 134153170223166) (lf 1597573)) (node (lf 810742502000967812) (lf 112160789856286) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823216672799) (lf 122607895838776) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 8707628892800135020558) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292645) (lf 113263388508236) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 1098994319501459506) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944845590572) (lf 1062939682751217700) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10805715087) (lf 15033720928) (lf 10805715087) (lf 10805715087)) (node (lf 3825639475) (lf 1135017065582231592) (lf 3825639475) (lf 3825639475)) (node (lf 64327135043605) (lf 81372987424776) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 6494019616045590200356) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 101715631349909) (lf 138548129792016) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136297) (lf 1044957718224109576) (lf 66524279136297) (lf 66524279136297)) (node (lf 680011) (lf 765699906978791436) (lf 680011) (lf 680011)) (node (lf 139105000128748) (lf 8707655929791062081578) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 16643981352) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389105) (lf 950367284521107492) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 8781695092272004923406) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3473791) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449485355) (lf 138553498501216) (lf 7449485355) (lf 7449485355)) (node (lf 1679437) (lf 1044951125180874820) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 828755800662409258) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 918841536971112478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 8265069185507607035956) (lf 101716973740197) (lf 101716973740197)) (node (lf 729111) (lf 6789140484234552836104) (lf 729111) (lf 729111)) (node (lf 16712130803) (lf 9002812838871671652388) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671579275) (lf 86871619387416) (lf 10671579275) (lf 10671579275)) (node (lf 106115288719513) (lf 950363984375562252) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 7010528436916257636364) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 107763548586026) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 109963242962996) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 1044951123167608870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 9002749779680795328532) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080514063) (lf 878288798956634136) (lf 2080514063) (lf 2080514063)) (node (lf 7449600015) (lf 7600869293167915466782) (lf 7449600015) (lf 7449600015)) (node (lf 12322920488879339946054) (lf 15973736558) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1958121) (lf 11812470832) (lf 1958121) (lf 1958121))) (node (node (lf 954862087250813074) (lf 954870336271843392) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772796967) (lf 7822338327135587500096) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 7010555456314998652936) (lf 1728663) (lf 1728663)) (node (lf 13872496543862660726840) (lf 6567806593440074252326) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191210140077751713934) (lf 7379409281792660979736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1007667) (lf 1004396184921784334) (lf 1007667) (lf 1007667)) (node (lf 14832804045) (lf 8707718963693170966540) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 8781505959779352690736) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3020251173) (lf 139650191573046) (lf 3020251173) (lf 3020251173)) (node (lf 13893181639) (lf 950360688256548912) (lf 13893181639) (lf 13893181639)) (node (lf 16712016101) (lf 7010564470111323176980) (lf 16712016101) (lf 16712016101))) (node (node (lf 9346855575561) (lf 11543273516) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766673) (lf 1144013269854748712) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695889) (lf 6567680476157833232392) (lf 1695889) (lf 1695889)) (node (lf 68727597867093) (lf 1044942876427747396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 7600743184681767469072) (lf 12282159239) (lf 12282159239)) (node (lf 135802505322663) (lf 1004380791356112904) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 134149546344456) (lf 8120901705) (lf 8120901705)) (node (lf 1024123) (lf 8560118003799113007142) (lf 1024123) (lf 1024123))) (node (node (lf 1008911880453030032) (lf 7600959361861928157208) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4362592287) (lf 950356288330924052) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818520) (lf 828750301896310798) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490079) (lf 104465550524466) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3227961) (lf 129757942218856) (lf 1597575)) (node (lf 8412526040113556504708) (lf 136350046027806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117023) (lf 129757338665068) (lf 140200686117023) (lf 140200686117023)) (node (lf 8929278100447367282850) (lf 7010555459613533536270) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 138552156323916) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 1044951124375568440) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944442740780) (lf 792724804620124198) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 9731940489) (lf 16644333688) (lf 9731940489) (lf 9731940489)) (node (lf 3557187605) (lf 7379508371979579588652) (lf 3557187605) (lf 3557187605)) (node (lf 119311307415701) (lf 792721504474628104) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664330421) (lf 8560054952304818077732) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715631349897) (lf 9150296708473952649232) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023605) (lf 14161084424) (lf 66524816023605) (lf 66524816023605)) (node (lf 614427) (lf 6272631652368769122316) (lf 614427) (lf 614427)) (node (lf 139104597410012) (lf 8707664936990316838954) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 100067101294636) (lf 57727649128487) (lf 57727649128487)) (node (lf 869299194036617376) (lf 1062972118612672548) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676933) (lf 130851414065166) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 10939924496) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228259855) (lf 139654889193596) (lf 4228259855) (lf 4228259855)) (node (lf 12249124496039062568972) (lf 14161576004) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735147) (lf 1062942981286101034) (lf 8523735147) (lf 8523735147))) (node (node (lf 10182836929063844724740) (lf 100066497314856) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322573477) (lf 9371810780636921724982) (lf 134702322573477) (lf 134702322573477)) (node (lf 778263) (lf 90169080578056) (lf 778263) (lf 778263)) (node (lf 17114783987) (lf 9002839860469435924516) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399830) (lf 100065759117336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 136902151184565) (lf 1062965519932293132) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056347) (lf 6789194529629104635916) (lf 2056347) (lf 2056347)) (node (lf 3350935) (lf 134151828045866) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 368683) (lf 123157382692916) (lf 368683) (lf 368683)) (node (lf 125908377215173) (lf 1098994318696153126) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 7231871355800711905300) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 878301993096364056) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328850567259275278) (lf 7600923336363444011038) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 100949364644899552838074382) (lf 5460866824533992112136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906709681) (lf 1071954578587369522) (lf 15906709681) (lf 15906709681))) (node (node (lf 1237015) (lf 1144021520621748288) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9150539929242110165056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023623) (lf 8560090965708674318344) (lf 2023623) (lf 2023623)) (node (lf 136905775456441) (lf 6789194543922755797030) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 106113677910161) (lf 819738698689347608) (lf 106113677910161) (lf 106113677910161)) (node (lf 532525) (lf 950363984509779982) (lf 532525) (lf 532525)) (node (lf 778319) (lf 127552744914956) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 8707908134668730171440) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110511187370119) (lf 3309929) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234859) (lf 116561118134336) (lf 7315234859) (lf 7315234859)) (node (lf 13893165191) (lf 950367285326413872) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 104463537258516) (lf 1925227) (lf 1925227))) (node (node (lf 1224988445433233416) (lf 12215148598) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105564995944592) (lf 1135007169977434152) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101173905) (lf 8559928836122088685576) (lf 15101173905) (lf 15101173905)) (node (lf 112434676557187077582389300) (lf 1099005863165591656) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 31337759285257) (lf 86871082516496) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 1004392885984198664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 6272532573176966791180) (lf 14564368585) (lf 14564368585)) (node (lf 16980599027) (lf 104464745218086) (lf 16980599027) (lf 16980599027))) (node (node (lf 1351843) (lf 8265060162915189489688) (lf 1351843) (lf 1351843)) (node (lf 69823350956087) (lf 1044951121959649300) (lf 69823350956087) (lf 69823350956087)) (node (lf 942183) (lf 10738581518) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 104465953177656) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 127555697705016) (lf 155655)) (node (lf 29140078370853) (lf 9150593950447406153752) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 122606687879206) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 90169483231246) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3309933) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288702989) (lf 112163608428616) (lf 3288702989) (lf 3288702989)) (node (lf 57729259970569) (lf 14161412144) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 747687708834709540) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520417992845) (lf 13423370312) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602945179827) (lf 1116998268757737512) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008919579920498832) (lf 720657313366704136) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 136905641320629) (lf 6494001601647080685604) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330573028832560988168) (lf 105562780467216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813353) (lf 950357387037261832) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885001) (lf 6124985642184786214924) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 129753513033766) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 100066766635142) (lf 12214255656) (lf 100066766635142) (lf 100066766635142)) (node (lf 139650863194270) (lf 1004396186398179364) (lf 139650863194270) (lf 139650863194270)) (node (lf 7852630117) (lf 8781478919489890746382) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907620) (lf 138552290541646) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262138234951729288) (lf 14161477688) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980484325) (lf 1044926383753330726) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456905) (lf 16913031292) (lf 11879456905) (lf 11879456905)) (node (lf 3825639461) (lf 9372062976718496792620) (lf 3825639461) (lf 3825639461)) (node (lf 9003002018649834406084) (lf 1062937482117349384) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 7010555471708161441828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7969822190145161576596) (lf 7527046280379342618640) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524816023593) (lf 1004392886252634124) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 90169349013516) (lf 1810635) (lf 1810635)) (node (lf 14093884494345342271550) (lf 8781478934883053535274) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 116559775957036) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115221553312) (lf 1004399485067329574) (lf 106115221553312) (lf 106115221553312)) (node (lf 9003074085041038983332) (lf 792721505279934484) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774698310208405636) (lf 878307490117713936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449436199) (lf 1008893184392364062) (lf 7449436199) (lf 7449436199)) (node (lf 13758931085) (lf 15570985064) (lf 13758931085) (lf 13758931085)) (node (lf 17114718439) (lf 828759099197292592) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283283) (lf 810742501865848876) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 8265096208204882935862) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 8560036922513145774088) (lf 1777875) (lf 1777875)) (node (lf 9372063017957968363702) (lf 104464611000356) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88521357615247) (lf 116558433779736) (lf 88521357615247) (lf 88521357615247)) (node (lf 1116994424628740248) (lf 14966423564) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8389402717) (lf 96766418878476) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 97868346441776) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 1053936882281627786) (lf 109963377180726) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670172896167502018) (lf 1004407181917274154) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500509225) (lf 6567833605142233874452) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 711647915559436422) (lf 1008913529116033048) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477609) (lf 9298086841542593069086) (lf 4362477609) (lf 4362477609)) (node (lf 1695949) (lf 76974940848136) (lf 1695949) (lf 1695949)) (node (lf 16577896691) (lf 1098979474886524984) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671562903) (lf 1135030264486920288) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 9150593976835685220424) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 8781505937789120135176) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521933496) (lf 96768163708966) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123708011454617) (lf 7822194189957278826520) (lf 123708011454617) (lf 123708011454617)) (node (lf 8389140533) (lf 1071979316391034894) (lf 8389140533) (lf 8389140533)) (node (lf 2089183) (lf 6493920524759159963662) (lf 2089183) (lf 2089183)) (node (lf 3473689) (lf 134152230699056) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 127556100358206) (lf 1138821)) (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 116010423418930) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 8707610878401625505806) (lf 1892547) (lf 1892547))) (node (node (lf 900803498022609028) (lf 3178869) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7315234853) (lf 136352864600136) (lf 7315234853) (lf 7315234853)) (node (lf 12101532535098123517960) (lf 1044951123972915250) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9224444023324234301610) (lf 828752502127525924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316511015049) (lf 14228414548) (lf 97316511015049) (lf 97316511015049)) (node (lf 1089970077883973778) (lf 927851479636181032) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1990867) (lf 7231790284410349322248) (lf 1990867) (lf 1990867)) (node (lf 139104933028053) (lf 8560036937906308562980) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101715631349911) (lf 116557896908816) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953558553) (lf 1004407179635572744) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 81373255860236) (lf 761931) (lf 761931)) (node (lf 139105067245805) (lf 7010555475006696325162) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 13825065000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592313) (lf 1004403882979688484) (lf 4362592313) (lf 4362592313)) (node (lf 7852564517) (lf 104463134605326) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288686631) (lf 138552693194836) (lf 3288686631) (lf 3288686631)) (node (lf 15772278987) (lf 1071979319612260414) (lf 15772278987) (lf 15772278987)) (node (lf 15906480301) (lf 11141382182) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 10134659219) (lf 10134659219)) (node (lf 3557072917) (lf 7822284277342989189172) (lf 3557072917) (lf 3557072917)) (node (lf 9003002017000365523092) (lf 6272631650169745866760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 6789203550022498926628) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 9150485859658302554128) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 1004399483322499084) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 6494019602851450667020) (lf 2056415) (lf 2056415)) (node (lf 1148555360443547838) (lf 8707718980185845383210) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 139649520484396) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 1004403883113906214) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 1098966279941685268) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 1144021517400522768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228177935) (lf 8264916051025648255006) (lf 4228177935) (lf 4228177935)) (node (lf 8707854107422429315212) (lf 15839420524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960233) (lf 1062946279820984368) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136283269) (lf 954870335466537012) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 9298276005921082507318) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777815) (lf 7010528434717234380808) (lf 1777815) (lf 1777815)) (node (lf 13872496543863466164280) (lf 130852890460196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516139) (lf 1004392886386851854) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 8560117989505461846028) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 7231979457584931782704) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3473761) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288703019) (lf 123157516910646) (lf 3288703019) (lf 3288703019)) (node (lf 8412670172895966150788) (lf 14161362986) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016103) (lf 9002803822876323872788) (lf 16712016103) (lf 16712016103))) (node (node (lf 927828394321764486) (lf 1597480) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416605713) (lf 927840484519739432) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893181585) (lf 6124958618387998687240) (lf 13893181585) (lf 13893181585)) (node (lf 16846315699) (lf 1071961175657136190) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 5829855753602429288464) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 950336496316022792) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 127552476479496) (lf 6510288969) (lf 6510288969)) (node (lf 1121530463204868280) (lf 8781451911086266007590) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1008911880453079192) (lf 8264952076524132401176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564735) (lf 14966439950) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 765699907113009166) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408159) (lf 7231979458684443410482) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 129755526299716) (lf 1138823)) (node (lf 1026919682631049378) (lf 113260301500446) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341855) (lf 122608298491966) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 8781415869095107444750) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 116561923440716) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 14161428530) (lf 13490512009) (lf 13490512009)) (node (lf 13429720636300764741676) (lf 1098968479770247204) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11879456911) (lf 15033172035) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579237) (lf 1144024264971190312) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 738678308946083848) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641074869) (lf 6567806592340562624548) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119307817394325) (lf 139647641436176) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279136281) (lf 1062965519663857672) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007699) (lf 792721504743063564) (lf 1007699) (lf 1007699)) (node (lf 139105000128732) (lf 9002803834970951778346) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 16912449576) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691389089) (lf 1044951123033391140) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638241477) (lf 127552879132686) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270329483268) (lf 3506559) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228259879) (lf 139653010145376) (lf 4228259879) (lf 4228259879)) (node (lf 59928551661581) (lf 1062965523690389572) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 855777398426681386) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 7379562420672666271798) (lf 101716973740181) (lf 101716973740181)) (node (lf 680007) (lf 7010501413119470108680) (lf 680007) (lf 680007)) (node (lf 17114800375) (lf 97867541135396) (lf 17114800375) (lf 17114800375))) (node (node (lf 86871821664394) (lf 10200875032) (lf 86871821664394) (lf 86871821664394)) (node (lf 136902151184567) (lf 1004407179904008204) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728667) (lf 8707628891700623392780) (lf 1728667) (lf 1728667)) (node (lf 3195139) (lf 127554758180906) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 112162266251316) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 1044957720237375526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 90169885884436) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 107212584583192) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142328842870677880846) (lf 7600878300367170224158) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 12322848423038629232654) (lf 16376291444) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040927409) (lf 828760198708920370) (lf 16040927409) (lf 16040927409))) (node (node (lf 7822230218758660702340) (lf 1008913531800387648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 9298077853035035983936) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 8560081958509419560968) (lf 1827015) (lf 1827015)) (node (lf 13872496542763149099064) (lf 7010528451209908797478) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88521357598865) (lf 9150296712871999160344) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228276267) (lf 950357387439915022) (lf 4228276267) (lf 4228276267)) (node (lf 16980353237) (lf 104463000387596) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 104465416306736) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 109964048269376) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 1004403883784994864) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899593) (lf 97866467393556) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 26939175854093) (lf 13087637548) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460909) (lf 864791188308672552) (lf 12953460909) (lf 12953460909)) (node (lf 1679561) (lf 6789041405042750504968) (lf 1679561) (lf 1679561)) (node (lf 68727597867061) (lf 13154648132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6715326495144419672198) (lf 9150269686876188377104) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 950340894362599432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 720654015100207116) (lf 5973286937) (lf 5973286937)) (node (lf 8523833459) (lf 101166210285606) (lf 8523833459) (lf 8523833459))) (node (node (lf 303139) (lf 7822320290746845429784) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 950357387842568212) (lf 8523358271) (lf 8523358271)) (node (lf 15101304993) (lf 855771899660582926) (lf 15101304993) (lf 15101304993)) (node (lf 3522847) (lf 129754318340146) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 130857453863016) (lf 1204363)) (node (lf 1368103) (lf 138549069316126) (lf 1368103) (lf 1368103)) (node (lf 140200551833759) (lf 1728672) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315726437) (lf 8781442890692871716878) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3473785) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 139651667968076) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 1044957721445335096) (lf 13490495625) (lf 13490495625)) (node (lf 16980484331) (lf 801732003874881574) (lf 16980484331) (lf 16980484331))) (node (node (lf 97317584773261) (lf 16643981379) (lf 97317584773261) (lf 97317584773261)) (node (lf 7852171315) (lf 9150395803058917769260) (lf 7852171315) (lf 7852171315)) (node (lf 134704738771093) (lf 801728703729385480) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618513108) (lf 8707628904894762926116) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 119309428072601) (lf 9297870661063897497616) (lf 119309428072601) (lf 119309428072601)) (node (lf 31339638497305) (lf 14966390792) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007643) (lf 6493992581253686394892) (lf 1007643) (lf 1007643)) (node (lf 2089087) (lf 8781451913285289263146) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 105564659515436) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624272048) (lf 1071972720797663268) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676901) (lf 134149948997646) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 13087408144) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449600049) (lf 810734797835272222) (lf 7449600049) (lf 7449600049)) (node (lf 12249124504285601153036) (lf 1062977069569114216) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523735143) (lf 1071950180540858410) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182981059645083369476) (lf 107214597963816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702322573461) (lf 9298059833138968330294) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 6494001586253917896712) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 101166076067876) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399822) (lf 105563317338136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 136901614280857) (lf 1062972117002059788) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956932425629850) (lf 7231916387398939181068) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 6789203556619568693296) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 129204227498123) (lf 136351522422836) (lf 129204227498123) (lf 129204227498123)) (node (lf 117111478853765) (lf 14161330214) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 8707610881700160389140) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 878307490654584856) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 7822284265248361283614) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 720652915320127496) (lf 16040714383) (lf 16040714383)) (node (lf 1941681) (lf 1098976176351641650) (lf 1941681) (lf 1941681))) (node (node (lf 2080579607) (lf 918844288233209928) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 9298113881832055013440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630359) (lf 97865662087176) (lf 1630359) (lf 1630359)) (node (lf 136905641238745) (lf 7010555472807673069606) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123705863954577) (lf 864774695634141208) (lf 123705863954577) (lf 123705863954577)) (node (lf 1024065) (lf 1004407180038225934) (lf 1024065) (lf 1024065)) (node (lf 1040479) (lf 9003074034455920082956) (lf 1040479) (lf 1040479)) (node (lf 3293461) (lf 127555160834096) (lf 3293461) (lf 3293461)))) (node (node (node (lf 84122371432581) (lf 3342697) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964941) (lf 123158187999296) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 1044957720908464176) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 107762072190996) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225005488064806924) (lf 13087719478) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1466419) (lf 1144014369366392872) (lf 1466419) (lf 1466419)) (node (lf 1679505) (lf 8707502788712033533960) (lf 1679505) (lf 1679505)) (node (lf 112434676543674628493180980) (lf 15570567272) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10330428896601853558792) (lf 9664004112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651826838) (lf 1004393985495842824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 6493893502061884063756) (lf 16711885013) (lf 16711885013)) (node (lf 16980599019) (lf 107763280150566) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368227) (lf 8265069170114444247064) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 1062965520469164052) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 6272631653468280750094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 8560172056890246201400) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155659) (lf 3506479) (lf 129754720993336) (lf 155659)) (node (lf 88253503491431971867082756) (lf 10603528222) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 122606956314666) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 6494001589552452780046) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3342701) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315267629) (lf 113263120072776) (lf 7315267629) (lf 7315267629)) (node (lf 12101532535098123534404) (lf 14966718512) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040943787) (lf 765702107344224292) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015053) (lf 13691543628) (lf 97316511015053) (lf 97316511015053)) (node (lf 819754100241744018) (lf 1135012667535654952) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 696403) (lf 6051198663690790535176) (lf 696403) (lf 696403)) (node (lf 139104664576213) (lf 6567788577942053109796) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330573028832560971784) (lf 109960827043856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 950360685572194312) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564270233) (lf 6272559594774731063308) (lf 14564270233) (lf 14564270233)) (node (lf 8389566573) (lf 134151559610406) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126456052375714) (lf 12885426216) (lf 126456052375714) (lf 126456052375714)) (node (lf 1144019871287656606) (lf 1004399484933111844) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693637) (lf 101164599672846) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 139651802185806) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302231115) (lf 14966784056) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 1062940782262845478) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 17047249022) (lf 11879587985) (lf 11879587985)) (node (lf 3825639445) (lf 7084369478396991160372) (lf 3825639445) (lf 3825639445)) (node (lf 8117540287063797563540) (lf 1098966279136378888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040562678857908) (lf 8560081973902582349860) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7969822186296669536392) (lf 7600833256674315042832) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023577) (lf 950350790235832332) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056413) (lf 6494001588452941152268) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 101166478721066) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 123156845821996) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 950357389050527782) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 801728704534691860) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 900827137522073616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228210703) (lf 1144001175226744862) (lf 4228210703) (lf 4228210703)) (node (lf 14832738445) (lf 15571083368) (lf 14832738445) (lf 14832738445)) (node (lf 16040911055) (lf 855780696961564720) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516071190661) (lf 819749701120606252) (lf 99516071190661) (lf 99516071190661)) (node (lf 828761849185206420) (lf 9150539923744552026166) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827033) (lf 8781397851398063046664) (lf 1827033) (lf 1827033)) (node (lf 2039929) (lf 8781695104366632828964) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282395) (lf 123155503644696) (lf 105014166282395) (lf 105014166282395)) (node (lf 1116998273120780440) (lf 950340894765252622) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241820749) (lf 7010564465713276665868) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 8560118009296671146032) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128654337392778) (lf 112162400469046) (lf 128654337392778) (lf 128654337392778)) (node (lf 7822338331541218279556) (lf 1044957720505810986) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282196222757368004648) (lf 6789194534027151147028) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7600770206283894702214) (lf 1144021517937393688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288670225) (lf 8265096195010743402526) (lf 3288670225) (lf 3288670225)) (node (lf 13893214353) (lf 5460875831733246869512) (lf 13893214353) (lf 13893214353)) (node (lf 16846332147) (lf 12349341752) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893319) (lf 1144037463741677664) (lf 10268893319) (lf 10268893319)) (node (lf 105015777091735) (lf 9298113888429124780108) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 104462731952136) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521802424) (lf 6789203551122010554406) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 123708011454609) (lf 8264916047727113371672) (lf 123708011454609) (lf 123708011454609)) (node (lf 8389140525) (lf 1098994317085540366) (lf 8389140525) (lf 8389140525)) (node (lf 1826975) (lf 8781316789903305113614) (lf 1826975) (lf 1826975)) (node (lf 3490073) (lf 7231952437086679138354) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 129755123646526) (lf 1204357)) (node (lf 125906229502117) (lf 105563719991326) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 122607493185586) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 8781397854696597929998) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 138551887888456) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 1062965522482430002) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 855774099891798052) (lf 1941613) (lf 1941613))) (node (node (lf 9731956873) (lf 14228676692) (lf 9731956873) (lf 9731956873)) (node (lf 1089971177395601554) (lf 1008916274136809512) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 8707529810309797806088) (lf 1728659) (lf 1728659)) (node (lf 139104933028021) (lf 8781397866791225835556) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715094462601) (lf 123154966773776) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023607) (lf 950367282642059272) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 738678309214519308) (lf 1007709) (lf 1007709)) (node (lf 139104664527069) (lf 7231916403891613597738) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 14227767336) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362543153) (lf 950363985986175012) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 8781532962685419290638) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259883) (lf 139652204838996) (lf 4228259883) (lf 4228259883)) (node (lf 13893197963) (lf 14161526846) (lf 13893197963) (lf 13893197963)) (node (lf 139104127590605) (lf 792727003643379754) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10403094675) (lf 878301993499017246) (lf 10403094675) (lf 10403094675)) (node (lf 7852171301) (lf 9150449850652492824628) (lf 7852171301) (lf 7852171301)) (node (lf 729159) (lf 6493992579054663139336) (lf 729159) (lf 729159)) (node (lf 8523800691) (lf 7010564478907416199204) (lf 8523800691) (lf 8523800691))) (node (node (lf 253979) (lf 9150512881256066826256) (lf 253979) (lf 253979)) (node (lf 101717107974297) (lf 950357387305697292) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 6567806579146423091212) (lf 1826971) (lf 1826971)) (node (lf 1148555359906676926) (lf 8781505956480817807402) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061833) (lf 100067638165556) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 950363986120392742) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 10738630676) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891648401540) (lf 10939990040) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600039) (lf 9371720695450234617886) (lf 7449600039) (lf 7449600039)) (node (lf 1695823) (lf 15839518828) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 1071953479075741744) (lf 1958125) (lf 1958125))) (node (node (lf 810731505810817156) (lf 878307492667850806) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296204436) (lf 9372062982216054931510) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728711) (lf 93467615510536) (lf 1728711) (lf 1728711)) (node (lf 13872496543863466033208) (lf 134151425392676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8191210140627843104910) (lf 711652306692849688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 417835) (lf 950350790370050062) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 8707691942095406694412) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 8560145030894435418160) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131661) (lf 136351656640566) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 14966669354) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 96766955749396) (lf 15638257865) (lf 15638257865))) (node (node (lf 927828394254614662) (lf 11543085091) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416572945) (lf 1008905279020367912) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843407) (lf 6272532570977943535624) (lf 1843407) (lf 1843407)) (node (lf 9224480056519836713138) (lf 1098982773421408318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546503) (lf 684626310882066448) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841239) (lf 1004379691844468744) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 129751499767816) (lf 8120967257) (lf 8120967257)) (node (lf 2056315) (lf 97867675353126) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453079184) (lf 9371756720948718764056) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362592311) (lf 950349691261059092) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 792721504877281294) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440927) (lf 8560145031993947045938) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 130855037943876) (lf 1204359)) (node (lf 1026915284114751620) (lf 116558836432926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691372703) (lf 127557510103144) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 93468018163726) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 123158993305676) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 1004407182856798264) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845393964) (lf 11007164452) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 88520417976457) (lf 15033983072) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579221) (lf 1135019264605519912) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 747685508200841224) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 7010528450110397169700) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094446217) (lf 6346391609265000529936) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542185) (lf 1071972718918615048) (lf 35737953542185) (lf 35737953542185)) (node (lf 679963) (lf 1044923083876270092) (lf 679963) (lf 679963)) (node (lf 139105000063196) (lf 96768432144426) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 17046683688) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691323553) (lf 1044957720103157796) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241445) (lf 8781713106670514438158) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3539327) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288653839) (lf 138555109113976) (lf 3288653839) (lf 3288653839)) (node (lf 12249124504285601153092) (lf 1071972722945146948) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298226494919463764140) (lf 882798996190953514) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46730922074131) (lf 1144021518340046878) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702591025331) (lf 7822284278442500816950) (lf 134702591025331) (lf 134702591025331)) (node (lf 974931) (lf 8560027915313891016712) (lf 974931) (lf 974931)) (node (lf 16712130791) (lf 7010591500505180471332) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 950367282910494732) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056395) (lf 9002776796880513089548) (lf 2056395) (lf 2056395)) (node (lf 3227907) (lf 129753781469226) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678582280) (lf 113261777895476) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 97926681115943859833552900) (lf 1062965521677123622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 6494001592850987663380) (lf 16577847527) (lf 16577847527))) (node (node (lf 5301739535) (lf 878296495538143256) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567661961230) (lf 9371765731446508404766) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 12322920488879339945998) (lf 16376389748) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1958065) (lf 855781796473192498) (lf 1958065) (lf 1958065))) (node (node (lf 954862087049461892) (lf 1135012670153392192) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307680295) (lf 9298086860234290741312) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 96766150443016) (lf 2023647) (lf 2023647)) (node (lf 136905775554793) (lf 8781415882289246978086) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 106113677910169) (lf 9371657641756916432920) (lf 106113677910169) (lf 106113677910169)) (node (lf 11585104751532353863706) (lf 950360685974847502) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 16980353229) (lf 8707745985290935238668) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 8707746005082144538672) (lf 3457297) (lf 3457297)))) (node (node (node (lf 84122371432583) (lf 3195235) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964965) (lf 112163071557696) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 950363986791481392) (lf 13490512007) (lf 13490512007)) (node (lf 16712016073) (lf 9002839851673342902292) (lf 16712016073) (lf 16712016073))) (node (node (lf 26939175854089) (lf 12080930868) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 900819985864507432) (lf 11879686289) (lf 11879686289)) (node (lf 13758963857) (lf 7010402333927667777544) (lf 13758963857) (lf 13758963857)) (node (lf 66528305913909) (lf 1062977066146562152) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 9297843639466133225488) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 122606285029384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 6051171644292049518604) (lf 8120901657) (lf 8120901657)) (node (lf 1040507) (lf 8560145025396877279270) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 8265042148516679974936) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 950360686377500692) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714764448) (lf 1044923084010487822) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227941) (lf 134152364916786) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335435) (lf 3277117) (lf 134155988795496) (lf 1335435)) (node (lf 3691323431) (lf 139648580960286) (lf 3691323431) (lf 3691323431)) (node (lf 105565935550622) (lf 1826976) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852597349) (lf 96766553096206) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 116562057658446) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 1062965522885083192) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 828753601639153702) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715085) (lf 16644595832) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 9371756731943835041836) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 828750301493657608) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 93469494558756) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 119309428007049) (lf 1116971880478474256) (lf 119309428007049) (lf 119309428007049)) (node (lf 66524279119913) (lf 1004380791624548364) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608356753915930) (lf 6567779557548658819084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902529118) (lf 97867943788586) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 109962706092076) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115624272032) (lf 1071979317867429924) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443547845) (lf 738678309751390228) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 107212047712272) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485327) (lf 864777994169024542) (lf 7449485327) (lf 7449485327)) (node (lf 12249124504285601103884) (lf 1062977070374420584) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8523735119) (lf 1098971778305130538) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182981059645284720644) (lf 105564055535656) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973625493) (lf 8265069186607118663734) (lf 101716973625493) (lf 101716973625493)) (node (lf 581655) (lf 6567788562548890320904) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 8560145024297365651492) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777367054) (lf 109961363914776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 136902151184537) (lf 1071979316256817164) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810525) (lf 8560081960708442816524) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 7010564485504485965872) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 94569476931722) (lf 138550545711156) (lf 94569476931722) (lf 94569476931722)) (node (lf 125908377247941) (lf 14966636582) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 8781397857995132813332) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124972175) (lf 900827138058944536) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288703017) (lf 9150449838557864919070) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 6124949611188743929864) (lf 131405532684431) (lf 131405532684431)) (node (lf 1908913) (lf 11946688562) (lf 1908913) (lf 1908913))) (node (node (lf 3691192343) (lf 1008916280780783688) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 9371900858127027437632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023575) (lf 8560117987306438590472) (lf 2023575) (lf 2023575)) (node (lf 136905641238713) (lf 8560081975002093977638) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123708011454623) (lf 900803493189976088) (lf 123708011454623) (lf 123708011454623)) (node (lf 434221) (lf 950367283044712462) (lf 434221) (lf 434221)) (node (lf 778271) (lf 129751768203276) (lf 778271) (lf 778271)) (node (lf 3375385) (lf 9003074054247129382960) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187370117) (lf 3178861) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288703013) (lf 136352327729216) (lf 3288703013) (lf 3288703013)) (node (lf 8486430125394151096454) (lf 1062965522348212272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 129752305074196) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225005488064806920) (lf 12886237248) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 3691421747) (lf 918839882200645672) (lf 3691421747) (lf 3691421747)) (node (lf 1843401) (lf 8781289765007005958152) (lf 1843401) (lf 1843401)) (node (lf 112434676557187076642734132) (lf 15839002732) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10330573011789929414664) (lf 94567664025616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 1004396184519131144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 8707502790911056789516) (lf 14564368537) (lf 14564368537)) (node (lf 17114816755) (lf 8781695105466144456742) (lf 17114816755) (lf 17114816755))) (node (node (lf 1400995) (lf 9298086838244058185752) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 1071972719723921428) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 6493992582353198022670) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 107764488110136) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p33901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43e444a485d915a21742a151778e761cfc30d50ef8b3a43ba294c57f0a5145d6378874ea2e70c64746482b905a20aa8b8c8b3109f222c427516f8ef21eb28b6c06d030945ae38d91698baa1e5289ec5df082644f28b3c40f2055252e3968389129545961dc84448bdf1e8487d85eea2c7100c7785161878e3b9a8afc14b0a51457604d8026a2b71dc487751558ce6455430d51598a7e05fa8abc06d02fd452e2ee87312295455634e877d0f21454e31b8214a2a3179c20b915100ae07428a8c5e7082e441485e81b1004d44f63b8913d205517b62b685eca29f17542945117904a20a445688710fd621bc88b81baa1531424854514d8bd6057443981bb0feb20b43fa514b88221e828a4c32f1e69451e3f7835d228b226c40a514390d6450644d87e2a27f1cdc399861aa27b06ac877513b904a20a445688710fd621bc0dd85910bdd431e86388aaa2730ba476951378bca106c0e685bb0f59441e2ec81af0bda219c456815d0812441a884d1090fd544d62b885d9035e447c0dd51338f021dfc30d5131808a053c00e80cca25f14343bf86eea25b17642f6512b8a12174c29451298a1214a2893c4590a4944962848524a24721c4437512182620c1a88fd041030143ae0ae90ea811b355c045c08b0016023288ec5d10f29435e33990d6a2370e3421851198bbe034c0df51178a6617ba88ac7050e26186a888c7350bca1c0438587792221444e2ef8409037544463d5910f8d821b1430d510d8b120692885c38706b9437e2ee90dea21322b443351078fd606ea882c5e7082e05c40e650df8bde219c45687eb1156437a881c58921a943b62f090eca20306cc06d81caa1c315ac28390e0903320b440c50ff90de21c441450e38b0a19dc3b54857a1c6215a87ec771205a43bc87dc86721f322b445550f78bae1aa43cb50f58bba1cc41fd87a0a1e7219c81650f1830a0c9c0bf50ef8bba1cc420987a0a1db15f42e685f6a1bb178486e48a79152229a875c5df07e606bc0dd50e990ae20ee454883aa1b716241df90daa1cf141c2b2851921cb413c81650e3915222ba870c5190302215c45487e0a1bf06ec2a087a0a1bb160486750db83ae05940d250d98c9e1eaa86bc7350bca19b430d87810d821eaa86ac1690349434e380870b0c351fce43887f2a1a31ce43b350cf8ba217da866c55f0ecd432e3a7886f10e2227a864c7eb218f22b441250c582d21d041bc50c38bca1cd43d650c18e2a42fe2be8766a17b06cc0e650bb8ba6116429350b9874e15dc0c25071813241c285bc65f0cba158285ac7410f59429e85186e9004a186a115c1fd0cbe08aa82ac1fd20aa0dac2b0865f214d41560fe822707861cdc82a46158c2a182402d8228a167227c3f3c8710fcd0a6e04c80c484cb1a0c04c829b04c9033e05085bc8197032c00680cea1631a0c13050ab840242aa857c63f0e3d42b632a908a903f222440f50ab82620cf483a50a98b9a14a2853c0650451429604f826288af111c25a8456a147080419b86e9061520d64328834a14304c484fc045029d427614a809904bd19fe33f869888ef11dc0134455888e144c22a509b84021824308822d002e0c3a84cc201002a0074116860b061d425e04880f5015542562bd85608457019411550558cbe15823b6c04d20a91d963b2854b0ed9424e2eb8794a12322b444a47b58f6a0022847c6890b79228e4498882901f228c40747e9830a1f063e087e88f731bf409e87b91121192633e864910ff1a4c43ac5fd10fe228c43a47938f26169c3cd446d889211b2846c0650ac1223e444888ea117017c11447cb8f9622944045089844a089c00a860904cd41ce00b8156910f07ec83947bb8f76221a3fec8a30ff9137e0fd804f0c860862030c44b00c2137c32c847ea10f07ec32086e90436003c185508383f6421c10b85ff0c02420a843c00b001a08a43048262a10b1a0c13150578892013c32184688fbb1124027864308d51ee63dc87dc800b07e411f835320ae001418050838452005413150818166221644287cf90ca1f3a83fc7cd112620c283ec1fb009e190c10b507b91061fde44987f6a0f318a401b820aa0ef1a2c0518264a0eb1ba418650738c821ba4186800f043541c63438262a0df1f4c836c8ad0fd503b631d879081d703ac00a80eca0d71ba419d872293b70e941c783a713b541a604f868304cd20fe32d86810d951efe39587530f7b10c444c889b104d060e44e889f0f7a1efc41f87e7091614fc0c15067913a4196445883ea0c7178428485790ac1418611d822f1a6d2ed62f085810bed2ece5d98bb50ac1417e3448262a0bb40d40e9905b8366009a82cc47508ee08b282bc64b0441415622485230c7e11b2829c587034d41462c381a8a09f21a4826c8a910ad12e625384b8895f12bc27048518f7e214229dc5410a761e82825c6ed0619412669e8d51047e3552823c68704cd41162ef857702ba0e9c0df9043830a41063f588ad0fbd40fe1db903d8b1206a281dc5df035e1ddc0de90398f4206ae3f98871116906860d5854d034140de0508264a06b05ac0d881d28d431a84357861aa0671a8c358861a92970bfc1ae49498e361c5c4a589490c3540c62bb83950e9d40be1fc902aa05b17642b285c10bdd40ae0b081baa053170c813c5d90bd715c42f5409b812e026c2de502582620c2a104c1f50411) (ReplayFast.packedGroup 6 0x7d410340099126002240dc893103517f645285fc8f6b22943da482f914a20ba430c8a51101211e44588468faf222c3eb4801911620022a1c89b0a85217e44d88988f6f22a43db4845915221122cfc8ad0b3d200e45688029047208c43e4837904620da3e3c8650f8d1f6e44487da8bfb21dc2fe459f90c2167a3dbc8630b3d150e42f854280131edc004525b8e5646963bb81af23494966325822183ee088292bc1610377177c0dd5255803a0c32893c57b0ba6449a929c16503991e962ee87a4a0631cb4818502f8bbe40ba22dc5d508b543662f290d8a3e716248f952078b0e481a85ec5e72179440e1db9102a243080489050cf8bca433a852c1ff2149422e0fe908aa0e307fc838506983fe41a2835c64120d541d61009074910f0cec44350878676421a82cc1fd20b1417e0ff905e895f178c257504b8402412a823c1ff208d086e0fd821a843307ec10c446588921192235c44908d51bbe28686eea06f07fc81b41338a1e04ca10ac1fb0429085e0fd8216842707ec109422d83fa08b212fc1ff04bd17de2f085f6845307f4114422783fa089a112c1fd044914b6284852c8a4f1424293452b8a1214aa258c44d0961119e224846688d31124234447f889611fa133c1ff04cd09860ff826084c707fc13144e18bc613823d9c5e50f651eae2f287aa8f5f17943d7430d84020c32187c201061d0c2e100830a860f0804183430984020c22812c201204940fe0b4903e83a3179c0e841cb8bce072a0e6c5e70399073e2f381ce8f5b17943d647b18bca1ec2928c7792185464e20c919284cb07fc13250ad83fa42b283bc1ff20ed420e1499082a06b179c81a524f82c6068a926c6630ec9492e3b38765236e1ccc8aa52498b0a19dc3b452478f021dfc36290d7222a1d920e9c5e703a5491623a8560a48706e42cd84d4a483057c91fc5710bd717640c291430bd548f62b8902d0fd221ca89ac15d226948ee33b8762a47344040135237a2f21d3a91ac123011548ce0af835e88b7142438b845aa1b31cfc86c52318e2e1c1c887522f8ef242d2916c69d22ed48ae32886788f371a9438c879aa453178c2398560a44f10442f751df903a1fb2880c5e72201125e24b85609147144c6414831914620c241dc4710972122441d884490e31cd41de886f8ece1dac38290d68fc717642f5886f10d621c444d889f0fc6477a8c0d1810ea1477e2bb83a900e219948ef522587261cb43a75223881617ba8c8c3af02964642910c5df02ba06ea8a9c1fb22a5487e3878766892b1254045521d80e2410a90dd0c70861486609a9128a42f14cc3f552158efa1dec30d52138b5216ec3cc483d913620f2908d14302f9483e30d90d30e661d8a904c6a5241148363bc90f6a41701c44d151dfa3be0612904c69d0c35481e0b281d50102068a902c3f70861480e2f287ab0d9e1e5a900c7090e32443a8ffc753112a22ae45685dd11561e828fec5e1219d20464498810a3f722b4455914aa3f31aa43c951f78e721c3c1d88766a2971ddc8a550dfa1be47d62998531207147368e68762a3e71ce41db876aa3e30ef43b251ef8362416a8d0c5dd0eee1cac3a991a11129476603791d8a3db15bc3bb840d21bd47ae1c991e98e5a1d4a8f3c2e7043e3a6a8f2c66500de1144246515f8afe457a85ac5e7083a42d28f1c8491071467e3bb85dd233d02fe05f80268a2f141c28b51e18bc217dc28181e8a30f177c8c347eb8bbe10c44128827115a226c3f588990376477e2a08752902b1fbc44d8815235947763409176a3b70e9421851d9a37603fc41e889b0fa9475e42487d2a29f15f48a751d583f60d228e9c7350ecd471e2288486a2d31c348b451af8692471c1a5519588021cac1d285df02ba15dc8d79194a29b177c8a6515f8e36457a8e8c6310c35473e0ae81808a5314242ea8528a39b1b343c951cb80d60612815c5df082640aa8e4c2551a75471e0258216a2cf177c8b351c58aba068a416ce6f03263f2a3ecc82d0fb1351e8a087d49a7335ac69c82351a8d21264568848a10b00f4062418783fe42120bec1870a6605f28e1c411235947062e891838bc207648c1512f8ec644bc86b51bfa282209a8a7c509229d46f6299853106bd449e2849126a177142485d51bb8cca15cc03791b988e2122a866c54d219946de39b866d0ec514962eb879088b7116c29251b585ca0ffc218514f8e1a453a8d8c2d11c3d457e28485d522bd036e0b285e703aa072c0d481a501b646c2824cf5f04aa41228d9c2e71eb946c60a0917ea3570e948d551af915a209444a87df08621d4c1298184a35b087c1af51ab85ca10c28d4c8b3100b222c40251a78a12457a8d2c40d2073177481c43778aee0dda8d1d1810e9d468645688ab233d05160a68145004d467e20587a0a33b15742ad8378a3371bc43c951998b7213328cbc143004d432e2b7902d0dee432a2f7c5d90b8a1dc42f751958fd622ac0dd859d0f410dde0c090b30e9d0dd61ba855f06ed40e681c81baa3271d048b7519182d2463e2bf81a4a2df17948b7518d882e0ecc21f518b875a10fa8c4c5070de614628c3c1bb2193432421851858bc2460a26ec4dd01d5460e2c185f6a0a302048285181a09a225a8bfc07d00ee009a8bec2f9088945461d981a9034a00fc8a8481d915220728bdc50708a21452409c8ad102542468488812a2f3)) (q (ReplayFast.packedGroup 6 0x25fc50489b7148a05742b584ff147e01b427f8a3f09f213bc5208a4308a2035423892cea22f4b0426c4b23870e43824f2ca3d16462914523933d232629344f28a490e5640b443390f9222d4cce1d090caa22f464c8cf8a4c93cb4cf45238a450b8226dc4f283b50e72438c51f936b2666282403685ed082e21a4435904d107a45049bf8a390272445a9bfc70f087a4dde9bb8792a6d74cf48c98a4d136e291452389e526d64b6a8e5c3a923954df604c8262a6f740b495ad2b510cd4de640987dea6ef1b6c3b252d1889a16f2591c9e5147a26dc5228a4714964cf49bb8a4d205a21ac42f8b2314921bcc395874f07522882591c9b7148e40b4434904d25a228e41d6886720da1ce48718a3f26f22c8c9998a0900da105c045936ea6f34b6c4db5377949610643a087b107c228e41d686d708794cf65238a45136e279451d85c126ee4cf49995377a5d64dae836886726d54b7e37a92dea6eb10247165373a6a644b29b8c06f01fd4dbe2058d66a6db0b9c6ab5119882a44629b5c5c122594da683688670bd94d969b28184a6cf44248165365a6b61f7a9b1c72b10f94d863bc873524a21eac21a91d30ed61e5c38587010c9e4d029afc15d0ee21cac957535d8ee21cc495752278e62489a9add06d25d54d6639c91d308321dac3d687b10e26193c8995357876a1eb43d891d30ed61e043bf864f0c66186a9aac40f22314d4e20281af10ce41b492b5351835e4d3e20481bca69b205c8a287f321df22c487750df835e10343bb90dea697011c10d53498e561d3a9a3d03114914d1631c8722a68718e49a0c6810c354cfe03583a9247d4ba606a92e909ad4cf6510806b21ce28ea99dc0d503714ce6433906d222706bc8895337883244cc3d652db835e4b6a99ac40f14754cce4bf8b2383b628224f3c2451f9527964f389e50ae22c8a4f3c56b0aca279a998c06b21cd4cbe7ec85131cdd4cb689491250f220524995c63b08d14ca623f8560a4e70584939532781aa199a944c515251212fa98ac38126294c9602b80e8a647150c45852eda5da06e2990c63f08c94c7e44f931da24644b298dc6e70e3d4c660b38086a62f1aa4352846887130e243a7531580d206a2989c16903514c4690a8790a61f166425e530da24617c2916c6a524594c2e0248466a613157c0d2530781aa06f2982c47123d94c0e2e0856508a24a12980c05f04594bfe33291eaa5fb035c26a52fba5961e6297cc7350ed521be39a886ea5ef1de497ac7350f5549fe398927e88db190c23652f38abe06a2978c84f10d94bbe0b281a8a5db14fc26a46a18d421e62975c405035e495a974c59b03714b9e2bc9106a5cb113c3789124a5c7173c5da52e1883a073296fc3a10e9d4b7606a887ca5b7103491052d9809211a2959d2b311654b5e26991710f3d4aa68a092a8a5ab157c0e652d3907a122a8acc48d0916144c8ac52d18b9204e437c8518a59f122441e92a8a54b15d4378852d089e12349528488a59b14fc0c252cb8b6e1332964c741083a1eca8bad175225149ce0d79272a58f0214962c017029d4b0e3d687ab07da1ae40df84d72583213c3f852bfa42a16f288bc51902fe1bc429f9116a57b15043a751c3a386129295dc84921f24aea377c73d060a1bba95dc4d3257316643cf52b78b3a1e8295ad06d21f243be877902aa567213c26b52b18ee21cac3cf52af81a610540df81ab0f414ab600e814ea557182c38e50e9a1d21452954c7ef109a40ea953d297216640c2952c53f0e920612951c53f09114a863bb929f8e561e8294ec6bf0f4948663789218a3d30e548f4529ba36e48543ca529988a24a3294bc15f072a0612333c47109a917f633385fd10f14a560218466a5271fcc0df5291a42a43da947d06d10ce44b2946c5c10de6413e816904f0a2943ee87d912ca51745c42695289908e2162943c4d922e21e8a942c517209a21a4896528382d6009a940c72b24ff1dc43d0527d8842074293dc6b909b149e62b885f2a4ef01a424452758c7e11a2393c47109b11c8639386030e4149ce3bb8405207149c625384d4a4df166c26a526d82d604ca2cfc3d30b3d49ae3bc87aea4d31d043d6448389062172933c63508d149962bd9128a4c349843a5525fa4be0612931c04f0c86086a92fd14124bd498629e8486a4bf21ac2f9525da0da493643385f2a4871b24920c7790f5548c691887aaa3db129c26951e5a24a44a40a68468a387156c3b55155809a11a289dc70d0ec9445e926848aa227057488947c58c6a1192004c0090f991ed639c8768826f00ac09b80730f6a1f12883c5cd0bed439e1c89240a16300fc0218526a14f05cc844c05d0ac141e622f9124a0c312dc2698849108541763369154a077176c92148718b1221c24a4c5d9227522b62ec9116830715d40c148a98bce4172452c7071291226e0d791ec9133159c8f248938e62470a445c571220d22262e090e691030804853487d881a40ea2f6c5d90bd921de0ff908890cb07fc85844578c4e115a431c23920c107d60fa9078837b177c0de45f38bb217ca180c1f90601114e2238452841707d410544d58bb6135228cc5070a31145628385148be317642f847a18bba1e820e0c5df038106e62ef81b8837f177c0df47a38bba1e8a3cfc5dd0f3d1e9e2ee87a689b7176c26d44d98bb61362269c5db09a5135e2ed84d6840f) (q (ReplayFast.packedGroup 6 0x9e46e9545d84f60a446d94f2585f23c92a2dc1910105512e00c801b22ed3f463bc87af0da23c968b786b1114a10f4215877908820ee479287af0d023f44a22c63d288a085a7e8d44b14423f5413f8f449e4b1e5c3c985d506822794792827f050e3d02792cf25051a3f42a29c63d042d1ac63bc86b127d1512e11a823b1e493d561e58f54a7d70f2c7d846b1914a1ac49ee8341087a0a4c1e58947879e3ec2358c5d5114a0bf43bc87af22de4fac340878f0d625114a258946a7d71de43d782f5054a0aac99ec68727d53a860109176928f0d241a683b902a122968b7873b24a2464ca2988a50baa3a8430387230f261aac4a389449d431de43d786d7114a1754750945322de1cec928933d28b628e299ec6ab054a4cf43c9545b85fe464c51d53458fb221ca7c4c1d703993a868b7873b0ef21ebc7508fc1208e1aac01080990f26443c32082aa9d431de43d782f51f8122968b787790f5e1e5c340854b24a24d14076944b0f2a1cfc2a891930bca516c8ee8f890036008422685bd036a075c11688a505fe23f2452c73f114a3a8449c545b91ee464c17f88fa928f0bfc4a3545983ca47f2a2bc641042951566c982731b1d514e3bc87af04d23f048b7873f2326089ca2982ff0806096c7aa821f1445514e1ef8a4ea8a3011c1095443888210f40f083c4a3bb45bc2a587790f5e49449a2879701da47727c4c54b0ef217547c480ed8baa1c5c07691249f133e240109442a89f3cac6d282891e9551366cc8eff04fa3b021eac3d51d8140de81b85bca63f4c7c3a94fc18d0e09827c4c5d50ef245dc38b944d0f213cc61208f049d43100c10f8ea09b93297417f8a6e9b3f3e246cf827704ea37226cfcf3104fa367a7c4cf9b1e2a0a3c6d74f219f123c847e0826b1e613c8613882771e413e267cd8f8905063c52a21c54b288a512c8bb801b288551362a59423224a18eca25c023004a45daa24c63d0429511e0228156a88b00440099176a603196c9805443829e009c2248526a88315bc896543fa3f644b2a09c7790baa504aa1ec4d72877163489654398b8644b22c9c5930a85038607180e1004d50de04c80c6a86b15c403685f322864a5aa19c04b0a5950c6025804f0a4d50be116873f0cb61eca9d4c1610e5a15bc20991fb275244b28fdd1fb10cd4ad695a912ca85b15bc9b954138f2e504c3ca53a7823e371290cc85f2282486285dc57b224e42ec3788135274d50ae2e2912ca6b74d6c44a54298fe2213c3f785df01aa11c42a1859309a9509e2bb8180a43315dc818921903014e9e39693a6a8474494a1191288ddb40cc3cb46eb86121bb437587aca84b44a48928131284701340a751758e5a15dc97581af0fde447c42f813522e945e63b8874f22f21e7a98dd215263550862bd90baa83f10d4769541d85620afc75e541b856e3aa2a0cc4112515505e02280490a4d4a2e35f8471094e4a2c3d35415a42a1e5aa09c779245a48c282dd3fd03a2073c0b7905aa8231afc808540fa2ee1ec29dbc047276d503604a80e8a61f1e2c054930ea817180c18454098eee4e4aa03cec3079e3abaa02c09f208d500e9b39256a80318443914e3fa8020c6c71f54019c8e0cb474553a5a29620649d253ff8e6217ba9fec1b102d60732936c1b124d94fee2eb93f98d6a1e5a739c4031ce54fde33480730f8e21ea9fac7230c824fba9f9c03d018d4fc625384d6a7df0a949f6c2ab27d7026413353e98d561e5a9f3c94b27b64baa9ecc13927b1404e3799012a7cb17449a2d16f0ef21cec3ca93450f2d4a0e0b7928293eb15a42b989f4a7c7057c0ae8a0ca7c31cb43958a72a5ab4b542fb854b0a9a44da96ac5a90b4e106c96a93df88361eb28d1c6ab2335460637991a28a3315a48c08518a7bb1aac3c9501988a21bcc80c51a3a34614524a5c16112952c8e09c8b22a7b71fcc40b5117a22e0702944c5c708a24a2271fc3191c7d252e202894aa7b31724870511f82c2447c92b53d78806096c7d853d59bc23f941408f4ea7a7097c9e553d19092135a9e7c54d0bed4f3635582aaa7974f2c13f8273051636b29e5d3cb1b3a09e478953cb84da0a146cd4f959b8609e47ca53c980964f1e320821a969f100c2058b4ea77b15bc9de53c58d560a929e1c15d223e48829e0c06d247d4efe2c7912ca77b15a42bb8a00a777194c3288560a773170428c4a03940615c45b5533d8c821c8a8a4c63326793fde7fb831d22913fde7fb8f4ea7274e4c89653b78c7a0a8410d53b58bce17942144cd7999e1e1c66b451788a2145a715c0d31c554ece37a93b18ee248dc3d053afa63e1d3a4f8c72b0e5a27c25a5c72b0e5a2d2a9d6c0d519d14eae00682629647172459153a98b22163c81c4ff786323fda40cc819116d4e9e0af8376a74b101c4a553a3a06245e48a553a1890a3bd2674cd7519d203e46f7539f87524e1a9cec7ad0f5e1cec916910f27371c643c953998cca35b29aac16126a94dd60699374a72f034c7165395876a1ce487153939156219a9c8c66d0ec905661d4806b02f9054e0ac800f02a5482e035920aa71f106c21e538d90ce43e48cf4b2382be1be459152478e6a1eb492387b0a7171cac9c4c0d310f94e1e2058ffaa70b1604868c3b521a14d862e8858126c14e0e2018ffaa703011c062536b813e009a99ec6310f254b3e20d925093cb28f44f281e703be) (ReplayFast.packedGroup 6 0x52fe5f194bd996252ee2f285e715c1301e32d822690430d0461343eb87d602ac3e7882097c70bd46434bd9886e301a5b9cbd9179a092c1248be317da2dcaa3cc5570ab251e2a5cc05f044952de15e82ba97072e341298caa96fb2df46228b830466309a5becb7d045e08e45bd4b7d96fa091461154b58cfa1a52a59c5e10bce07b25c9cb9304aa092461b4b939726092c5bd54b1807e021aa57c65529310d6e1ad94b3296231d41188249295d52ce1ad8c27185a08dc1278c2317da2deaa58c22f048609146268bed171152be1ad8c4517da2e0aa56c05b0451521611382250caa016c5c9547380b6089263ecca7049e094411b8b9d198e317c5f6c05b158f1954114483f907e0a94a3d9473158520fe2f185e50d9a20fc561cac3158e308c1238c54958f08ec1178c369587309c63e82351889207e2d685a127d120365639485158610ac1348bed103e20341788c8697db2b1c2158269062217942f085e71462281c1f5949f146d2b0e2f185e701e22b0c5f654ab98460ae461f54a981ea0bc2a53c1eb05e610f2561c5e30bce2b0a5e9d4a717a60b4c63554a785920b1c5f254a58776487aa51c435183d49ce3989272958f289ca418ac71961526ea4d8c14a9433c543d1459f87a2167aa4fc5c521bd52761f88cb0a93717842f381eea93308a400d861a8447009c111837aa92f170486f549581b206f2a49c19b03d952462408469291f18041334ae187e210242058ae0a91b016ca45c65b045104362f185e7021a03aa110c05504412b1e2f285e707fe0ff4563548981e203aa5d4d47317512b0e06980d71585521e07880c6a90b51fc65882f5290717942f38424a903016c013547f8816179420485e7158d2fb60758beca8fb041c07554738bc617943439472a8f7178c2f286870c9e1b2aa3cc3ad06f951de0d381eca8eb17c42f9858d0a5e13526cfc3b10e2a367aa39c65b0d9551c632d908aa8df00cc10342bb8bc6179c15782bb18d62f9404f805f01dd0d6e1ad8c9d18ea091c616546d881206bca31546b8b121daa1adc35b18fa092c613435b8486094461b435986b615041ac54698b0a162404440ad806a114c83f80aca8cf00b41045465893a415aa31c0d524ba06f2a2fc6bf0f4551162c181e50349510e374830aa85f393c74b832b1dcd4fb62be85d50e1a449295fc5d7257d4f9624f8635008611aa6cfc589029644ac6cf852aa513159c94452bb8c6218e43b1409d825e027401351dd8ada50aa8ecc56d0be5192630e86489f4315b423886bf0be64aec4334f918a5e14fc896910903753d4e0b8841703b60742797c72d0cca1d42790d2f109a53c5645988b5109e448c269852f225901f62bf807d0292068a783d3ed04c1367e39c81690ed2069c440c0430c6a127c23446b1852e011c0664681843e10447b842c1a32649443bc916f0f5e1cec39f86b105821a043028021004a184c0098f070f2e1e4c2ea85d7110210f417a80cd042e098c1878d9e910318143918613004222047c883b9208e1b5c21584411e420a944f24d9f9b3e23d2783c7790d9e1eba6adc665144134de6ad8f391e1a08f469b4d5b9ab608c41248d449ab7357c1198f7291c3235446988e111be22e406a91d8858307fc0fd860704021ac48b7873b0ef21ebc92882c10d9a1e5c3c986d50baa3c841528fa10e4524ee0cb814e85831ac40ff820103f607f449d8d5b1e2a3cbc1608f069277464c49d840304021ac47f94d5b9ab607fc0fe8201046a3d4a6adc1ff040207f46ad4f6b8c7618fc3c94f319e62091c11d82531a553cc6798824d046a34f2340c7790d021ebc8b7873b285e4774a2f8f6b245a1e4a7cccf9927c93cc67988d2ea7cb3cac1458dc49f3309fc1428da49ed71de47b5843d088245bc2ad854b0f5e49448c987190c7e4f94a2183c5033612947cc4681a4a245bc3bc87af285e10f48ee94450d621cec8bb86810d0e1e4c15287231f420cdc790545fa292443aa22c73f0e763e443c98681206651127c8c64106821c8a78dc00f018d36fe6df826d04fe3c6a6dfcf2704e63e426d0d45f1b7e09fc6d0545f85160a1479351dd8ef217548b591dc9f331b242824f6b8bae1abc3cb4d5b9f323dac1608fee9a7f356c12682351a7d356e7b582331ab5512e7458e9d046a3b62a17c7790dae1eba7a9cf69079a3d4a7e8cf551e3e0a2c6dc4f5584f209cc6d24f25869e04c41874ea1a21e1eba452c8a504f20a2c78e48a59b6a09cc6d146b18ef21ebc7e886811e4a1ac48b79193114a512c750942f1ea922963bc87af1fa21a0479288a522d61ac417e916f0e7e464c38c863d069a0d241dc945f045a3d541319461801a00740a8545f8016005c0a84fd18d621de48c9916f0f5e229479287930e323a847e88f55879e3d527e8c73f044d3c961e586b122de1de43d78f251fa21a04a30945f288a1b347e7827f1e7d517ea2f8fd0a8c31de4452916b0d623e84a2fc7790da21eba7e8cfd122de1de43d786b10f2e22943c987191d42175c39d8dd328ba517c066801f221d517e8b7873b0ef21ebc008910ea8bb008400980cc9d4307fc3438ea104c53f4635887790f2e22942ea8f250f5e3e847e083cf0daa3eaa7d0c42b088210f41dc89e49e4b1ac445287790f5e464c7e887970f26175c7e08f250196374c51d8353079e3e841a08a21046a3c5a6e9d45d1f5a)))) (q (q (ReplayFast.packedGroup 6 0x1cec8998ea098a3142484a44d388e2134a02ec05d092611fa61fc4a720c130ee39683950ea130de0ea8165035244048bf4c2d894e199a613c50b0896162439a8560984b0fc4201894e98471c3c3c94c1f84520dea60dc5790b9a44925accb591a7209041268f0e982b173c2fb4c05877e1cd4a354be58892185c302857f0a4e44940a5871e8f071e0c2de4be3877e16248e94bd98ee217145e9c56f17a31cac9c94bcd8b761e5a5accd6b1efe08cc7a348639e622d644318f0d048a35125e4c3191a7d2efe2068bad8f422ea62a081ba974b0bcc2224ba380d648fa5cfc0130042031427e80cc8407080c14688a497271794285844b160b1d045824b7f881a4c1a5accf311aaa3c9c1198f5e967316248fb4b358afa149a590c5890a16112c39c8b0582d21582581c139121d2b7e9b381ba95bb04e47384ad982e20df256bc70f0b120ef48e94acd8e564cca55fc5cd0a4d148e291846a8d0b193c342861a9357036406989a69043178c2f085e7159a03645904559880a0e548ba455782c206e22aac7f5116e4a722a3c58f0b3a4532182cbad04ca0aee15d826d04fe309215dcc2704e631820f8c3051441043608682bb186e28f40f88bad0a8e309c139828d18c209946404547821a0aec61b8a3d03e22eb42a3826d050e30941328c3a8a8f0aec61b827f14790c16621827f190d0b3e618827f18f107c615d8c37147a043483e82cf060a0cfc1a08559042e180431e85470aaa07c46058287183507c62f085e7033607c22aac5e10bce524c2ab4547857630dc51e810d04c602642ab85a1057630dc51e810d1042151c293855519ae2d722acc547057641f42d08305067e149c61b8a3d021a17842f380470082155c0f683bd075e15642aac5e10bce07b41d783bd070230dc2f289ab150617042b285e70aaa2b7c95a8b389357178461b8a7c8aab15a439585550bce151c816886b10be1d4c33184a513564ea457a8665166926ae55f866515b115662f285e10bce2d7c5ac8add166e4ea45ad4305857630dc51e810d060a085c023804b008231f42abcc0b050a2e8a182c5ad0b4218f432086370f2a335c5f18b06859f0aec61b8a3d021a0b3a169cb0516061bcc58342cf990e09b463742cd880a26aa086c2bb059e0b341f694bb15ae0eb4a3c810d03fa155c2ac8379060a307ca3f82d316e60b1c6318c25049231a41258b7f18ce1854a3b42d3859e0b341f682bb29762b5c1d69479021a0b4c5e9410d821a51fc5c9908b215a17fc10b8b8895af102456b4b938bc6179c5bbc00b001a03ba167c2cd174a0b3c5c98b9f290610dc5bb947d17912dde5bb827917452dde15d8bc9182604345bb8a2104aa08f460c90ad18092e7e2f185e7173d2e4e16785e30bce2e4c5cfcbdd01d6044460a4b938866520a167c2cf059a0aec5cf8b9305962e966328bd929052e7e16782cd0da230b25c9cc6b04f209cc13d8bbf187e514c66442cf859a30dc15d8a3d059e10cc5c98cd3059631ba5c9c6d514422e7c5c982c318c608fc6334b9f984652345c44b9398be0b4e2f185e505a50b3e15d82cd0bc6179463282cf18620b2c1618cad18a20b4e32d82290d96002ca6142cf84060aec61b8a3d0bc6179416582c3195a314432d86d50d96288430a8c07075a2e22166c2bb10ca333c1678ba5183e0aec148828d05990b3e5d28c1f0576178c2f3809f214a03bca3e86010016085c5c942cd859a2f345cf908320e22f441678be4859b0b4c1668c5920e22ea262ccc3f210631625d2cba51961307e15d85e50bce2b3e204840b159d2b5e2f285e70806102c56b4bbd84be098400694c2974b17942f38c1f086e1092572c0d301ae2b925c9cb93174a0a345de547d8bc6179ca3e4c6984e60a3463450c78d1a186a410c5ad0b421e641a08820989b18241314821989a208264ec431218e1e9262ac2e114413136143827f187530de21585e50bce1094a4e4c2d98de09ec6674c23985a308c61b823118a9308e11f824b184530b66268c9d046a30b2a29c04728a5530e3008216904316b42d08c810f320a3441054c18132097aa5fc6372967011c10b549b8856526aa55c11101d5528e32a8226975b528c5d6827f1749528e1458285184d52161238281144151ee32a8365044d51de32a863129312f8e5f18c86994f06bc9104c978c6e31d263ec5e10ab2179c2a3947698eb010410b4b93851631d25c4cb93185a2e241268c9c98eb0a4461d4c498a262ab2622ca6b080e2aba5f1cca704a2331a5c6c0d517912e0e5c18c75184e08c46224b839706308c1218c4c970708dc1178c2c96f71b8c0958300907f1954406c05b04590aee4068be316f620fc11382250576195402d93b5170520fe41f8c7d06662dec5f1880d0bca179c5c68c4918a208ec15c82ad195632b4a3d8c6498930ad41e58c4885770af460382ba98fb203463e8be2971b528c2134b7b901a2f8c5bd83ad18f92dee5bd9485107e083c0fd8be3101a17942f384250aae15641bc94bb060a325c128824f19562e3430a94aea90b52145bdc3af16f552162ab855929060df25bdd4b3183d20fe5f182dd101a20fc5bd9485045e52aa0f8c11703e152164068be318be2deea5f8227044a195402d9485186e094c5bd5485848e0914a4254bf85ba0d6c1d68365297630c4123824529812f8e5f19483297d53066558bed1719) (ReplayFast.packedGroup 6 0x2a6a57dd3bf253d25de4bb83dd2aea556c4bb81af226a0f7490b918715f6199427f8b3caab744d41ee8a3505de4d86281899292ef25dc1d289ff87ba28d24bbd55f2ae60f74abe936121920574aad80d912ee13cc4ff557d87ba50828c3c3f902c2461a89ac3dd156644d42b7957b24ba4baaabdc3dd14e155d61c78a70a987011c04c82972986098aa10c2e5146944d689a83dd2aea4d9e1d28a34a0df41bc07f5135a26a0f741f989cb155a4d9c653513587ba508409a89cb074e0fcc89a542187ba0fcc4e58a35194e42e4836807110ce2a3c8149421153555e610f8eaca79f219c409906d279d55de3028026aaeb557cab9c3af1dcd55c6311820aa1ab0ebc86a4b7f835e2dfaa99c4512a664c1222ed417018d014622e90b1282e50c402853098ade1004395815d2612151cab7c8672ad240e2ab6c56f2855462609a85c9231155ae332874ca05f54f444a889f20da448c81795698b2244b2790c59908e23c82ab3c5c5275f15bc9d752bd8a664af2ab2c3dd14bd42be29390af22514f3e396838f279d558e1fe81bcaac33b4c69482451d2d557e1ee83d914bd1efe17287beaab30e941778430a79f0fe40b093ceaa6754ccaac555d88a25562aadc0d305d24322aacc5690b8e1452aabcdc51aae03cc70f55558e864912aa2c0d5094e5512a72c29729c9554e85881a6aaa318ec23252618ae64982aa7c7792a9b107c3d6554b8e321c2430d554986521d2a25bc847096d551e4318a20a19306bc1f990c9037955169bf81bea4c3145442c904d20ca225c93047bd8f7a1d3aaa1c68b096114e606a84a70b96177c0d783f30ee606f429a87ed0a721edaa22c2e928894c9e2539326a15315e485453078a7a47b2972c3a702ba4c1a23bc44b08ed1d5642f883d0eaa4b942435541904e10c229ac5df0a6954fe88787aaa7931d043d54535894e03549e481b90a6a1edc3f6553d8e5a0e3c3a7553b894e47a2a9cc73f0f6554de20a9280a79f06fc1af82b708614c1e17493cea28f41b487c9306a23f057488f92570636451aa9ac77927d154ce4278858aa63011ca6e552f865a3cea800c5b109c13ff630686170e8a4a9a3c1c6170c2611343c14dcda002373425a8ffcaa5b52b40d4552b80ae0392a94c37d06ea1cf4186446d809e11b2a93c66500de35b2a92c6cf0f55548e0368d28aa43022c694551f9ed611926a3cd4701fd547619f951b80960862792cf250691546604a80e4aa2f04c4186551598d6415c60d551382ba4abaa88c225044e018c85b550f8af242a493a8abeaa1b08a40318378aa17028c13344bf83f607fc15144bb8976163425f5509a6b640c2a83c31b1fd53ef618d8fbca4cf126c933550582620cd418551898ad24622a81c63d043154063418266a9ff0bd422254fd8a9615341bc54fb81aa1352166c40d059953e602b8082a9ef10649344afd8e5a1cac57e54f58c02184438e54f38c820a74a5954f187523b9a830c6bf20c153be1b6830ea6770dd41be816d06190dc60ae933a86df0dc41b78560a9db1d043d854eb8c7218ec29654e9894e1afc78a87a4a7a3129c06b93d0a9cf18f410d54e581320322a71c2e71c3d538617c8442a9bf10549d954dd8c8208629d9c72b2765536e3798e3ca9b341b49aa54d78c721c72877c7ef21dd0bf61ca872d10be4514818835d0de20bf41a554d59f2e09fc78f54d38fde45047bf54d18ef21e5aa67c2a50efa3c1aa66c72b28b131462f1847318a1532e23893c8a99315bc2e186f7209d531e23a8660a98b0bd421e54af883210f2a4ec40b2725526634f861aa92710349505485883210faa3fc26d1d810e263968388a8fb016c043504f88a2413aa3cc6410e3d4c3e45388450b961a4498754018c025002a3bc1fb068d473e2069408a287473c8a19026a8b716740de545982ba4692a22c3ff24364a029ecc00b001a03929e7c0d307fa43240df47bf880222ac29987bea42f06bc1f9921726c14f2625380d503724dfe96084d4a61341b487c9308a6c306bc1f99186a6670c341bf48ab8e5610042189187104a1674455530988024c1e94f859d24414b861fa921b18d142e61f9815d194e410485c52d59e5209cc7c94b3b8e5a1cac59d4b3196621bd43798b2c96632cc437b8b5c9c27380c1398e129f373e6c7d683cf1fe13e6e1e683cb1f354a9e225850b0ac1493e2bf8143249d4a6679e8fcb200a52146e84dc39b86144c6c452978c02182433c528d8a964c22942cd67201a09347a24d859b0a336c11c8d88a47f08040fe837aa38b15248e251e98a0e171c3db51cb921a243c013517991fa23ec01350e9a1d2121a3a6c74d0a621d528bad0f918d142763d2892fa2e24fc2496c92d125e009a84ac1cf03a216a49e745178b8e145a838c1fd2931418e0fe94ae9e5f0e4c79750618e5645e27c4c6f927b13dfe2bb91ca9e8f15dc9534f318ada4a6261dc57718753c3e01f945a94074ef45014ea187764dfa738c565251935ae2bb91e89a7f15dc94b4c278bca309a291c63f0a4534e60b28f888d6302643584cd78082084a4fac57713e9334e04f825e999f05c49704cc983fe427222bc03508ad32b62b285c125092afe2bc8abe9903160ca2c4c7d83be4b52635c3452791116e2bd845a98d31ddc633c3f5253d319683184ff00c1318e1d98169288931869b090dc98bf07949734c598e7e)) (q (ReplayFast.packedGroup 6 0x121e0d78486965701bc2454b2980da03fa593c7f120da213c433943b09a90b5e20482d696131eac3d686b907da1d4c0de85910b3644b497884d69603170c896886720da212441c4ae99092199a49fc74108321ec241cc4a70eab035497642d785c6096c16b47538fe241b442788672879121e069934e86cf13f4281848706ce29f223cc4790ac1121e1b38a7706ce49d42f4883916021d5424394c914f51236332839f0ea5121e2b78b29165a170c9818451225a04d4435885f107a2ba433284872b1e12323aac36714ee1d541b385c3127e15bc54192b514c524fe2b785c30bd22c04896893f24ea0d9c798875510d61de442f857f0baa12042b78a6307121bc4996493f86ce17a441c8a508eab0d9c53b85c30ade0d9c93a85e916023cc42ea8169107224fc5938b530ade170c896886b10be2c2433295490a7a1d52593cf310baa49d41b38ae90cca1d5423884f3165524fe2ea857f02d214242f2874117261584237893f14ee1d562b785c3225a1d54435493f8ef215fc2ea84810cca24fc918932c8eab20f42bf8755262a122a580c36714fa2c041b38a7706ce2c9c5414b378b8653a2593c72b0b8615bc8e74b0186ce29f41b392751602020453a4b0196020d9c53b4b0190723cc42b7877924ea0d9c3a38b0106a20f0c97987ab0d721b242808b3696030d9c3a38b011e621de43a087ab09e61ae45a885c30ade2c9a5a8c36714f12cde2e18b51164f03649f892f122592c065938af507860e7c773483986ce29f441c958d06ce29dc93a8f3122be2cdc034857306ce170c896886b107a2c042288b5e960315cc24693390cca13cc5804b5f8ae62d7c5a9c72b239d2cde1b38b3714ed2cee332877721712cde2b983670b8644b4435885f16a615cc2e1912d10d6217c93a8f3122be0d9c59b9303026a06841c083af16761d4c3328af4966f2cdc1d795b5034120e61b3883914f94bce2a592f2ab1f01a429e958f03414a3676c83cf1d7120e6ac6857324ea3cc41b3883914ee50e4435885f16a7461c5134839ab6e457cada81a100d24a343bc857309e61eac35c8a7908e220e4ac9848a907320e441e884910d64c145a955b7875e298aadac13514ee4c0c53d55b38e5a0e4c8b35549aa921d4a900c7792b3248043d555b18022008c0a755a38de24d22932c6f124c9560e894852d0af6415a62ccc590f592d4e8168b52a4eb49d41b389bd299a2a0a93ac3672b061d1c1e492751dcd560e281836714fa5634798877906ce45acac185c114f556361b3958cab0f3b0413d8efea4eb561c4de52179d2e08bc7565175826240be025815698ab2bac7734523809a148a57dc82915db448c8ec4aeb885e3b4a4f9c89515f6227a3f5d17510cd108e0b484228d43149c93a912886cf3cc44f986a107fa140c2b98367242e28c45128161205e2524378843127ba31521b3c6a113e60d9c2818a3123b2219c87c8c69146d0d9e1b381691e62140c35089f30ef21d0427987ab0d721b4c77e87eb07020e6c3a4923f1e0613f4ad18aed15d62bbcad7c47123b256b6433884923d9568e38c870911da443a3f5cee7075e0f6451147bf8cca3bf2350c6a113e6140c1d286650fd61efc55a47eb87fa0e94332857305ca1facad18430a3ff4c7441450b98e5647fa350cf3113e6199424087470ef23bf486c91490cf10d9e28195af06ce1a844da89c7139a1004ad391b48d430d9c4f990b914624c2451b43678a060d9a2c5c6ef0d410d9e2c58f3113e612043a395af09e630743bc85e51dce0f1c3a087ad0f560d9c1b286c50ac23ab4030847f1bf6005482382c31d81162e3a3858b07923b9c1cd83a5074e2762838c65b20e1162e798874713e612042c5871b0baa152cad655af874a0e9c4da50b980e242e2ad6c7792a4a1e424f9c50313e556ae6948e9704663ab2ad3c56f2b4d56a61c7839b149d01462c3814900a1569e412882915f743e48918afaab4b08040fe837e93e714044f955a39052164498e49f3ab2e27cc1d28a2893e727cc7988a8b07e606bc8af8a890b8222b421882e5145127ce28189f2a2df1c6c85450cfa19e152c8b755a18de242a2acfc135278527ce28089f2ab3b13ac4e152658baa4992acbc3d914a527ceacb8a8b205a219c836959b035e0fcc0de84f301b227caacdd02d10ce41b487555979516565c54455998ef2424aacbcf310baa26fc98483db152254d451f5595a0ca21b2798c977150213f479855938cca289aac7c3810ea5561635682f70555559e20a81bc9e63140c798533988e21222798d5852b1e25dc7988a7b14c61bcc39695670726289a798d3392b1e25dc53b89770e8e3cc43908b311e053cc64bb8169075e41447985339a67225dc4de51ada49e009a8b3c161081e46b240ac161081e20548b3558fa67225dcac289bd0ade50ac435885f2b1e56461f08a50ab1f46445138a63230e56362808a74ab1701140a841b990a61fd40dc55898fda444a99cd3390a065612ac3c3a9144d56164bb8a7c87ab0f5476f533992ee2a042bb933928553cc653d8f3114e9560e51387e313795606202914caaeb55d444f557f88325382abec8b110be1d2aab5c39f2ad555d6891956ca087057482181b8a29b17148a65573875a11128a1c5c52285556e2e2888aa5ff015c0135217874a0e3c51251878ae64bfa89ad27314e12cf65568a8f08a2) (q (ReplayFast.packedGroup 6 0x8a23c8c7790e6a54948888790accb435c3bf92f4acc70ef488652b789ae219a87dc56f21f631a229dc8250a7622b487c8531256d19463ca87650ece194490a418182be0e540c051f5a3ea2efc4335661a1621a82b2fc5cd2162543ab2ec7130c621d92b2dc0bb0186009ab2cc7350f6153aea75852d2252132c2bd92d8a18f142c28685b10b66431ab2bd6571c920ca47265657864e0cc4772565589361192b29c26904bd08ae2a683690455594609080caa0ab0da482a41f5851a07d2115c22b045a018c2b0541baca23b3ca0d8df8aca3594415f82d11d3559466f782b91bd5593e4bb8990ac9b00540068086ac970a6464b48a5802a0034041403b914a0a4413d8d9a806f00dc01d8e7c86031b8c180422186a60882afac1712bea59262dd81d2ac8f078c8c2516d8aea45b2b22c0f100da5482b21c41b0581590602b940cac7f06c40e5537f83ca461298cc0d907fa06f47c8937e9fd7059c0ea80dd03950f560d2931903410cae1ea8ef0863f09dc33f4315862a0cac18f8fea862b39e418a8e74827704ac09d563d846609147b25025a04a395418d8f34a04b0cb418c8e7488eb11d4252433d867a4092b1dc017003a03a2b18c00d2c6158e640995b2ac6f0a8ca8082aaac6b04bc0da56338b82170c54a5631813e5722b17c3e114b958b61f08a58ac0f1cb440a560391fa1014474531f8ade4c7a9a2c1e1174903f69a280fc8bf7580cb0342218ffa203c11085fb060158aea8182a70425586e8c6841b149e288cb0d9620ac53075c0b28735226d589e2c483bf013b06a40d28057007e0272abbc1fb2aee0862806cfd51ef608ec11c822f201a359c7a296258082588e31b8218ac43087c2018f7aac3f143c2848156ac3b1d2466a561b80be463411256199fba1d247f2518d83ae4632b02c6e90611155e0d78556a40b0ba4902551b868a546aa27c09f04cd469e00680e889175814a2741798aea14fc0bc848a9fd315fc8d34f3b8e3647e2799cf3b1e660c947f44f3b86260c6479d5617870a087c17f8f668fd71facb0ac56f0be5135e42490f909ad584e2bb83a70e9d568609a95a0a317105c8c5535788321d042be9356ac23087c16c55498e6e1ccc30d90d32a91583e36492f6ac1b43e442486bf260f4c1c3cf560b802a08a259ac5890ecd1c7e3928b350e3d02ae01880aaac130d04a6e4f239e463ce411d8f08ac0f3a2474682511d2127a61ce839f13d1581613f828d05163702b01d603048e090c77056039d96092c7624df7857e37dab00d0b7265157fe3bc911cabfb1cc41af55fb8d120982afcc5c30be157de284850d0e494a3e9479354abeb1d043d944d789b2135c29e92b8abe71cd45da85a70dae1eaaaf8c3b320a157362cb81c0aa171e948b884da993b1afc1ff82e919392d465a888672b9a542aaf7c1bf037a14fc2a0859b0b3a136c8b887a6abdb121422955eb8532539aaf4c3070612005c305822c9ca339dc1978e50abcf0efca3555e5877e16240b4903f22061ce48f990d121562fb41bd4c378d7254ca06dc3bd01b606c461b55e38d06429292ec3f3035e15bc92e9220abc34bac884956cabbf2f8c60287ad0f621ba43198684aa1b0dd4305873d2a19558e0d79562abbb05a4aecc7392bb1576e33b91f2abb30edc91f55d7a222566233ac6750ce244ca8fac1af0eee47d42f955cf837e06f4299956896a321248368b50a6e30bbc9b847538fe21d4c427852f09b1542e2f885f30b1a573aa7dc5c50be14ee6937886729f50b5e06982d6a0f31c442be90789e5f15cc797509b8aca4ee228ac5650a29145e2b385168d171a2ca85509986da426484d8266a4330e5490c51598aea456285dc395217550663989418a6b30eec9ac53378e824cda878c06d21e157561ce8ba2aba715b406a8b26ab8f15f4ae355d186761ba4392545b90ce1054a2d55c78e1a43425dfc1af21f241b43bb8bbeab1f0584ac7545ba0da516cae354fb81aa572c2f985910b1a14bc0de92c129f5573e29981b8a8b7034ca2d55cd8b2217c20dcc0d50372135a961c7ad07da035458485330a5e4b0c2cd9116964f11c459355cb8be249bc43353bf81b22c2281dc13911112ea64338b27109240ea4a4d06d21f21e8c3d2859d175114ee20088251052252487c9123277e14eaae4c2a72a060a8aae3d0f920da105429d9118ab8b219c2f855c18ce21daa588c4152b81267e4cf806d1621570e1c58430ab831dc4a2f9293116a14cc891942aa527517c45a80d9252556fe3b887a2ab6b1f7c8a0906d10d656d2aded2f109a956ee35f943cab730e44449556f80d655baadbd1230fe656d681385912441564e2b8815d08261cc495a85470b2240e2ac7c731207156362be912aa28715c48a1530da61a22d2873c07121cd55be1c88184aa9319cc3b2526f909241b406a81bf037a14fc93754e982ba06faa72c3bb08794dce2e19372a1ff43fc2f954c9a0da121a4f9c56f13e5451e2a3815d0ade1cac8a3956ea8ef011ca72543b81e6359a9e7c3fd23554d3e2e1932da51e121a98ac2e701fd4b4628592d09e633cc445a52f3a14e021a976c20128ed4ba635a8798a4bf15bc1fc816112924f3c2f945158b821452918c2ed05de28824b9c0d912e53cc689185f288c311842934b5fa00e09ec7d349b181b226c25a9c06d24bd2d4606a92e90a7e1362596c4092299) (ReplayFast.packedGroup 6 0x182c3a196ff861a0de2b7ec2f92d3d4b1e01f92c6adf717542be870d24955be60f0917c9c6700bc71956f7803600940ba92a6a3af10641be44d980da11c406b80ff23ae136233ac7350b0a19d43b556f59ee6091c7ad4f6786a2087c1c282ff2de23d9aa70c1e129c15bce39a966528d520ee228883aade3179460395110b664bd2b77ce85048e3a92b76c2451d095bae17c84409a8f087c6a356e786ca301ab71ca2109fe4bdc36990dd24a210d42c092f70e6a1d8c385870f042a0f041b285030dae022c4315651809a119a3b6c1970eda129237dc4130e621bea01cc0391471581e2b8956f82be55ba94dd3ed0e1a17547b5929aa7b7057cadc93db2231459e8b3943da7b64d52968c3410789447e1f08b1c9d7f089c603865d0f613ade0d796068e7f089c603873f24813ace0e881cf0abe16ec9ef4e43844e52e4112860d0016416a6a3c2ff08063da2589c021004a06d49684891886a0b02446d44928ae1e4a41ac1df1411203e03581af20851ff6a2b943304251bfe0ed8cce8dfb15c403582e701ae03fc3e987d7109221b4a1e46fb835e447a180c06d22da0ba406b8d46807304e452240058afe4492001c25b2dc61a3c1348e870dfe12045898eb700063acca268047050e3abc01c8213067e390a001c68f2dc63a1c37f848116263adc31396e71d7e09a4a268047297e0a1c1948787042e084c75c8eaf0bfe1d2401c8e4306723ac437186fb111a22443fe880f106a001474c86fd08a6000c01783011a320d4440646fd8d1e09a4a2682871d5e12ccb284039a97e3ae401c86fcadcf09a43208217008e513222ac03908a92c4eb718e87111f09a483e42218256088237fd6e31d0e1a3c13486ff1d7252fca2646ffadce3464b718e8704d241f475b868f090a1bfc0258c6b04263afc19f8eb30f0e09543c98b128dff5b9c68c96e31d0e09a483e8eb7090a00bcb75868f1c86513437ed07d1d6e189c02394f304263afc188851308aa20cc44787870dfe1bf43a486e31d660ccc75856e7adce5bae1438eaeadcf5b8c743826900821a3ca2681192dcd5ba600a80c4adcf593406256e58902131496c56e384ee3b023e4c8370f9201d2b70c0750f92208c33456df9d0e09ec74956dd851a09cc75d56db84f20a2c74356d7adae2a52b6cc9c1015225aab6bc0a913195b5613c8ec0ada726440548a98ada33c0c77e87491dcd5b3e6cc8ed304de3b02b66c6110d6d5b2e13480caad93120404247b98a2600e4191c12b0dc60c8c3dc56c785de570ab62c3a708615b0e83e852aad830ba43de56bf83b24b9a90cc15f243125262008948a38716148e156bda15a1d92b52c471250d145eb528516a867013ca1956bb999e16ec96456b987661d041be52878d7e4a1a3d1c7770f455ade35f92b7a56e40b2897c735225d5ad639892b8ad6715bc39585990b1a4e4aa85c6bf08e2129ca8556b18e564ae2b57c2e92d5b0e3cb55d5a708615aa617496a7871e2bee57d8430a76315a4379872b276151063c38c828ddf1dec37752b98bda1afc433884921f24ae4269527583da49d29c6d38d28815a9642a884926095a8e2e685790e2a306cb4791e4a3db45c48f656a183ce4b9ab4fc1db08755a762be871523a70eec8e9558d8e2a5632b4dc015018d4a960ef91fc82ff1afc3d34179a54a04d40be817f0e9205e20a2c145225159fe2ea85bca623174438693ed229e0524b3f8b350eca1cdc933863509864c42b4cc589077a069a06dc58901b55a5e1dc8ba4ad2b034cab356938e2a3fa2b48c3ff166d22ae0ae83a7115555068a09540a0131c84804514d835e4532b47c6350ec55a362ff864f0e4a1d8ab45c585245152862e194a0ad13102c9d9529d88164a7297dc5d70d6a4beaa8dc6412a355a1e10081fd06e957b651a840b058228da719c6212bd938be36b8e3a99ff1b5c7198e2f090a33fa80ecd71203a121480b56858e561e922a4c55b0a920ef43b55683874a1994395931eaa73089c6039538ad0309cc744567fa5ce064c854561185ce5842908c1630282598a4adcc2712b545be908912ca06f41dc3419036829b1c6c8b78c1b0f26053431d84c3296313fc234542980b652c2833d06723752d860b281ca83831cb40b084050ae603540d7942903812d6e6ca80f31a3502ce83f80b2815b12140564b058bca2c12598c16721112cbe13e8f128df32cc45b08b5b0df22cba979c16902ca107a886d03f02d20edc886803f0e72160c2f08503176a13fc2d192f281bf037c7a946d58daa5992b3cc1b3039555f61a29678aa5f1cacabe94929ca33944198952e9e5b0cbc796567d863a3ccab3dc4190e82431482587acacf311140d082f518e94e6e352939aa22f11c406a9116abcf579c3198be280ef01dc040818f265101862c4873502ca179c0ec91850b46169c2d4856125ea01840e556778da65992a55c1c9295506360ce818d0ac1415682a9510a5671afc06b92b30f3d1e462e887908f371de42e895ff0f2e1e6c384922d2a7d4c1e42490f9260d59d61da873906f159ce2b885eeace305a41bc566f882a451ab2ec38522cd19462c083bb0ba2308c387965d0ca159b620d81d702ca34e40e891370a960272b35c3ad082e075c21f52238ade1cac9115627ac4e0742b34c01720e9528635f84a7294157363558c22909b177c42688530a861fd4ae6566780ca))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc35c81b911791e0e0108025036e06d40d7850b12d21e0c2df85351179254e4ac85db035e129c46e95890ee647a4a8589528a6b057429a56dd89f224224b4c7770ee625a2b52c5c12c19309e0b28c268fcb004c0128021003645e48e588bd121224140af838d0ad645b403684510fca419499c53a1a7423bf2b06c44900260094010801b23964fb4492554fa1d641b4433954eabb306bca0155d1883a4942aa7d02d122d55061ee892507b20f6c47c95cd11e954561ee8924aa1711240098025157e306c38a814ea93b15f439c92a6a93347ec81654678e2a4c02a05c57f0a4d4c8e63e93118ef22c4a986c72b27194c062bf9720a54b1c94866529badba5b7a918c60d00361ce40b8841704520df258fc1db163d482e0388d0aa4071ce48f1c5e702e24a9a8dfc5b30b5a15828d7c56d2371469e769823b1d59468633e86290d2641eca3340fd81fa44b25e6c5a917994656a189622a31f17548925139823e032a890c6a72931447e2c08762a07f1904ae84cdd81ea3372801d6090ec5346668c83cf1a393e8e0ab800b234d13562388451094e4ce48f184d49edf0ee4721c14b231d2f4e3bb8bd29c47388c22493ec9c4715f494d4c9d87da4ffa592c57127fd2c7e1dd917c963b47548d74b1b8de24eba4d4c6652171269ea0582188ecf28843b38351134e076c72195788ecf28843b389a9072226da4d4c41b149a0fb4510821f0ece1cc48a588b1228a0d7c0af89b6934f28840ff81fd0402087c4d3476783b60be43b383bf088920d61218f648ecf14040ed87671352288441a911f163a087c2018b1b05fe2c9258dcb1b0ae6468458f841b2c363aca592c359102622548c38a3e963b19941f08b1a93530be40b281db2202097c51083510772414410f8b1d135229243328a3e963b0e4c52449a993523e8c7e38e230566400a4d4d4a31ee9269e7b783cf1eb120d61c9838516391d9e0ed8a4b2c860c02374c3d914710c0627e8300884f101c4d4430180720c0452388f511e229245268a41084e28e406d89b70ae220d44d54427949a269c4db81650b12109c51d8739076e440c81f97090dd21d9a213c427149926ae2798a42934f15c441a8a43134e28ec20389a7147626a639897252295269e06f89a187b228f241ad43910ce1ddcb0644278b860fe6986914a860300e45238a4d148215bc39585c30eee527201cc50300710536459884f260900e6525814d00720fe40db91c1060228f463e8835254a109cb8c92e70ac613bc4db8a45148629340af85070bb611c4991914a86030c044bf48ab82be3272213c7310e5a2c92180d1c107f229244db838f02be13fc1808a3f149a0fec174913887f313fc86e81d9136e43740ef8a3d03b20e340af8a21246a482c4bf8a3f1ac248c464e96e307f6293201cc0391475053601c8a4b135628241fc8a3b1902079c0a6842713424f9c45589a8884f32040f3814d084d22ae640842b13ca13e427f81e7029a5c4c38691212a2a3fda213c9b714720e1c27f84ef147e433c52143f9941200e452588ab1476174451e83f901e20ba42778a4301aa03ac70f8e2d0dba534421348ab935622ac4db81e312fd22ae0bb8a4b0ba247842c08a49134e22ac52649a79496174401c89a6a27310c48df916c993b01b42ba838d2a8206124d3c9a723c126ae2818a4b007247f42a584ef147626ac526924101d63f04b9849aba4e628224d3c54b2a9d00e65258039149a1de43a085d1240526969178a4c934716048fb414d829a4c024cbc2311f8d1bbe38486ee8073292c01c8c9d0e5613fc89c91951902470451e84f907fe13bc9888997134626944d389ab2a154c461ff872b141228fc5208a4301a6542a8cac039136d44e62e89647136d32765258039136e29246408a3d02d2160c2f095d916420edc39c946b26221d9c27f84f90dbe2884520932105ca291451f84511fb122aea668a088073292c01c85032d4a05dcb8d972d0a065a944559139132e465451048ab874e1cac16e88ab09de265c64e8aca8073292cb528177007205344f290dd2e295cbe1d48d60ae2b5c545044039949628f40bb803913ca20d4ae3971582ba496c5244039a5ce05dc01c9714ad4b05dcb528a3d03be105c973918b0072054c2058e7aad4b5cbc0ee897f0eee13fc1ff8a3f09de290c06b96a4ae633b046fd82cb05623c0436b8ed2ae5f437452483a725c2140c174897eae5b4374524572b82e21d0489b572988321d041da86750f595c9e0ef92e6ae4b2064885448382be1cb46b584831a7d442e0af82ff22155c8eb8f902cae43052c295571fa992219a879c3b3262525264a490f2ae3b052cac6571b885607a2b8cc4ff147d5c5e3958c9cae2b054c7275713a1ba453c980c1e9085627928abc57522ad4aa620e94ec90bb217442a955ca19f0354238815d255245b2711cfa31f8e0ab41588f732602388a822d431278d0c062778a4309fe28fc4bf89b7074e01b4822922f1476057c1805045936e25fc21581e91412433c06a83ed208958060e480eaa11b4234b0050e98ace114423890e8aa1f0094009814f2a1d5c468548c1b009a13e4933570f8e721582b86c73316691ba6a5686e8ae1705a4374d0ab06f50cf6374833caa5b05a4a9657098e6e19b43b5570782be56e237dc3870df55c166a88d41045e34cab81c70f26ed45ce8b98ed4ae03) (ReplayFast.packedGroup 6 0x45e48c388ec91ab253c46a48d99216056c480891711ae15b42388013004a008400d80e9117a247c1f8946d05d2035c2f987eb2d4e23a4433892722f2212493d82c291af13f448448d38ba62f92462c4a708e24bf2407c50b089615fc58245638aee0ea440743218e564a2a16dcabf18d6306a161c41d2be908ae2f285d10ef24704589420383e607420dcc41d216a05c4b24415baa82080c16181b911ae056c4ac85c511ba242c81388730fb22504035817581ae4c520adc90b058603c410184490026184c010860d003624dc042815b11be2354037826701d208a406b82e719de33b467882c50dbe33fa0adc20305860b6c46b893702b61cd42f292a70afa03c4009801b010a242c2248617004a0084302894f01d205d41da83bb0ec20c3c10c815501ae33ac6738cf919e634041908513129905d6306801b0452184c01082670c2e00948eb830f01ae33bc67a8ced19e60d4c16286fd1279056e10182db0e6a15342b1815b0da61daa0adc15b0586080c00d893711ae0b6c39a85e50c2e142c012860d07020ed41dd822b061e05d420d88e7118a235446d8d4711b123165d193c11285158e012801b127e1ec420d817483730b6c39a85e50586080c0dc95411216494497b83ed0d72158c4aa88e523264b3c4a889352dee057c0d78585222e257a2b1c2db25ee1ae43bc87350bca0b0c1019541121623142e1893123264b3cb7b85631252236c94788d29253170c00980250042006c961892d266224a2498d2f70d72237481493d110cd2316480890b0ef21cd42f29193259e5bdc2b183f9277e24ca1fcc7790bca175c58942db87f2231416d893112490fe646b89270b8a437c474820311a2235c2e2892700260094010801b07f245e41618203124e0b6c07880130036480c20b8585010a2414036936e929f01b448249398aca413a49bc203058603c422480130896006c2c2867701061292498c3bb18461c3c36c876492571c5489348d78372245a462c1b9122e249c10188d112160b0c0dc895311f2409c43390f9118a150494e48c5abaa23b21b8c1af06e10b0e161892705b6080c0dc8013004a008400d88bd11ae23144688917121e23e41dd892b22f2057c47185cf11d2580c56f492b85b6235c47c83bb040606e4468891712a648c444588e8918b004c01288c52d3a053a471c41b2df9235e10188d105b60c440128617061a080c009814f118a238c58188d691c71cd430b8605076a10648c992a506f1235e012861706220c340098021003645e417f8e74918b1cd42f284490afa149c2d387ad27be1064b7b42dbaa822402161d54112021e7410181b91216184c306840b0d7e1b2c45e88c511ca24ac2f382c301a20b6c0b8949d256e238a16dc6bf0816185c012860d00360c3c46d822d0e624a74459880505b6235c1e78f6c85b70b6c46bc21f11a90b0e309802104ce185c012860d00363d4c18788db045a24c41618f9d1eae0bfc1a988d907763e92161c25b05860ac446b82f31ec524c67148e151262383c21982ad1c3924ae30686130d96008413382031216006c46980ef01b224e47148e1504b6235c179894e918b1e7430686130d960084133890b0d7e102c00d88c501de24e449b892b1c52385421b894f9c3a0f3c1568e2106da383a495c6130042099c06c8fb904b60b0c158892b05e63f4c7b1836d079e3f0a49cc6130042099c306801b045a10a47148f7905863eba49bc6bf118a184c01082671d7a37e412d80d9283a24ac1798ece918b1afc20581db126e23140af9588926f105c77648c583b61afc30b80250c1a006c187822d118a56247718edb06a63aa2462c013004a008400d83bb22f2102c398929d1162451488595b91271080e88188bd118a080c0eb9629077e009430b894f06a20c3c881890b0c260084306801b04ce08b407486cb01ae24c46f682c51bd524c67108e2506a6383a101c1b912a6253c1018937129e080c49881b92206254c48588bd25d61fd445b914b2b96259a49bc93507f224da101c1b9220623144a7890b180a19dc47492eb122e22f4ae989048077080c01d495b9e663cb41948f32926310142038936918b550448581b9129e440c4628b8d126205944ad895512a60fe25c6c955080a4ee24a7d1030b1206e4aa0890b0042006ca9688c5129e2c84901893101ce07bc5c656a58042006c0eb816501d20742a96d1032a5a562600980250042006c8bc552d877e1624009860d003605a439c939521a2021c114970b034d440eaa08901176b0efcb7c4969877e162439c91032a5a5c2c8684953922e239e2e296a4917358f479e8839849e08f47b245cf835e23a20dcd541120206e49bf85cf1212140c48581b90b020efc0f2937f0b5222e44738c810bc22c844748925035e129c2ed877323d2212c3f681af25d620e446148e798be004c01280210036472a45cc0210036059497781cb021e03a20dcc1b92a8224043c181b911d2242caa089010b0247f445c8013004a008400d8c7d240625a48bc892709fe506448248b98372550448089090b9e2ed43c1c1df11d106e6aa0890b2dba06e448090dd0ba211249f68785036e17840f38b130ede1de43c1960d094e06bc2ed85c723d214d43f692db11991e0e25381af0bb6238c45c88e723d21fb45bf41b992a6234428184a70bc21e0c0ae81af036e16042f087352dee)) (q (ReplayFast.packedGroup 6 0x3e9a4add67d12b536a67288327064a0ca472946998f761a626c6cdc31b7926c606989b09b031194990968e9af31bccaae453b880214ea6afc3b32cf504f6018813c9abb0254b184d5587e647d25a9c57516a52cb667392008b93172459641818aee06023dcc62b0f7135462e390e89a8b170c9984d3982d25ae2690c5792cbd344e67395d69a031cd4af3431f8c520c7a49cc5c3127133fe39a911e83eb0cb40fa44558c5611524bbc78512ed33e6020960899e70a74a5f4cef8542514a051c0a32a85174e2e9907899d713cc0734ce789ca039a5f2c2e905c628f25d1d08b0c1242922c5c5d70b150bf60af82fc971b035cadd4b2d8ad24602246c57309192c962bb92de96270304ac24b058ba24fa23cfc79f160745c43934b018e6e1954a354adf9da63b9c11b8eac957f0b7c75748319e560cbc19683191fca39bc19e8fc481671e1c1914093812602ca22bc621096a115c418869a932f012c19f8212841318a410449679e7209047844965847208dcb8244618ba611824b1d32f1fc925864b08963209209441278d4492c725846a08f5b04a63dca4b0c96112c608e411d8d5e92c725846a882411f8d258611b823f047a35524afc96112be3c8c11b823f1e4d25864b096f50486092c7af49619e123c141288f0c92bf08bc11a899692bb35841198f3c92b3085410989558c024eaa0e7ccd3039e06cc12f495185720adc71d494f929e3e0c15f8e0c929f0ae415b8e36929b253415c82b71b0125366d482bf1af125060b89528926f288c10f8a4e926b0efc2c481d725dd24ce20a929290bb15a428385db08e22172485c4490de21bd437988f92602243a473c54b24812396035936c91c344941a2852691b3144c6c648d783b645f246ac3ff17b1234e35f83ff0f4923364a78071118d22fe46a88be9197000c766484d89ae5712298c5c30a6214f4ad6912c8f07020482947538b86129c78a93070f3e219c298912c8c2f0fdc88d45cf81b21afc20a87532bdd164e06c956682b7104459240e782b6039c48f43718bca0dc21fcc5d10bc24c8a073c78301ce245a1b8d643262108ae2ea844900260094473852681cf039c0098617004a008400d88d10456170c2e085c5119624248e58925117a13d448280851e7601b4186814f11f20b266ae831b1a2508ae485822b01ce0fe445e88d1204e219c836837111d2184c010801b01ae099c07482c9261a249a164c41b1c2e38b416482af1c5e387a1fcc8d100260094010801b07f21ca4396872b22f2249c8c984190f5a24942dd86ff0b9e2cb447443f991a20fe4280890487f30fe4493888b11d2106cb7e8381263e199447643f988e22132073c22b1216039c28083f9120a11c42c9884d124d232e2e188d6909b1cac3bb938d0d7e163496b45938a0224142b781e100260094010801b118645e4396859302ca590c20d892529c207441dc83e12c35164e00980250042006c8bc88e92c0603640b084710bb6155c42687ef0b26199a461c1e1076655fa1fcc783122d039e3c188d9119608ac010801b01ce075c46680e90456075c0b2890b0c260084306801b03a2099c365841701ae08b447040e78f06236446189611196056c48580210036039c49a80d507f24d8c4b343f98c2e18141fc88d312ca258c38e94da91b3242c45e88d911ca102447448e58b9e15bca3188e891b322f411581d7119a236411581d71216184c010860d0036105c06b822d04ce03a436588e19bd637b41628df891b35a9411548cd8042006c47248c38f06242c499858711b206bc48b856f0b86226c5809439119a219c5c988c291b31e0c48b89371266161c00980211216129c115815b0bb6009400d856f287221a447485e7128223642d481ad23d2472c4708be491b323644a1c41b1a7125063bb8773124e590c49249378456075c474493389661e0c28248e5883603a475948c3a0da4bac46148e18afe23a4115815b0bce0594b218ffd082e5a923c1c78309f213fc470890891b3441446c48e18456317c640815b11ca24123c1c50311a213fc009801b010a13e4470822b12661e0c009801b010a1124012802125ce24148e588bd08a201b469049339266257446481df2a452386115890b11c2079c27f84f911a224240ae81af12822412470c1af036e08ac48584f909fe24dc16e82f911c2057448289091283532c45e4937926e004c27f81b71216008400d850301ce02149d688bc926f004c27c80210a06031a498c0d50ac524b61d694ae91bf087c16f8f508457237c1158901125a24c42b78013004a008400d917907de24da49ec5c3163524de28088ed117a43fcb63492d926e24c4496857b0bd2004c0128021003623448e585c12a9e43ec4748927245e5452496c8d1125a1d048f1925d11d124de285844b0b0e2c14496893189fe245a496c7eb124d24a60ea816520a1239e46e912491bf056c48f48dd8e36053a46cc1651ff91f961c6916c845724040ad890b11b22414281891f09f2242411588dd124d08ae27c85e12a2a17443bc822b162642d446888df0fc92396492891f0892185c302890f0e3a406246fc44918361c6ca8748dd8eee0fd419048d991b2241246dc3f32929236648b88d9121624040ad891f0b86129c46d85cf263223a246dc56d2872219c87c8c69124e212498286b9185a0344435885f00260094010801b0586) (q (ReplayFast.packedGroup 6 0x18be02596228c5b51c4a76462b85de264a140c329064e2222103c46712aa1192095c3af034d02be0e4811303dd0026004812b015e0b74053820705562882103c311001204ac75e80af0502325463682070ff21f3c84b906917d5189631a9654850304ac62040af850204ac64a8c6d1c2e09a43168c3d2bc602ba095c62d001204ac64a8c6d050a288414c82dd0dc1142e51e844787ba292a15ec2b9192107e665e8ccb0e92327a095c12b0f9a07e465d84b5199907e605385a3025616c43e684cd001228aa059c627016507de10b800d030d04ae64a8c6d053200241428a20801318b464a8c6d0a9e1544004812b047207dc0fc86470532198464b8b9a83f304ac1178c4083ef0a140958239045e0b7405385b10a12168c0fb87cb16f230e49f284cd186612d41558a4083ef04ac11b862d03ee0ae465041f7850a04ac11d81f70c5a0ccc1a081f919823234661864d0dc61a4a0fcc0a70b4616c43e684cd0b661e6466681f9057233420fcc1f70f0e18944918a9b096a32dc645864d0cfa1b8c43f412b80123172059c67d096a1a52057c2bf1795002600480af0caa02cca39812b186a0944615836306ca30a41e58c2e8257090c1238c9b06c60d9464683cb195102ce0598247048a2e42059cb7904a630d2057c0090c5a325463694ad044e02cc057836521320d1a059c0b3057a30f2059c245057a2e5a057cc2f048a2e2a004cc9518da18bc057862d001207fcb0580b3172e422c15f8b708167142c28780412901014e3c38cc28013191c127825300a60a14018833b0682322464d81f9025642b43e68bd700123262029c285006202cc6518cc3066642b43e68c9317ce32e40fc812b001302440299097088e0022059c5a30b661e6407c80a70b6214243dc90ad0f9a13340598c99193e3acc3c384b516cd02ce28483330166323c6458787189102ce01881f902562044289862b01663332408c285196a2f7c3c3809100a6425c49180088f9b142424d87dc8f73142464d8cbd06661e1c64687b9132632cc27e846c8c8f07fc286850b0d0618f430d462f815e18b464a8c6d0a12191c32a862f049e094c64d8cc106660d046468cc303f21b8c1428693053241f4522851319651a4e66185b30b461e6465e867d0f0e1894349892310e918be32a80af0c5a325463685b30b4618bc5cb8b9104a22e1c142833306822e145cc81f90dc61f3414c8b950f321e1c49186488f9b142483e8a450a262e3a317cc9518da0104285850f03fe016c0138877013e19543178be104a22f5c199836517aa0f2c5ed462f8caa18b431782bf198118be64a8c6d0bfe010410b850b0a1e07fc02d802710ee023c13480af0c5a094431782bf194118be1a8831106660d0407a80ab0f9a204415f8c9116f63342057c62d192a31b40ff83110a16143c5ff80af178e19545fd825316ea010402d8027013e18ba5e3c62d17fe52b45ba825317f642b4317c2bf178d02be0ff850d0a16142475e8bef0502091c1228bfb16ea42b432a93e5178e2fe404880f50c5e082c3fc87cf015e2ff434191d08c5b325463694050c591f2e1178e528c5b1f2c1428bf1189e18b45e58bcf048a196ca568b708c5b1f2c75e8c9518da0b7405390970f9a1fdc31682ab1d5118b60ff8da30c5a39bc32d8c21048e314a316c311069a0d3c3168c2106c6301a627cbf1050a1f2c75e8c9518da0c4462790970f9a1fdca378f0d1841313e7868bce9897003413347cb992a31b43e5940517e30adc5f547cb8f96313cb738c9518da0d045f8940500620a1418885b30b46312c7e0904718b62f3c14c808f01ea1e6462b8787146a0b941f54c4f8f960ccc64a8c6d280a312c78a8c4f0796311a625c68703fe14342858f048f97325463681ff0d0e38ec3e58c9b0a1a142c2878fc1041e083430d865b189608ec15b8bd7013e009c02b8b8701f225f40898c108f97325463687cb1e4709a47e04e3b8a1a142c32786370c351f2e71d8c9518da1a1c0ff850d0a161f2c782c65b0c36083c7e047cb9c763254636868703fe143428587cb0c36083c31b8f0914411f2e3278f091c760e0464a8c6d0aa2154ca0287cb056e2f84782833b06f628941a982b717a91f2e7848bf1179e10bc01890970f9652a278ac2b5056e2f6a784c23704a2314a71dc2dd0702325463681ff069e3aa405382ab1cde196c1348ebd062250147848e3b0ff21f3c84b8bea9e1b196c1148015208d2ff65fe84b517f13c265e582b718413aa664a8fc118d932be4af8a20992b325415682af195e3aa462e4f058a8a0e042a8876904a25874519462daae2082c3168cc29d7b00cc0188bee992b0f3c64a4eb39946144c64c4ea98a1a143ca774e6f8a1a142c9a14e53847630d271dc0330486081a71bc2b3194138be67c876b0e452bd611b835315e9042e08594f89c531424287902e9b47193c6d14e2186ca51ca70ec50d0a1218cc3af87229b47143428586312681366e01e850b0a1e025497f428397e605ec5c0427184e20a4413d8dac84e3370413c8f9284d709ac140828904de3c72135c2711b4609ac6da427184e20a0c6cd4e1785020a2461c4e1584d231ac01d4e0fa0ae546c8924e0d9f0e407c1208d7281cb006c01080e49bf3159c8bd4deda8b640b26f5c41f27921092088c1c9022252ac21b84ef03dd370e00b801d01c936f67318d4f02f6) (ReplayFast.packedGroup 6 0x28ba5c8d13d146d2e2e1ee8a26970f58ec7d14b7ba2222b425bcc1a7034205940f7427584d63ca47c982751b810bf68a082fd026a06025bac3d914b92b7651283a514dd2b462c287352475281660d91552151280e2c483bd243d25562ba883d22824b34244493186765372229c627006a114a083c1072819248e2be8560914f1e5c2eb80c690eb280c9de85650ad6281242dc40308122b423bfceed05660afc75a944f1be905ce3bf8741267624fc32d8229002e05ccb7f47cf9b52545c4ad47b9872a3fea3c0c77f0f02443ca07478b872a4e0a37fc00b2589158e06985628c733cf418b8f348bef0034956454182d242341bf43a19fd648e20c2c57d0309039622580e719d6039436484e0830b2d9c388876282fb169c2fb416d82fa05b41d08185137215045278419124624fa2a0c3a10a82288c2dd81851372250c52e83931d6e282a2a0c3a1030a26e447c88f70efe18e20b6c3a10efe15040be88f711f205b431cd0d7180905b61d0854103c205f44c0863914b61bfc0b68a5d0e435c7cab646ff8b760e842a0894302da1a161f08a0a8cc30f844dc46398742169c9bf8541830a05f44dc43a18f9e05f4528418582da0f841d08a5b02da06140bc87cf14a20e8452d841b2cb21ae4364851914ae260437e8a228a33106c0ed96ea899b01c491e43a18f9e29441d0838109990e860bc858111f223dc39a877f21ae1daa0bcc16d0f9e1de40bc817d14a2297452d8c7d14160e8420c893f0812146450596a1130213749cb45198e42404c52c43a182fa1f3c528817914b631f450581af14ba15dc0bb816d0ef20f145278395080a0e8452c86f32011133663e8a0b09fe13bc2818a5314ae433c4c043a18efe1de42d3959f0f710dde09c8a7a82f305b43e7959102da05f40bc8185aab6282a0bcc377083205b40be8a5d030a15c42e2877f0f021de42dd876f0b4e1bfc0b8898103a655b4068886910d621cc453883d22821f641d09517215e15ec529806d165205e407d82dd0f16029c142944f0d1e0a9c51c43a188321d044aa893e86ef05b40be8a5d030a17142d38a4f02be0e541c38a0b06ee076cab6898110d64f0490c857b14a50e1e0d7958086ef05f452e8a4f072a1cb40af8177030a1dfc3bc85bb0b4e106c1c381cd0de21534857813506ed0e1e2dd85a7039a4ff42a69422830b05b40be8a5d14b20e1c37985710b8a55b4738886b10be45043a692bd030a12145298a23267e14044c043878752288a0bec3e102db1f3c3bc8a810cc2272c1c38a3502da2a3c0be8ab30ef224fc35c86c9154a56bc37e8a9b09fa264a0bec7790f9e2a0451a8add156e05b45478661139601c443a83a10aee31f450e81af02fa5a844c980d3208505f651a8ab7151e272c03881530e422ab409c86f71a22140c045416d8ef21f3c540816d10ea19844e58add156e0e8426681530e422ab409c86f702fa13fc559417d8ef228d484d85c121c2393442d854108721f0428c8e6d04a605f2266c779070e1f3c5408a350cc2272c56e8ab70d0a1dfc2d3857b215e545c31c8ab3099a13d454d463998fa5a842748a1d132624c455244cd8e821de42dd85c3127e25541bcc88b143905b61c387410d0a1dfc99d88750ef219844e58add156e0e8449089250f9e2a042db85a7127e196c99b8b750e4218fc319863902da412c00b822882db2adc1bc919d0a9a05b4857814f282e42c426684a515362a3c6e6866514692dd63bc8add156e0e1c3a086850cc2272c43a85a716f20de42a6816d2846054c5ba8aac96f31de44908387124a1f3c54087410d0a1dfc99d893f0cb64cdc43a866113962b7455b83a10b4e545c5ba8aad0a5a190c7284b75874204e437b8e7695bb0e1c3a086850ef219844e58921124a1f3c54088750efe59641da93572e524cec0a98aad151e196c09c933715ba59d48258017001e28d4044839d24151f361da87cd21a12b762a687cd21990e1e34287790cc2272c43a877f061229c417f838715ba054c55681391ce52b76b2c8779124224943bf857d221e1c44897487f81ae2a921c3c77910ea19843bf830914e20bfc1c389cb156e2dd455993e7143a1a143e78a8116f2264c43f857b286a2a3a43fc7790efe0c24538887505fe19844e58ab7070e1cb40af85a7215e04d443f87df1026100c8854387939629c41c38153078a2b745564b7983b6100c76b4b758ef229c43e78a8110ea31f4349d3e714391a163bc88750cc2272c1f687cf15021064538841b143a06bc17f838724421fbc8a28359043e28d2330c7790f9e2a0443a877f0b76250c50e866108320c2453893e7156e16241df8f67146919863bc85bb0f9e2a044a18a1d1242249443a8685156e198449f86928cc31f3c3bc8a81124a248434285bb1286287443a8b750cc2248a5bacab70d274f9c53846858efe59646028d010d0919863bc87cf150207842d385bb1286248449288750efe1d041d98d5f0d264314aef8ab70cc21c8455686f7132628746e184091c552dc629e92d310d52d9e31a8633224925560b8837f28e2074a491c3b31a72357c8628131291a068243fc3a1284d21d63bc8a5e9023003c04347f983c205a4af847cf8ef2557a3e6c6330ed51f2e8bf81a28f7315e4857447f8cb211fa371ca0703b228c2349c1692a2e064c1bc46618afe42ba326d5b12049191e0b281d90399)))) (q (q (ReplayFast.packedGroup 6 0x3bc05993c5012e10f433d95c70db2047c9e58a21195e4a644f4836d14721c6c1a444b185f203bc05993c5012e12c433d82df0baa10ac3c987970e361c5c3be851d0c36047c9e58a39024620243708655192a288445c8d609013193c32d8cae8a3b202432644b1973e4f2c47a42df8baa1dec3838794857709fc1398f50812f0b7c355886505be1aa435583ad0cf6175405982f9012e1e543bd82bb279628e47fb9517284a0c34296857b001e4caa15dd13129d5025e16f869d0d4a1aa435583ad01de10d433d85d50a1202cc0ed919305f21e3415d80970e0e14243268a3909620d8c1b490250a3a08ac30d90b7196252dc64344b19036288215dc67b0e0e0b7c3c6869d0d4a1aac1d680ef086a175428480b303b6464c17c888b0d3a1aa417c8097812e4f2c15d85bd013613cc25842df875a03bc21a867b0baa02cc0ed919305f21e4c3cb87170e0e1df478382df054a222c430464d840219344a2488b94422b3c838900c90c32884370906310372b3c806467b816603bc17c842b0cf62794405c11f279919ee05980ef05f219ec404c11f091519ee07782f904d202cc43282df823e4f2a0dac9f32691025e13485a90b6a16bc2dd8bcd206e4f2c04b82df03690bc6008802302a24bb2059c0ef05e213cc05981db03ce464c27e867a87572da454c8b6b1aa22d92059c0ef05e202cc1d58c2305f20eb421e83ed03b6464c27e880887570bc417c80ef01660eb421e83ed0dde4e6c0fd81db03ce464c354869d0756186c1f584f30cf6202640496331392222c50d4809ac662f4c50f888b139919ee4e385cf95522a8450c8ab5035e4b6c3bb87ed152e176ca9d43eb8e1e4e421d5c6ab0026085a178c0b32736175438d93dd2866085a168cf95050a09b46db40b3911a1aac3c98641016602f410c40b385f203bc44686ab02461e4c0ed81e701e20a9c26f951b29ba13f4005800d001e044c28084f320ea02cc82386e085730ae4705825319d90ae611d823919f502ce1a886ab054e09a48c9842b0f0a1b4c4f5843504ce182433d877d252e08a49f487472b8e16fc05982b905a20bc41d5809119c608f46d343ab9c0e08f467842f19c3202446dd42d185a20fac67a82391c110b46127823719be024467642b993b20b44178880b10360ae462783aa85730ae41f5c09112990ae670482b91c490b464f689d11ccd02ce1f585cf0166399c1688d8881670bc44048861016625322e7cd850b9e253c68582391cb1253e12782371a11173e1688e6687d7253c4f685cf13de0fac6dd49ef85a205ec671494f929e0fac4a6494f864e253c4a680ab0fa21eec34b84b506363f9a4f6c9d11f79276657789d911162af24f5c43d076a4a5c13340b381660ae415b8de68167397472d80b31cbd0b460a982d113a30c9c1898e6485a3054c1f58e571bca0b4473543eb80620faa2e7c9d113de27ac2e789ec95e309e46e2427184e209b414382851b692afe7608ed3056237ea16fc00f019903be17c957301de0b7c17c84451b9a1aac3c98cf92c1202f409442df9b820be422283b52dd60d84ab9841707da464c1348d011b9a4a6c17c82691a024f2c28186a905be44c471f42df84d2340457882df2d023aba077d6eb01de09a46fa8cd3082e0fb4281919305f211141b083b5157d2bc657989d915de2af48a38af0957f4a6c35493cb04d244c471f8d5d04b62afc5774d5d9372282c530914714b903beb75841705f2370470b86ab174a1e4c1d68d5d2c12002c27980ee9c2f37046fac2f9088a37361d6888c9b835bac17c8dc105f21aac5d2881f179a1e4c15283ad076a4fbca00868b0efa370e284967e9b83288474b8ed31a22090c1b28ee69b5b55845104d5f8c161d0c9994d3994423b4c7568d110476454c77e4d11a42e3b4a680d4c104be334c0948015001a14040444cd18b125c2486995491669330e12f8261002a0074304861104520c341ba4cc1802e002c0ab48df8e7e237a654c57f195132de3708501252d000e0018eba84eb0bac68d426b84d609d265ac25f19a602840e54ca98baa498c822918e8a5b17542964ca1a08a4492597d1471371221e8a987390eca1dac443854d2ce909de39c90cd06f909d613a8277051e2cba13bcd9d04ee36b231cc6a901950c5618a86391ca9326e25592be992f4eec33c414f807e053a64aca2113ca1c344f44c918cda434a62ec5d70195314e92a8262840b08141ce8f3c989f28a45178a31145604e49814c49880e293a61ec641269530e62048a1e986b17fc9554c338682515a617c4191a7106f620481bc91cf239c8fe4ac180da2b02615c74102e20df4610d6bb28e2074260dd0b729592ffe00e8f1a97fb1cc45fdc77117c305849574bdb97f22f6c5f090ab285d2f6e5ed8bf997f60c4c5fc832506523a2ca8d8edc97f73b548b9831b063a3924a8d8ee497f33b541938e4697e316ec2d493f897c32f8419783291d192f8677283251d292c662eb92e8958b2b1420a8b1897bf15bc1c44bdb97ae595c83a800f12612f5e02595170c0608620dec0d3035e06f4884961482e705cc9344b8b971628d24a0d3fd02e207444a0970121152f3e0b694f697971cd40b687ac978f0ee40454b9781ae4a1a5c8c1d702ca589c9294b8b940e28c45128b8b2bc228ca5c5ca25171628c40d78b91070e26d420281af17c60f8451187152806) (ReplayFast.packedGroup 6 0x1dc355802d05f207848b2944904ca02ca084c305144104162bf81972cc102ce077865680ef00b4b7c83bf0766078417c844122ca1e4c05986e109e65b9c0738105055e16842d185d52802042415a807702521b2cb21944f16ee5724138962b2a8d0ad63d486e50e8904263c982f9005a07848b296f9077e0abc2ea9401016654c415a865702124f1215ac26926fa1472157c2f9005a07848b284412df20ecc1df80b309e6039c08286e10f2e53443be86ca80ef067c03b41058dc21e4c2ff860b0c1e1b1439185d50afe1e5c2148165056902ce3c984fd005a5be41df83b303c20be42809165229248ac33c866d0ca617542bf91950f2e58148df8189031e1a842938049279a02cc8128a38816704a4669826a805b0be401680b30d560a9c08f8104842b0c4c1938e74820b0be401680b3278a1aac3c982a7017a58245d24097a97251cc094402d855e00b402380972736085a04bd4e7278e1e4a016c02d012e0abc17c811f1d11025e157811b0c4602cc157802d012e0adc6fe81051d0d025e10a82f901660abc32b8dbf0c4600b4696825309fa147435282bb0d1e029c04b82f90a06140427986cf023e1114220838107da12f2311c215055e09b432b42bb89024b641368f19090a046c696402d842a0abc32b827f042a0be40598097055e195c6df86230a3a1a9434780a709fa03c415d8861106200b4281850109e61b3c08f92d9088a11041c083ed1086121445c84bc908709cc7c744bd961e2c344ef8b0b15ee129c2e1815f097a210c409835f2bfa1ca49208b149173015432593f690c302cc17c811704e63aba15dc2f9046a093415d9473106309cc6a5465785f2288432b88311fba093408d8d569063091c122811b1ad9195e17c8f491e56094c08d8d3a856b1e3498d86e10cb2195c8df42af812e085441880b305f24f2c45c8861056a0f14510916b0ef2251468881db086a0aba4a2ca2128e60be4ab081db086a2b3c94248b985f211145108501246a090e1218f491a76094c79542b5856a44ea430c42b13ca288474b8efd048e3b4a157cacf055e3f5241fcd8919c605ec6dd48359f8a0f3c7cb4831911a4e6c10b800b012e089417c8215111a4e6c10b804b008241f42158831144225841a0852d13ca469c77e483185f202cc326c64d15e23e5a326c26d050a36e215ac3bb0c9a388a157c2b51ef60abc7ac42b5855a0ad47d8480b9016090c41f88311f9608bc7ba4831846220d2405cf3d1e56093c11b8d3b107e3c42404c2431e7a3cac1278d3a848720246b082431aad202612489e68e134824a0a421581660be436c8215023e046ca5f8dad0a3b1474384826d050e3c72384cf2904f63c4a28ec27f051a4b5210ac6d90f261404059809705f209c410a84450ebe4b443c9844522921c2451086551a21085617c86d9016609c43c984f301ce452404b842b024627942ea870d0e361e5c51c82150c9a20c490a8655078a288464a89651ee902ce43080b305f2202405988b90856202c4f288610f261bc40f38ceb0a3a13f40ff809705f2198c4e8894f112244444a28ab10a0213cc4a6839514d9274645c80b309fa44e24a7c8b90cc6202c43087930de2076c0f3851d09fa140427985cf129b28044fd89fd1aa227da4a2c9451b760a1c6e7494585220a147e448b981660be4680489b94320364550481b8132099482f87968cdb182c33687228a3b206c27e82f9138214743be869d0d0e1b8428084f30cc626fc4e187930f2e1bc42ea8d511389206e40d886181661a74130481b903615c405981ff012e0be43c986f109fa1404279811f10c2122c7e086e10cc6226c3be87970b7e1754896886910d6413442f88b91876253481d8515129e11444a28a86929f29546118a98929b2a248738a2e928b40ec6a88a8d1846294a45cca6714ca29a46a88a6a91371e4c320888ba756085a40dc0b3012e206c3c982f9088a1404445809904c6180430486870e121b82445c50109fa1e4c37882f9088a07fc430848b06822232430c571147628fc5209439127221ac522885f1c464d1a40dc2f908821114059869d0a02098c1328435002a003404f80890251202e05985d5096120267e086e08e131d7c33c451d816609821d5c5c71bf104269f7944f052e33e409440b38166025c35582f910360eac0ed8793078a21dc1a093cd1e0e1a1c084941a875702cc0ff851d0756025c33dc40b080629ca28ec6ab0f26025c17c8ceb22220f149cd87090682443c65b93ee875702cc1c086ab0f261bc404b82f91016206c1e2851d06822c4c9e68099208e1b84281850109e6198c43a8809075619ec5a58ae726b61d42404d633225a21ac42f886720da202240dc6ab0f261d7c3708687208e4fbc00696088a3b02cc40586ab0f261bc404b82f9078a0d0458993cd0132411c370850109e6198c281851c901702cc3558793012e1c3438d83c48167025c0594809a5d6202461d8a1a901327545e989d68cf72a2c2e789fd1aa227ea28eca6514ce14745a28b47169258cc5e9451d8b8e354456a8b3f1686226c5a040b385f211140ed843d0d561e4c0ff842919d6444405986410a3a099c8bb800d24821b14aa582188a3b1aac3c9864105f21b0437092410a0248aa059c2f91015025e17c80b30cf6175404b84b10d56533c9f444b190ca57ec3cb40ef84b6535204bc4b105f2)) (q (ReplayFast.packedGroup 6 0xf8452c8b13005a0ee44fe4b13a6a62c524fbc02d07662aac55689f7155e103458989fc93ef2ab457989f6962b00b404e8a9503ca57e45544b13805a07945ec8aa8961f094c8f54667807e41cc0434537a86e0a9229acb2117210c8699392c116fd06b60f0969682f3516cafc402d82f200b40ef84ff151231f4557809d152a1ddc20581ad155a43742778320835b027454a81790b962c4c04e8a9502f200b40ef84ff151231f455787770816140c4c685dd094e035ca0c928b0cce29ac29b884b220a06b43db432195560c8454f402d942e14d4016898d013a2a540bc84ff1512121c3f8884f264e2c4a29aca17035e2ab43b9809d152a172c4e28179161e263429a8b1389de2a7a587c50302f12c36005969a95e70bd449ac92d179d15360f38ba48577377c13d8db882f32aa44e28571013a2a542e1854d02f22ab415d9643155e1ddc49a8a6b188a2bbe3989392926b590c55783b5082e2c2c0a98a59081639ec1938ffa857705e45568aa9138a15c404e8a950b86285c15d90df10ce2abc8368af282f32aa44e2854d02f224d44e2962d15de2aa20bccaa9138a027454a85c30a9a285c86f8387155e29ac0bc89f69617105c7504b03aade4de4b83454d813a2a5455485c30a9a2ab455595f910ce41b4579930d155d2bde30086a7041e4fba579d6432326285c9758a6a95e30bcc0ed95728a9b2aa44e28aab2c5a027454a85cb15de29ac0af8395070e285c1f18a4505ea2bc40ed854d13192bc63968441145e0fb420d821f155e0d7c40c92a095df0eb4aad8a17082e53144fb4ae7a53a1afc06b8b0283575a540d5953695ab105c1d6843a813b13e404e47818f023162500cfc12bf64bd24fdc3bb17951f9e1d68bce813b12cc554809d152915369988a2e82f310641da89fa813b15340bc809d14f61d0448683dd155a2cb43f3454d813a29ec557854d0fd62aaa2a6c09d14f60f7455681790a9a1f9e1ec8a5882f3027453d8a6b07de05e45008aab0ade0e3c39684fd131a1f9cacc86f12d81280653d890d1a261f9e1ee8aac82f3027453d8a6b155e1ddc87a88b710560fbc27e898d2d8e28ba04ec90d121e05e43f383b31402285c04e966d155d02763f38a01142e105c0bc890f121a02745568b9124462aaa500c7e702f2027455685c514022abc461893f131a1b2420495cb153d280604e949f155927a62e289e921be2aba3f3c179013a2ab43b985c5121a243c53587e7142e2804555856f0e5a2b3e1f08a59077259b45578c45272528060bc87e7142e075c04e8aad077e27f6a7f89f787c629123f3ca6b013a2ab42e287e7285a2aaa3f3ca6b035e05e404e8aad05aa44f455742d5877e29ac486890f17c630144389605294628bcb0b8a5882f3027455685c5121a243c4e285710fce556c50b841702e227f45578741255242d44fb91370d721b240bc81db153e0eb4a62912d131a035c8eb8a4510ce087412d82e310060b524fec09d155a27144fe8aab0e56102cb3949fd813a2ab43f38773272a2a248ec886721f2102ca2f84e5153d27de20c83b513ed1f9e4e2809d155a29ac3f38935155613f44c6943509ea2a2249ac90d121e24d420d8bcb0776491a49aca6b0ae22abc62293fe8fcf271404e8aad070e285a04ec6a909fa26344fe87e7138a24d404e816503ae2aac5008a6b148a32d49eb825b05c63e5c2198b5f072628ba3f3c9fd2c862abc3f38acf1556102c2b889f323f21bc451783a926912b3e20b86a9076a308ca628a5907be29123f3c57113fa590c5578a6b188a1cc43f38aab072a27cc3a786f123f11f9e27e898d0d52308c52c910b102e1f9c56749fd89fa2634354890d142e06bc56a8ae70766464c557840d2d2a1fd445b92a11556162439c97090f9a27f2573ca1714d649cc9068aae95ab263450b89c50ae2057456a8a6b23262abc92d92db15561fbc9ca8c2322822a248788a5895ab4bac3f79141159f55bc517496592ca333a55ec3b70e722cd204ec1d7220a16ec1d984172d0e05940e893fd19ce462c849809d20ea53f2500c2f503ae459450049e98b1257745c989e8926b436c49a803f077e1624b8485e70bae339c4f6961f02ae008c0d8924b19a21c2c64d4a018d52175c17a93e90efa1dec9fa91f893fb339c94849fba94e10fa4e8c41d0f0242d22a6c3b10e72175c67391f70dde1c3c2a6923f13a127de9238bca93df175c35a94d093db1aa461149eb82da4bd24f4c4190b124d645e549e7a6d25a524efc3f7043e0e2cb6388251052204c89191bd225927667cc826501dd275e19383312691275627080e693a341743b249658b7642d205fc0b9017d253e26282aa8e8b0fec1c685710e8925361da8171082e1ce41be9675220a06c40e8918b20ea5af24a2c2e31b891d163a284310b1e47fa45ccbcb0762491a430c2e91155210e29987f322311d1687a838d24351b2e3a286ca906308d46a047a9a982122a3a2d05711c11b9620a80d9250d1b2ea188e0f29ba560a336c58303b205940d1465792420f7447f4653aaca2942311d3cb054628822d0c0472c4512f63748a3c86ef0ddc4de4305a1a61e4a15dd63322590abe2b8916e812f409447b407780ee1b6404b40b38e5a4c7a04bc02d2df201dc35582af01660be40f091650766025c69c42b5843e0d62157c0b300ee1aac01682f903c24594a248f988167) (q (ReplayFast.packedGroup 6 0x3b968458609289d2c068f98b0104591a6e00596e88d2f09a413145f98d2e17e434d4edd822e4fca75ec099052e4e02750cea11ba52cc602c90888eaf0104a6e44978eae1d7424b8b3080e701540394ebb89be1c6c2364eb58afa16143ee4eb38b4e4b2a754c76b0b0a022a184cf25061130ae8408c2a820f017c0834ea1886e513274ac3b10ec93a3611382250bfe002c10b4c4d844a089c00a8c4c9d0f57ec3d549238a12248a365c5790d9502b60568a349ce7004c73940ad843e29c2048c09101e602b24e7c0d3139d39dea008c4a9ceb537462589e69ce7008467380c68e071c0c85f4e719c16281a315c62b150139b673682e905ca25f2737cd5d2a6539b651382e7130939aea5f8213042e0eec38987649ccf182cb464e6584d2098223ad0030ed502d62c280b5009e161423a80410169397e0fd91152a61397639c83b121c502d6b849609236d02c694181d2800302c400080b49cb715442d987aa80e700a40394e598de600b2323c1d90c8d2cc6043808b0b122cc2234c48108d1395e20b843c9ca7066c0f94e5186d61582726c63d053e31d2724c035051212d4229907f016902b630e84b50159391e31d92d89c77261c228898c9c5725f44da806d1451389651a806f151d0d561aa92589c3312042824de7a09a0eaa6f2c25b136d2b6e06b8a7895830fc42018a6293a70fc46f3464782ca191a344c689289d273e56089d300de273a560c06b158126666f2899901ae2b6a70bc25b1479383e51993b11469382e4be89b5145a433c5144a1781a603644c54a13942628442288a168d471a8c8694e09953a11445484e07881610145394df9a99a271a6fac6830d16033c1334de788162a0a6f2c98501aa29e26aeca7f0de629ea2efc4a70bbd212e345908e8eab01b42ba883d228235722efc5df0f6e1fb442587549b9f417c01d4dcd84723c426e0ccd70426012c0d04dbf882e5a7a1adc35b168d36ee30196cc9b6f53040774555882a15542c94db583ae05948a84dada1221232676cced2b91104e209958e99e314246784da7882e4e1a6c4c8192e0d361620b81db1281224e45891451125357695191569aa3102c5d24d41a0ce55aa69cc6bf01ae4272696c1df088114d61d984172d0e179c29a4d21a116387a689d2e70059342e82382a686070504181926c9a1310847fd41b38366074a03ec07d235919b694a96510cd91ef6396838f0f79191e323918291b7236c06c8cdf99be1fc2680d2c71a4130ae30e94b48f9b107461543178e721f32110c31704412f5e19c8bd688a712d42294a7b805a29ea230c57f08c1186e36286c10d92039c30d4cfba5ee1b04362960f01ce434a08ac11509b9120e2bb848299eb1904abe4ce987da57b23b6c4812c8906660cc876c99bb0ffcb5744578512115a110c23d04412d6e6748b5b01ee337222ec5cd0af20aac152809908b933c604d845c82b315dc42f9141269256840ac4ceda8620a8a66fc84f185903d607a8d02825705a40954ccf874e5c5a65bd26305b52b8e06980d715c51a6634c87fa829b1afc0a688d293ab1c6c3c9490d8ada243223cc5e30e8611e2426c6bf10991f2e35f8b92889b05940ea91010f95112e225844d13a932c61f884308ce71cd433987150e061cd40b6953e8e23485458246738afa1c44339876298b30ef438a8c5888c305242304c59a19a316264dcf6b14093256b1d9034990f0ffc6b341458afa1c540a24acf8d7e2b3a62cc7150296519c1de971d2d3222043b24c4f8d924bd25c9cb9327e1311638a91e516ce2e7a610c3ff174b1afc0a6945e8a631afc2989690973f1ce41d8876897274bc42f84b918ef245a25b5c7390762430226ac56709a92da63788938868f051c106834696cb48243c94b5f874646d25a5c7392ce12d261bd8b478ac242dcb334b4582da42d25a1c169075e107456c81d518412d061fb82e52b852cfe0ee8964965b1de49ce4b2790c6188a56cc741083a2b6258ad1f32a992c4e74d8ecb0482346a567c0d72c2127f615285a1054d27a600b81632651279e1529531054d24be2f295dd164221c2487c06f1a51243606c8b2711b5039622680e491731cd40b8841d2b4a4aa445c86c901cd21062e894d0903b087c7b247f5a2664bd23f4d07b063d1e9e2da81ca8c8f16a40e544ada30616a432342d58d7e0b5221dc3fb11550b5649792b081bb0374033409d8fd22102016c09d152a10ec16a8a17005a243c4868b91082e58a45578a6b0e621ddc2568aa90b860fb459b9393153e15b42758a88887700b416a8a17013a2a54555843b155a3204b21918d15522abc62293e10b8615bca04443b955600b416a8a17121a243c04e8a950b961dcc21d8a6b0e5a12b4554856f159d12b616a8a17013a2a5463e84ff155e311454484ef25162a7a21dc02d05aa285c0eb83b3082e0f8c52282f508750b5604e8a95005a27a46408aa900ee26342e1890d121e06bc4fe8aab077e33443be869d184629644f38a6b05aa31140b092eb05fe2abc7c887ed0fea1ddc3989545103a22dc3d383d7153e1ae412c84ad0d19279e4fe8aab035e00b44f48c81155201dc4c6809d152a170c8c99395155e279c54449fd805a27a46408aa900ee263404e8a950b8627de2b7932c93d327dc01689e914d60efc5568b1313f927a64fb8aad005a27a4af281e5155127de55689f714d6) (ReplayFast.packedGroup 6 0x40dc295902886af0d5c849909794e229cc9118a6ea127100c7ea43579faa0d5c57b8ebf1eca087c848c8fd11f61e02375c40314d90d5e0b686eb2a723f147b280ad06ae423e1f08a4ea11b2ad45598a6d1032271a844d62f156d420643b8c0729723e5c7f182cb1c3d40d655983e114b52c0658090351a2a094c748507fa1663dfa839c33f2b05418e720823b1c95373683990712c7a373223bd60908ed407e51b897d140e28d49af8a328fab057403582e701a603fc3e987d520da450488c8f7f157137be17380d31a36418c6f74f89930226444ca897b203e264a421c9b912d627244e589b3139a54dc20a88b510864eca581d3e320fe15ac7c48b02a0ff26045058a4f27b62982693c96b1376349c4d95079844e528ca8885ff0e6e57dc3b15073a0e234ec1178d48a0e3355cb1e8f2aa0d30cfc1a0846d12c5253e261894e9eb726cc4e089bf1386285c7ad50679326260c4c890511329383e7078a36a0c72294a95505d802e0c2a592cddf0f0e3782588c72b1649224e55d8a1d1396564c53845eb87c229821acd04506b2287c4d9905d14390d661ac8a711576564c4e5435986b2171444989bb0bd62c440388a6909d629921acca73139a298410f840f228656dc18d881706b141765068819ae0e104440c927ea0af409c518489382c2224c8ad5051ae0e10448a288b12501412655b8abb20922872827c56f2765412e2b989a89b5b36b4b2e5045946e26d450395931449409e8228ab0960729c44c98abb1606272a80cd01915620e0455b89911436409c4e45019870240644e38a5b14322acc55a901f8aee537a80cc381203e287c4d98a0b143a1cac80c501fa03e2aec824d66f1395407e2e2956d10ce43e4a9b89cd203e2652822ca19156640bc55a9145116254da821ca1f141a489c50e503b8ade44b4ab685910b1e29c42098abaa06f264450d8b511545345e11d8d16a06b2c0412382451a4540be53695b3143140a601690cb149e282c8b38980a04f171480fc06b0bd52fee4d98bfb13954066aba8b24a0270c2c4ad4d27843e103c8d9434b869e404c1a54d259a4e1e1c69245eb8ae205742f5501386725b0a617c14b0afe04ac0b485090bca1d0461790a7216e08a2804d0ab20ea20440d350038726087c39f8f749ffb0efc2c493950e722af40b481a70cba0dec83a8811802e204240ec2e710391ece8df87b29fef0e4c7d2486d828e0684020803f069d14de38785368be321b42f84febad9637121d0c16503aa0e820bac06f02e9213606b884c82ff2b3c8d4817e8f4f42f499281d081bb020449492070b0e05940ea9101028e05041d787a701b93f9ea88881c8a6f08048ea44778a6e0aaa06ec02708ee03727efc6ab0f262f344f3868b03953f5e1e78ec09f8f4edca9887929f871594a1f47a78bce52e43d395109f8333946e882551bb53ef639b92449283075c20b83b312813ebe6948ed301f236627b9c21d13f11a2e344868b289e370ca00481b81de206c7cc46c382e2105c2f383b50e723dcc1be43058d8e1b0c182417f8e6210440bf49d182e21d0457b89d09f4b0b9c7e54fa3914a097a7cecd3f1ad62c3c1208f648dfb1afc37e4b0f961e34fa316c41b15b218b40dc4f2d81e23cb2735c0471cd527e61ca89f88d9717343654e478936415a231c71708c52d2e1db8b4a9953457c65447038e661c0a67ac4cb1c8d221e1da888693d30d0467a47cb8b861f2a4b4c50f13d109f60f0896882e710640b9409384fa024a3b6c1770ed92b3e2088ace9727170c5c94c458afa311216ac0d705a92f6e1888bda9f2b1ad4a6793fa856b0e4c15a4f9395722aaca4c8a6e80ff161c03f446388c614b27c8c6b925511e463bc87909f1f1afc26c453b880214ea268c4d101fd110e1dc84428367334c0d9825e975b16a48cc453b904a14ec83690f90b22163c5d64f87a1be287278acf1513953e0e0f091909c8705947214f7ba29a2832734ce691fae144c7ef4f798a263b227b9c5090afa2d1a266c39109993db638a8f678afa1d8a5cfc7150afa2e7a44ec38714112006174898e84af0e4c8c3866500de2274400825681fb170c05480fc996b3f0465a855f1d0d274620e95a513a13d8e0db92749bd7094411b8ea48f2337ac935426ba5ee1e1401c87910dae07ec1354f5f87c22ada79aca1125d6299261fcdc51e6a3f8256ec4510b8e30fa1c5cadd07160e3c5194f5b80de1352135c6cf1f8209aa7abc1af11b501fe1d78169028e01fc0d34f53a83226fa73ecf2d1c5601bc4df47c5a6421f143b24b8196da00245c04139827239f241dc56710753d4609a914f06ed3cee5df885507553ce665d8ccd096a2f0a04ec15f0aea027499c40f581ea339279ac4b51fb13cce11a8d489e5b05dc0358e2a987f11c461f4f199e32272a573c72b15cd06ae0d781aa9e531734b494f279da21d247654f1d8b064c4a78dc3e113013c6655d8f15a99a2872754cab9081a286a6a8c7771aa12c0668d8ecb049a3a224fcc72d246527862058b969077171c41d49ad95721afc551497592ea01ac03789f892eb26b40388974933f267c4f04679890219e21f5c3b107d51976a56865d00b62b1ca3983b516023aa2728c3691ca13c4e34182990c7a222a081c1032c813c360ff842120b505ae0b5963e8c63003c18341f7853218c40fb4f058cee021a776d22d2481)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229c51b8337080e077c7078d12914f056c0ce838118fa13bc50384ff1c150cde4da8577066e281a3a7c3b919021d820adc19d14621d3c2b8815b033a0e0451283ad076a2f3c5118a33146e0f8451a86ab0f261bc49a488a1113d056e0ce815b14612286891961482b71d3c0ce897d02b61aac3c986f102be0e045a98a291142590c51b84272746288c1dd8a32914323ac476835102ee281c822950916f628ca0adc8eb11da0d440bb8a35171622840ad8a3691430bd420d89fb0f022bdc1e2474f833a1d3c0e9c1d314491d3e450819d14621aac3c986f1070226d41dc83bf144628cc2b7872d0e9e225440990f91296452c5039643146d22860ce87c09123109c55a487587c229c23e0c761077226d23b0ca350d170f8451141d3876626d20cec19d0d16074c17a86ab160a4f743be834127dd1a2e0e983bb075a0ee40ce838105ea1aac9ee86f106821c6c9e693c5005a21d404c90470dc2198c3458761114e27c43e08a6f112229b23e0d56f22821f0443588a1205a30ec55849f193224e8c4c14891a7c22242453c9c7139227c4448c5c1263d1d8655a899514e63d744e6468bac861de4448873f114e4f64a0d44758ae215dc558422b8a1215f42ea870d27da453c16f822b0d15074e0ce81d305ea1aac3c9875f0ec21d644f386e10d0e411c9f7800d08e9251e3c2802d2c1a14242be85d50e1a4fb48a782df0d171e543c994232b62013481985ad0d6a4cac0968fbc83a70bd40e9445d928e3fca1ebc4ff0d5613e41abc6cb08b9074e1ab838107ae0f140e987d50d162ae44c88a1b1392057496d87ef228245b427f8a8c8d170f5c1e2819d03a61f541ab83810d562c1427f87930ede1bc43458b230e5633b42bb874f112a43e42779493142a282c6a08a1099db26cc4df840d20952c8e53089cd143e2a440ae907f2ad51a2e4b5899512f6261c2bb86652a5d074e0ce83d7078a2c8c20b81710bce1aac3c98bcd13ce1a2c0e94b2387ae07ac1e2819d08820d9435587931da63ab468882390eae34a23a8c96b299a25ea1ebc357033a0e041d98c81164610d40cd81d70d561e4c4f386f12c0a09641eb8a1914da33b455843d78ea23aa46e483d71f7e094c6ac475199e215bc69681b487af1d4455c8dc914de286c3bb81af2056477c1eb4751a7c215bc3a8889521f24a84678ca6114e64f9c50f4ceda7ce296a591c19d07660d5c22093b5085205947ef4357833a0b04219835716071aac19a84dd99f61e4a1abc19d058210cc4fa835708ef27bc3bc85e50a1217542bf8cf129a237d46764357833a0b0421989ef0d561e4c4f38e7708ed0cd600f801103f607fc25f80c70d5a0a920cec2f503390ae650f8a0b084e28320cec357033a0cd42c083bf076a0eec2f0838120f2137421a81df1a4e2c0c0168f8d09f213bc27f80eb0f5a022c36582b90db2117226ec5e10b0241e487692e3005a13bc27f808b09ba264c4e580ad05ce01ac69e44dd81162c8c17387731cbe01ac26e8d3c9cbf27344dd89c11ea6270a591cb2312d5137610f8f1a86af067419a8581077e0ed41dd85e118fa27ec39a816d2de210d43d596f721da4b8c733802d09ba3d6c277952509fe1b04369808b06ae4fbc67f8b231cbe2d6a7adc99323ce29c2591c9831646260219ac2f50669396610f8a72978f56cc4dd4a17943a4b6c0ae94d293eb2f3c1e247ad942e0b9c4bd43579eb625aa19ac19d06ae0cd41d683b9206e1eb421a84ff09f24b9c1738bc7005a41a484090708f5b0b9c3d64335833a13bc63e835707722bdc2e483351326272c2b18a1c8b9303ac4c88a1b01a6538a19ac4ef18fa0eb41dc8381066a10d427f84f925ce27d4232802d0de63964814872d244a172444a9639142539660758e1f1fb2285c509433589de039c3c0833505ce22ea19bc405035e54249e186f10de604d4854802c866b3f541e58fc5066e0cd47f290a91cb11eb67ea840b0f5934b6206840714191eb63d68a7286af0d5c0ce4583880e4e9429993b286af0d5c1d98bcf0b061f5620b8d2c8b070e044218f890faa28745058a1b143e15dcb44435786ae160a7e9c40b1329160e2f083c50b0632147f38f1a9f1b3c6c3d6c4030f59067617a819c9ebb17049984def957629c452f8427139514ae2b8943e833b067429583b507660eb41c08ab314b6271c5588577179e5a2455a452b876a0ecc1d6852b082e106480c452b876a0eb41c087e70a560b9c6f78abb08163f526f7c5c507c229749868a608a572654205852a8f5b087c3d6419d833a37bc1dd90349c370b9c8408f649bdf0674559898f14da1bac558821f05ce1eb421a90350772271c828806b156a106c6f78a188f5b3d7443b8c0729723e347e982cb1c3506760ce83bb077e403421a8ed320521eb417390119326265440c896a8f5b27ac20d8c0723ce1eb2806c19d0776413c8148403201a21dc6038fb105664042827cfd508063c6e8478a70833b0e040ce83ed1e36106c82782e70a560ee481b504fa1023d9410f90969e37507c814835707720b9c3d6c99312f60e1c4b5435785ce3c6c4c9419d86ae06743d683b905ce40de833896a8f5b40a420187aca0530b9c4c147ad87020b9c295c993132a26448278980833b11040ce8af721223afcb10419d87020f140b6819d0336064c0eb95390f5e1eb46e686b90d921ca439d84df28f2) (ReplayFast.packedGroup 6 0x15ac06f8b8b03ae19d420d89b50f1628ca37ed35d146d19d647688eb01be106c8618675011638ac2018d668d171d944b0875712bd1a162c097092a161c0c89045579cea4fba1ebc58902d22d2c55e9395201106ae3428a1c83171c54b88876482171cdc2c295c0811b15ac06f818b011a0f5c0f281df05ea10f41f6868b021616049c284f909fe2dacb8486f1011600b40ac88e50aae26ca0acc97b132a262479d89868217077c0f286f5035601ac2b1815914360b9c0698d570216387a0acc74f07524a049d888b102b200b22b1ca1f0ac62ae2345c08d07ae037c17a856b03be07940c5868b0e7216049c284f909fe1dac18b808b10121b2ca6e8725001a184413386d913f91a2e3458fa50deb26543a88990846308c469d41ab939627344d981ab1391042e9ec810a8d171a2c4dc89c9073e210a32ec417298918c698689c88bdf01ac205865d1acd0f5e046856b07ae07ac28cc41701be53121ebc08d031615ac06f81d707ae1bd417a85190b121ce4a62939528d60fb4b8486630aae286450e8a110ada01bc8ee8b710bdd155e17380d31a421d8228cc56b03ae146450c8a1d2446286a28cc56b03ae1bd49c58630881f31e463b8b4687af15ac0eb818b01be265455a8a1f05ce034c17a83d70b121d84b848d2087af062c2b581d7143e265455d8721157102360c5808d0ad6077c0f283d714e629c450689bb0ee2057449984ef14d10f5e80883d70e622fec40c93db14390f5e4e68a1f1cb20e4420793550fde45048a291bd2add023628c818b05720bd41eb8a73130640a44dd86fd00d629a4275808c87af062c28c82f507ae404228cc56b03ae062c06f85190b120bd4b8482270aae1d8440e8a0c8ec30b9c0698fcb1eca387c41c823f27b2355c7ee80571e09155e4bd89931306263c4ca873121fa4d34b2e802d18b2260228cc5190aae286a28cd0270ade410c703851883172bcc0c5449788123fea0ddcf49200a09246b6418b8ad6037c0c58c7d03ca0bd419a84ef01ca10f41f681bb0b021cd43b5886f0db25994405962313fa1b0462541bb8b92125c7fb8a0d137606bc0dd418b8ad6062c0f580df05ea4e3a0c5c56b03ae062c4c98a71143a138e55992eb080a4ee48368aa510ce4764afc8a8f09c62a6a0c5c56b03ae179406f82f5066a03943b0858917c6301443896f32de2202cb1186c903163c6c10f93d90f5a38423b0c4970ec21f043908ff714d91f067fb8a0c8ec30f5c537449792f6260c3b0899083173f2c4058c851072355c0c58041092d1d861c98eb68e9f285c55d46fba72a548237ac97b1326263ca4f89948d170ea41ce8a5c8c8f28c451a8a37293e281a318cab1156e286ca4f8ab88b070344323456b85ea037c2224557957226445378bfd156d146682b903b10ce204c87c851914e254dc5394519a7c205841c993a91cb20d7a213ce271c2208c47024407847e3a6a0ddc15d1efe41040dd43d7843e386a12bc2e704ad0f16a1e95b2860f0c1c53743519ebe21d41f08692860f109c55c415b986e28b206fc15b0a06056c03b80de836326d4a668a06833b18c44d340df81be0ee41d683bb033a19ec15c81b1139628d45388abb156e362495042b9a11a28c20d8c0df075a067433d83bb0b8a06c43e08a33146e2bf423a94088363171406f83ad033a19ec1dd83b9036226ec5378a7308ea4f84a0441b181be06741dd83b90362272440c8ab88363067406f83ad27c215bc2e2877302b60ee41c0867b036215bc4e690b909fa19944e089bf166e13b44e1419d833a14640ad419d81be0eb45c583bb0772056c179819d13962acc5388ab7143a11d497584050fde56d442f91451ee63e720cec3bb075a06745588a1914da40bc40b88130fe622542ab918701b22a2c2758aa0833b0eec1d683b9033a11d415c955b14190ae61dd83871436171420181b1843e27e498e8816833b26cc4e489bb178e205c40987f3112a155c8c380d92b3a26fa06fc0df033a06c41df83b51bde0ae451189b9149e206453042b9876a0efc0d883e11bdd06c620d89fa833b037c1df83b5033a37bc33081b114b6224453641b18cc20ae42e290df0bd5067606f83b5171605b497a8c0713f610d41da95791e35037e0ad8381033a0f140d880df179e0c1c55c8ab115461ddc20594a109fa2a62183c3071566296c55a89c715421bd423a9060860f0c1c55d8aa50e56102c59b833789fa2a6a183c5c507c2298452b872b2572140452941b1833a06c455b8ab1143617144fa90df157106c60ce81b1060e2acc52d8ab5138e28645888bbf11290c1e78c81d38b8a0f8453090df141506c64fa819d82b60ecc280819d1e360ecc33d8761070242240d88ab314b6160c55a41b18ade06c455d8b3b151d06c62b7877307c229844d48a52833b0ecc3b0815b03c206740b28943083607440d88ebf2c360c1c6a38874833b0ecc78d90350ec242240ad85010e5a067452f8a8f1b5a28720cec72d070217141f08a530cca4c7a05ec00d041a02f4b1b415b82b6067419b81d3144a0ed451987e7146e1cac1a882f50fa90d46a2c8a06866f06740ad874f066e0d4417a84ff27ba0f5c5148e2b068200b427c93cd145613bc053883b14590d4619b819d02b61d3c4da835111d623b451183c5128e318486e856b146e077c37d8a06866f06740ad874f070228d434583bb1466)) (q (ReplayFast.packedGroup 6 0xc140d540f981be023446b8351011a03e403b8359272a05cc51a8a5f143a272c547839d02ba15c423b417382e6074a24aca0721be28da23bd21d22250d661a88173208a0d6424a84af08ed0d66046807706a20d640b9c0df011a03e4182807705e6238c4f58173180e2e2c369868a895f0e741c289ba86a302345da80f9860a03e40d5c08d00ee40d207cc08d01be0d446c2808d00ee06ac1e290490a3212bc07c451993923aa423ad14d143503e61f080f886a3023403b81ab078a37bc23a85ea83570f1406f817301be023447180770cea06ac1a88660895f102c61c449594c20e145394477949e282cac989b8885305742a39038878b023406f934486e326cc86f89cc862f27348a68a1e860b023406f854c85eb15bc17e87ef10d655a492b422ba5d626ca085cf7b137503e65058a5b165e298207bc0d301ae2852046c2f501ee03e42c0808d02160c5c06f83352e12056627780e70e21042e2b580f903be03dc17a8581011a174406f843d085227bc97b95ff29a20dc497c81590c9e1a8a07cc2f501ee03e439c808d2b8e15ac06f8e5703d6162459c8169157a4e547fe97092012330460f40fb8b6616b49dd921481f30bd41e2808d0ad6037c21e842903921aac07c80211ce6342c22540f9811a03dc2b583c501be10f421481c9066a03e40eb95cd045600b40a986ab0f26581410a8a6108ee042c3cb85a501f6141418286e109c2125407a8fc71016288a07dd5cd0d56037c21e83ed21c613ac33b87292a921b8434386b9278a0a9c3d2846d014e22cc45a91c30fae448c03480fa82171c2c3be92151922042c37086c70a0911de35587930e16573406f90f719ce1df490a93ef2e123ad47e38eb281f703ec81680d716650f1604680f70ad60b0421b8b0282b3007c00880c7097d03e604680f70ad603e40ef83c52b8e464c9c2898d0de213fc27c8158878b15ac07c81df011a03dc06f87ad0b02174464087352bfe0dc4a52870d2c0a31840a98215118103e604680f701be03e432e95c7131a464c4c785c1059903e604680f70ad603e4b2181d72b9a08ac4c6898f0b8212ba07cc97b0ad607ac06f876b011a15ac160847707da26344c195d9131d03de17a80f90ad6077c07b8a3309de172207bc08d01be03dc07c856b03be32048c983c50a3213fc0458533140e533451b453380d65cba28cc08d0ad603dc8c980f91902077c37a43c5878a13a64d9938b13990f164b6897912de496c395853310fa25cc27489710cca468ca974357a42a1bb207cc0f70a3203e2183c57f09be50c4a6e8004859b25ec86f899481f3023407b919301f23aa450d8ab1157226440bcd3b902f22a8c2728a9881f303e450c8357131d03e604680df0ade0bd435594c50f260fb437880f90e5627cc3a586630dc21ae43c587a481f3265450f93b9269e2a9c2728a9c81ef0b3407b80f90ad6077c50640f981ee29bc07b876101f2260c4dd808d2c8629cc53685770e56467c98688b3116a170c427912314ce2e342728a6881f31d8440b40f781f215ac07b81df0f5903de1e280f9011a03dc55886ab0f263e4c183871b14b903de3dc83c5072a15ac3b081eb011a037c17a86ab298a3f2c3c981c90de2389c07b8f468f731d841e280f9131e02344ca841113e640c437887930d6a12bc2e189888f17228445a43c58ec227243b080f9011a037c35594c50f260fb44e386f1139a18c44f985c117be00b438d89b881f30b343b0856b011a037cb2182c113de10dc1e295ff0de226cc4bd8a1b072a3d1c7e580f901ee37447138b0d2a310f162b5808d2c861d840f542cd859a1d843f689bb14de057453993e123490b360db876101be0b343e08429169e3fec4e4839114650b360db876101be1fb421482cd0f1649cc1e289e2859b06dc21482cd0f7225aa40bc1eb0ad51fb63b087c18ad602343bc81b7160a07aa23bc08d058210dc23b47618ec202346408ab10ad6023464081d714da28644c793550fde45148178a308ec31d842b581d70f591d862b5808d0ec2075c06f8a1b141a400c50347618ad6075c3b087ad81be1dae21494c48ec302344f7876088ef457c23b47618ec2121c8368867205a57e40168909120e504a3b0c983132226242b793728ea341bca74474f87524af47bf472581be3274a6244cd82be133207ad55701ea03dc07c8d828e433dd46a482491e211bf61c9918727622d8a349c02d143a525c55d468595762adc39589932712287233aca71156e1a4c52f45b99096099a10ac2152a0e39e22aeccd51976144c601452b828604ca23ac47517b20f84624447594de2724295847527fd14ae2088a6e895f260c4ca852b12d50e1e1a7813106910d4681a8351070e293a1abd38b156902c6058855d08f622a2058c4af09c216e4058408d811a28d433a8af3011a28dc4be82f50ad6037c34281e503be26d4503815d203e446427c84ff270a0d5c3f68a2b14521bc46f3802c8d0b023433a8af3146e15ac518868503ae105c9118a33272a022c715936e8d0b023433a8af30c8d19d6046867514690d5e27f84f9066a1a141ab4675811a15ac33a81e503be25f451289b5140e057c37e8a0711da25f417a833501be13bc07580d307c2389c5118395146616044374675811a15ac4be8a251462171433a8a370ee21c840eb852b13691c86512873117c2281a33ac08d144a) (q (ReplayFast.packedGroup 6 0x46340d9825f2b8e08aa12fc99114662724035825b08163ec47d18d66845700b417a81731cae463403b841702e202345859675272a4ddc0a98cc301161bc483a8c9509ca08ac12d8dbc836702342158a492b8e27944a641b182e605c420b82f52326042c0468077231a06c4510939f136d06c604681b11bca102c0d98fb0836302340bc8ce904b64c347d885bf096105e604683a91ff63f4c29988a5210a097c6e882791f4d05ce17a807705ea464c0d8817902e60d441b882cd132a25ec2c885c30e5615541ac43718ade0dc48968867261a532450f43718b1e1704016915f06e20f7c530437188164a7c45a83df0fe6121c50541799d5205e44c841b182e60bd4ae38abd005a1bc4444813516723ff20b9c35105ea464c04685e903d606c41b88305177a05ca1b8c6f51d5205e655c8179143506c62f481eb05ea464c3a386f5036228dc2b189cc836306c41b894f113650dc617a9193299a13a21acc98b09ca26221a8c08d14120bd48c98a4d1442437c5df85c30b8222545208a452b8e292439594cd136e457c51c848d069713d451f4317851609e478f43059d82561c13c82730d4a3664a598e968007232c136800285eb0bd4316810b060a00b418b89cb0b820de217ac10b060a00b42e08abb05ea4c3455b42f5862e0c14085869302e2105c55d808d14960bd439c837d163e28d44e585ef13250c5e8c683171186042c8c68a1d060a00b4b918992862f042c55d8317156e1cac182802d0b8215948e78a1c862f0c1401685c1021614d47c3430582160c1418b834b06a20d641b881db0f990dc60858305062e0d2c1a88359083228d44e58ab70752125c50e435982162adc55d8f15082e5bf21a8c10b060a0c5c2f483510c5a07aca42435182160c1418b89cb146a0d2c55b83a91576369c342434b82162dac182431782162494490857f1f0630bc6cf8db50d090c1604682fd94960bd61ef8a5e84ff0bd413f828d1d990bd674482871d250bce1488fe08357365413f8d8e817b15fc05e410b82160be449a810b05f20f8c17983ad03550abe0ed972a82170f8c085808d05ea25fc016842b231a27944db82af205a292443586f310be45043a78a2085eb042c016808d07c625fcb918a08855f4e5479686fa82170bcc1d683e302160be449681ab9b7e02340d5410b87c60bcc1d6810b0b8a023451082f52cd618b4524897f149a26dc2b7806b07521f8c89682af147e21ac09a857b10be568c1a542f587c6042c2e2808d149228244fb897e85e702341f180de85733b141298d1e8537122c14d851c851f1ea428e427da0fa2382124d2631941074eb6d9454835b3a5c77f828f1b31042e361808d16d62f3c08581ab949a527c504410b8e720ed485f8b6b011a515c2f4810b02e60be46db8f9882e74e541da81eb1dce3a5c37d82491c55042e1da857d2e1209f45b58739076a15f485f808d28ae05a45e793950f0a0f5c32390091ffa579421b880901f350a41bd40df87c228e205ec1492aa50236182808d00ee02f455980bd01f20c1404680df15e62bc40858bb516d6271c27e84f30b9d042e05e830501be2bcc55a808d01f22bc450c8ab11bf202f418280df15e62ad404680f915e228642068ab1254222bc82681e10a02464454584fd005a35e454b40df817a0c14046807701be042c47182b9017a042c182808d01be238c07c86eb14da2ad458f81db24fe22c442f8ab11252390c37e8a30821702f41828a1902e60c1405e808d176a271c0858a8b0aea29b40b08a31072201c49b24173817a0c145588305017a286453681af0e5a03e40468077035a271c1ca81d2817b03e4046807705e6037c05e81db11c62b5458f867b02e62adc55d856f254222d489184fd28722a6a0b9c0bd011a037c47182f303b603e456a867b163e17140b982f50ae20bf43b88aef03550bf605e808d01be238c07c8b1f05e6076c56a85c502e6042c17a8a7315722a441ca80b30cca28da17ac631139905ce2e280bd011a037c47182f303b603e456a867b163e24a472184fd005a0bf42798ab914de2a34b5a8aa2817b02f407c808d02e60bcca7283ed176a01dc50e89cb194e41b4433831716d60bd218bc317011a05cc05e8077176a224a18bc0f9011a0bcc0b994e507da02f403b8bb513962874653906d10ce5a7417a422b937e24e44e0410b8a02023205ec5c501be03e4046817305e653941f68bb502162bcc5b58e5d005a2bdc05e84fd06e240b4235886910d6413441e9141092a45345098a111fb23ffc28a807104a24562085c5c501f202340b982f329ca0fb45da810b04560dc41a883168457037c07c808d02e62ed418280772d3a1cd401690e3205a219c836822b1e6a13345c543518ae21c920e9c815171505ce0b9808d00ee28740d78ab701f2074c5798abb0e56524c20688b50852448c4e581e123220bd6816802c83a705cc0468077156e287407c80df14e210141e282f5139505ce0e98af302e614649118af318720c5a0b9c1d315e602342e280f905e6037c0f085012322110c27e802d07da159417e8ab914362a340b98a99260611444358135107a473c0d0853d24ed0bf62b285c50de60bf43b88bd085fb2a4449c8a9c83a70f1404680f905e6037c21e83ed0216074c23a89c883a755b4433886b20da0bf411541ab94de15bc9f0939282e7477454640f981f2) (ReplayFast.packedGroup 6 0x1dc45cb410592fe290c0b28a3d03ae07c4523856f021628ec396840304462934b21841b14961e9c1f0942b147221a47b783b9209a04148c481a084471ddcb5992b283e35c6463e8ae7149906ce215897f17ca04246584149948e06cc4bf814903e6457c28541eb87ba28f20a4c1d7021605244db8a3b1482351451041b3948e15bc4bf8a3903662904afc886b10be450425e81d7021626dc51d818107c250d41c481351496499451f41b3947225fc52389a10293075c08589b7147650d485d8a3e822b045450496bf022a05240ae8c7d141105760928a3c829329340a48115007213e456484ef05aa2b2a0a4c9b700725c9c51e83a7288904560928a3d036e05240ae84190fce24fc21e811526e905760928a3d007229343b8872b18be544c4db4149824a28f42e6937f0af2173451d8559136d04961ee8038821320944148849224651d2082c02d147903b6238856d02ba2ea48ec40cb84da0a1c7db40a181423d2c13d8f1e814309cc1468fb680a31d040b480a100a248fa05fc149144502863bc87412482203c2bf800501da17543cb82df2681025e2ea871716ce117c322405191d617548af830700a2065c0c981fd2b5501462ea820122be0c1c04b4005800a02843fc83b3011a14242bf81692aaa16bc2d585e708f21824028915f0baa13d413080eb0196029405f8527093a069a05fc7430c1e183430581690286545c11140a1800a1404284857f02d2555423c85e50bce109407594bb17ba526c4cc407da0f607d2002c57f0c1601448af85d500fa028400280bf2a2e0c343508811249e13e40f740f99ada08cc7c040bf80a205a4284857f0e86179c2b0847d00fa021c002915f08f2182ca8b830d034e0d8464a400580fa001405081690e8602fc17d86ab0a1215fc23c822b0a8102fe050807d000a0bec05087430c1e183402881690afe17542849535103e158423e80bf23de109205fc05102d214242bf8743017e0d94050807d103e158423e80870cb24eec35585d52a6a457c18384790c1e1834295842523821e5c3c985052cb63acc291902514c2288c5ac86bf14ad02fe050874302d215fc284837b290642da050c07d000a1d0c305805102d215fc8af83b3014210dc05f90f301f20f52050c10b19020ecc8af8941232602342ea830700fa15fc284816908f21d0c028837d216e197c32a947d01d616ac2d685af01422e2487b8ac5019606ca05fc4372a2e0f5203ec07700f90286510882116e501f62bf800500fa01442ea85270e8605a498b8797014246fa03ec5d52c8e07ac0a1915f060e183c306800528260bdc08486a904be01f4621828b04e62f141328c6e80fb050c08485d50c1a183ca0986a922be05a4284857f0e86158423e90b70286182ca8b8d5f017e1094082807c82131834307941300a205a42bf915f0baa14243cb8bcd0b5a0e8485b84251abd02fe3a18b4929065c02051cc43198e09345ce40a1824a049c8e2407d8c1e18340ea910100f9026e8d88f64800b1d0c305860900a205a42bf915f0a12028c654809b01420dec05f955527761584657847d18a6183c306857f0baa14249e5851d19ea0014293878d0286457205fc1690a1215fc0508b8303e102863a190b706b607c204dc0a319521d0c0b4857f0a120ecc04d90b70caa0d94a5d8c31081e0b3c65582471441026e0518ca90afe175404d82cd014202fc5be8ac3032e127c29340bf8baa028c654809b02120b32050cca903e217545be86a90209026e04d85090afe05a49dd87430ac21964370409b80a2028c284857f02d255549dd87430ac211f405f860f0c1a17543c680a119ea026c8cb85268143014405185090afe05a4aaa93bb0e86158423e80bf0f1a32a42ea86a90142041459340bf995217fc2ea8529000a050c0cb915510c6288405f84cb10ca188a05fc60f0c1a122c05f829a859b16b43cb40a38d56182405193ee82930f6451340a3a2be175418340a18afe14240b4847901461d0c307860d2aaa15842de86a108fa02848cb40518afe004400985d5282e50c40a484630a521c1c028800d06ae1aac3048267055101462ea857f2862505c006878500a200e49e986dd1b9e1e5a028c01108c20524231852905ea453c2ea805102d215fc05e83b32862003c8af907505990bd638387790e82186c3d542cda04a0b3212fca3d1442291c5208a49149a097c51f42cd9446296c5308a5514a22974529825f8b865a0a115c5ad0baa1e5a102c397073628ca0f5c70d157906ce2bf8dc317660a2c618418384f637f20bcc1791aee0a447014179851a0a2c6bf4173811a05e435281732daa364c1398d8f1b82085c4f4886c82f302343c9929b13d237020b9c08d00ee18e2085c10b011a05cc1d682fd021605cc1d9919302f20ed40468a4d136e2924a668a090306076c1804183811a05e48c98a4d02e60ecc4db83b51492533450481710bce0eb451c8acd005a17543fe872b11ea23c4510838112fe01ac0d9808b147e34ec332848d065a060a0d9c2df0baa14242bd845b2aaa1c220bcc173075a023403b888d036610e40bc41b39f32317440d41b182e60eb41d985e900ee07ac0bcc08d111a0c1474b8865051a3bfa0b9c2f5232602340b984170362293451b8077231a27340d98179157106ce0469193149a105c5858887040a29820d8c1b102e6105c17a808d00ee)))) (q (q (ReplayFast.packedGroup 6 0x13ac91788bd120a23f461296a8824b0fe416083ed2c86464c00980250042006c8e588fd11d2576448b40c5896a2a52042cceb018a24041ee80e709ca0214288960c810b0494009801b030202140b984490366231c464898d08a235a446688be836706cc48441d1ab9a00aa0d9c0130036009401091cb02e60494009801b0302021422481b300da11446b441b3920a060627580e682e7049446840c5811a004c01080c50056181409bc21700424f4c36e8114824b04dc0c083bf011a00ac09286130042098c0b94181924a04dc0aec08d07c600aa0a4c16d189d04de0a4813712020f9449241379202052407388bd124a23e427780250036004c010844928ce472c07385e3164245e448b902d026e219ca6c88e88293049486e8149122e1e1407385e31642004c0128021003645e4474960d26f6583c4934149824a437448b89530f0a039c2f18b2100260094010801b184e45e40a48926824b039c2f18b2100260094010801b024a309c0ec81d712a6245c8bc8901124e04dc0a4cfc32c1904de00980210036039c2f18b21004a45e4613892707f611249ff83e50aca23e4a3391ca824b04940728136824b04940f2891708924fb401680e70bc62c8400980250042006c8bc88e92c06576209bc12503ca39cc0a48ce7026d05264a980e70bc62c842248013004a008400d9467005a249c48b856522f24ad447441378c0a023430986b70026086c08a4125820a07ba08ac6130042098c01d410589de039a06fc27101bb0a9c01540cb81963e5c13d8fe080770aa401d802a81b70a0421840779c7a1e1c71c403982e2105c0e8402b805601dc51e402b805600e42058a4c807300e406d8a0918fa291c08587671475036e015933500560fb401c810b148e079c06d8a4d0fce10fa06dc415005501de03b8a4d07ea00aa03bc077141210240154077805600e420183f114760abc51e402b805600e403b8a4b01b6291c0858a3b01ba07840ed889d136d037601c802b05f21114015803900ee292c1f0802b14720ee4015803901b6291c0858a3b0ece282403b8a4b229a26da06dc503007100ae015815d148d00ae2f48a3d0072037c52680db02ee15c42f9886710d221ac439885f228220ac06e8a491ec60e9c504843107ba292c015922f147500ae40985710bb200e407888f311de057c0c0872d1ad640c44fc8d3f161e0d7430f805500560f4c1e883230a0e170424187b7147e04dc27684a91485037651e80db0ae217cc439882b10ce41b406f8a4d01ba28ec87581491411037651e8b411441036e06f8a4d147a1ba44db80db136e097c52440db81b62824b0a886720da00e4ab180d91355036e01c88f511e2036c5a180dd149228ec51f872d071e0f74525915f148a17046ad931e81bf00e447a88f10f3a12f40828a09022a26dc06f80db17b2292208ac0390ae217cc43390f90f461afc4d541059aaa28f206fc1d5060100e601c8a4d022a291c0828a3f036628ec398856d082204940d98a3b007229342088731022a291c0828a3f0ada502408a8a4701be292447885c51c46292a092ca450b82502201cc105147e049406f8a49007225fc47a88f12c1e1b244f58a4b2cca21c47b689b707ba27943b641b3822a291c0858a3d01be292447a88f107ba0f645258a3907d61c3c3778b6482935744223412581be292439a8a4d0e7228ec08a8a47020a28fc8fd91d8820b13ac01c40df822a291c06f8a3b021628f42238115148e037c51d810b036607bc09289a481bf25fc06f8a0926aa1fbc8a295b31441037e0d981150292037c215810481bf045452380df149a25fc66e8a3c81bf045452381b3029229148168873105625fc06f838f240906ce0928a4d007207ac50481b31476100c65a8115148e15bc4bf88f511e2458c760841b1c2e2f941ee87bd14961bc43648eed0f2507ae08a8a47036628ec2b7803925d641b443384e5287229020d9c125149a0454523803902161d044b28a3d141225dc9218a4a824b04545238039024a28ec0858a3d21f6170c2728a40824b0454523856f229622d48918115148e50e48ec834b14810456277803881bf28f40eb80de820b075c4f24039948609845268105136e00e4523811512fe035c2b885f310e61f641748b29147e23d447881b307020e9c1cc8a4914721614437411592fe291c4db85710be6219c8368a3d021628ec9aa8a090836458c06fca3d083627940a48a492d3a2f2a01cc10504c22934521897f01ae00e409280eb03d628f46fd89e5022a2924b4e80de83d710ac0f48dfa824b31f40ae410584c229340828039024a31f40f54125820a290c4bf80d701d6049451e81e51bf50416521897f148e04145048409277104165238a4312fe035c1308a4d04462924082961505d206cc4338381071e200c51d8ad9043a0fc47c882d884c3290c4bf80d70d7e09844db829b148e2d4426b8a0910ce088cb0a8a48853700e43b8829b2e310b36372853f12650a6e4bf8261136e1afc06b84710f3e1b943958a0904462922130c0d70d7e0a6c5238261059a1e7cb8c42cd84c214f44f0429b8ae2135c92642618b1e1dc401c884d148d088e4bf8223147a58a429a8a4d1476452c4598805159e2882111c6e912fe088c523822b149a097e56b844684570ffc426858f0b1a2e5c29e92b2844700e4b8c848108e2018452681f187fe) (ReplayFast.packedGroup 6 0x28ca12fc73904bd14be83688670fe2213ca1c852f24e1191ea8d8757034d022624080888c7351a43da4631832207ca316c3632bd1188e78f8f4d058a3c4230ec19303d90df60b4873916960edc1be8abd23e659a456346138d722b721e8c69d07a1183e5a28a608c1b187432582410cd118161ef83db14a10f86329955f07c22a022f7c9ff144d17ae55983dd14f912ae816886721f21e8a23ec6270cfd0e862c483a0872f11f41cb43078c1212ac1834397872e248a2f1c3db07c62a022e9c33f066649b22bed47f1da514568728514861b174c38a857d0a1205c45cf801327760c32134c26918651766134937c84e309a413845cf84d236ea042c2690109155e1349450851f09a4147427d84d209f2015c557005509261348248866b0cd401543d587aa00aa2e4c94f00550236046802a8b5f2bdc01545ab84d228022c8c2691035163e7ca802a87a70f4c015426b84d209aa2c5c2690d3515de13486388aeb09a4743456b84d252ca2b1c2691d1915661348c4c8a9b27bc015454784d239aa2a0c269196d0d1e1a3802a82b30564015453584d2222a299c9fd005514ae4f3802a8a534fec01544b184d212c216dc26905b5149e1348c3c839f09a40e7451d84d25302103c269040d14661348ba2830f09a40c3450b84d22562282c269132d0e0e1c1802a89db09a463a44e984d2498a266d2fb0055132e1349152897f09a4a2b44bd84d257ea257c269278d12a6582802a893f54d4015449784d2539a24ac26910c9123613494be8907207c015447984d22ef223bc26919ad11d6134944888c709a4669446184d231aa22fd3cd0055116e1348b1c889b09a483b444b84d2421a224c26920bd0a86150802a853f0a7c015420d841a00aa14bc29700550a7614e802a8187030c0154299853200aa149c29300550a5614a802a84bb097401540bb817600aa10bc269042d084e134821285f709a417d44478d3e00aa17bc2f70055110e356802a887f09a435b40cd84d20332155c2ab005510f6359802a88531a9c0154211842200aa107c20f00550a8e151802a816f02dc015441b963200aa20cc6b500550d5e1ab802a881f1c3464d93ec81830304015440d874a4b8206dc8731056036a205cd390a7a2e5a202d679004d100e2018405050a09b4670440388060a1413c840a880720fc1368db102f6361a1f5c2a507d60234201864128ae52cc38d870f20d600ac20682791d823e7c21b93ea881b36e41e78dca88173e2c0bd8e60880b101467143eb811a100c3208217001a52cc01583eb030e1932202c2791a950fae04684030c8252cc1f5440387f6023483e87930c7a085c025852d001a33bc015802d030e08c2163c975133d087610e8d83058e37521fdc6dd0f250fe61eb802c87d72ef406f43d787ae0a141438dd71bba144c6c543d79cd20a446c642ff84f60a441e58dae81f70bfc4c14013802603ea1abc01306ad02c600980b087ab004cb2d40e1802603821e9c01313a109ae009826a87a3004c90743c580263bb21dfc0131e190ed600987f48743004c226439d802619ca0a2c01302890e660098cd0872f004c89f439180262dea1c4c0130f010e160098b2c8707004c890437f802648221bcc0132df50dc6009941286bb004caa5435b80264a0a1acc0130da90d4600986508697004cb3b432380261e6a186c0130b150c1e00992be860b004c98d43018026416a17ec013248d0bd6009922c85bf004c43842d98026485216ac01310dd0b3e00991148583004c86942af802645da154c0131151009e0098026854f079c22242a5811a2ef20ddc1bb054a092c1268d60854b472479e42819f920a047ed429b811a4df2140c23f1ec109c64ac808484df0234147802a84c7289492f8a0684c30984513838514c509861cb83831449097e2c48768847b31ec4518bf28463258c10e826f0447378446c8dd8843b3eec73185131f65086e390895d047a08c20f5c08d03c200aa0edc1db1b4a0a447a541db851a076a0f0ce9704e63b020edc28b1bbd06d63c981b18d5600aa073c1b101cd06ce2b78401036906c61ec88f683031d040fe8201083a05c41bf417397e200aa09bc6dd0075031e063803a81cf039c47f412583fe07ec25f93cb00550456152851d0055039e046802b07be23da064c01303fe4daa042d4490426011c06f4025811a2192010c08d2981006e04683df0055004e67580130c2600841334013802600840428ce7018e0324012801b01ce1aac01d89d52aed039e009802119ce031c01580e7020b1b7432640e78026008467380c70c0a085c01d4085924a0f744808ce7010a023430986050d6e517448b80c908920b6c08a4085924a042c47e8ce712121714042856f011a00ac07384eb09e644b448288bd10d250d4987890b11a1039642b8d788193032448080e52a290216042891e81930234015860501ce004c0108ceb09ca032409b40e5820a0494072808500260094010801b124e247c8e588e9122e05cc046802b03624ea447e41739bda22f4042891f12020d9c4a486b90226112a092c0e5024a00b40828927122e042ca4c88fc824b03940428125122e249c48f89010e5631a4458885f07b600ac0b991c111a105ce042891f2346584a092c0e500260094010801b124e472c2e08085123e43ec48040e5810a039c0928105123e245c48080e509e6)) (q (ReplayFast.packedGroup 6 0x42f427780e90dba002c109803a85c709c40d580f10b1a0b8c0f28c5f0766318c78e84ff0ccd0b8e505858d04e22f3c27f81ab01a609c404682e31372298452984150b2916362c682708b2b01b43a8458d8216296a269c6df0db20aaa1fec6c9078906ae0d5827180a229420d5c98103560be4046827105f202344ec82f9023e0aaa0d5c98105f2023413881ab04fe09942be43e787c6297a13ec60904f90df61268c4086f33bfc1468e9684fb18442ca420381e25b2a0dfc4f92d95052625383fd01b214bc0df95cf0a7e56f2076c68f15b9014607689810406282c06982e9064205b424383dd07b643248368a5f10ce05241bc8a5d25ca26e4028827c86f3121c836886702da2e4413eca59205a12a452d41498642080c215841f2b52494452e40ed8406282c21583f1029229741b3837914a60f9c1be8a5701da26e413e890d23b2166c574886686fb0f9c1018a0b0856052452e836709de0df40f643e78406282c06c84f314ad0de61018a0b06f203642ee437986f226e41bec2031416052452e842b06ce09f492f8a4f064205b49e486b90d92295c5c984fd14a90de61018a0b0856052452e817709fe3d8a0a4c2030642282c07381490e6a295c06c837914a60e44ab24379864205b41018a0b0a06296c2b68b0881db080c50580ed0b2e134c52d432194c2080c50583211aaa296a190c203141613e409c84ff14aa294c277832114ad080e1bc8a5b07ce29742b795650406293c215858d14c2452c458885f2a7a1bc41be458d84060f9c52e95a9149e1cb4ab2837914b6039c90683712c6615de9d783f78de21e4c1ed81b087cf55941bc8a5b0406293c073842b1c462964816886721f2452c1f38a6086f3140c1bc43e799f60df630281b486f326041be83e714b60ba41018a4f07ee039c1bc8a612abe06c41b8879314b21bc467d85650f7a29721bcc3e706f2296a1f3c203149e0fdc17485772abd0df64c082e90406293c1fb837d14b615dc1f38a5e8aef080c52784ff2382294c45589b886fb0df452a89810406293c2e189df14450df627c8a5b07ce297c9068a6106f3080c527914b116a448cafc91d914aa13d452942038c1e0de41018a5b09fe13e409c8a53095a03c44dc80ff1a0201b464342038eee0fd41018a5706fa26e42b881fc86fb080c52b837906fa0fc4a08437d8406295c1bc817106fa16ec0e681d50aed0df635c820314ae10ac329877721ee1d4c52a420386fa2984277820314b50df60b686c92591080e279898109d6294c2f4837902e210ac07891d910ce43e42c680d1040631a41be8a5c8b1b294c8ec88730fb24dc4511437986f2294c2c685dd89d6295a2c6c41d14c21ddc1bc8a5309fe296c35f875309ea29522bbc22b13010de620e83790aee13bc52b457794c23544269c4f914a90de620e8a610eee0fb452d837914ae1afca2f88b3116a213c89184d30b1a17b21bcc42b14c2039c8ec886721f231a452e84f313020ba41ed8afb0ca606c41c083790f26139452c86f1127229520fecf3128bd017e0fe805e8acf15b48e343078c020c1a2a3c3110f9d02d633880b489733c1c08a4355847e0d5213ec1e314b5092613e8248812f1abc04b44718a8e0232182c0e706090bc617880e688773994046442d8d2e0232209d2ed01cd103e3bc8cfb25ea1cd48e643bf8aee06c20f8c08d077d0586aa8846d26160aaa07fc4ff027213e420784ef01fe27144e088cf137e270c0b0847103e2272a07fc4ef081e160427f813909f2104c216843b150e1afc06b84d70fa63cb407f443b81e201b421d8f8f153e29a422887391b02022c6b4442d85d204e2209c13909de13fc27c8a9305d23e3c542440f89de103a151c64d0545103e20784ff0272104c4df8ae71391104e27f84f908262a646a88a8c8827333c09c440f89fe04e427c8a87153e2a4c4e18aa308a201b41d38955116231a21bfc4f90e1e07441bf87932d961b7409241618ace11442c084f90bc21744a8f90dd06fe13bc37887010e160eac2ca88590e6e5c248328161267212244e1846f03362e3c0c6416180de28b442c884710aa212422885c7097203cc61641398a0613fc4c388bb09f2262434e816112d6104c4c9840f2a3e0dfc4c6870f08a226040a981388827140c2ee41618a0613bc4c584ff130e11c434e84f9085a0ef41db8981130605841f2899282c3261c8e0840f12f626340b08567082510b628188bb0d3a1604b84842d132617441bf87010e161652216c50309fe261c277898b09f2262434e877107ca2604794898d0f8a11447ff842d17491a7e54a8a9f260a2a2234ec50309f226244c8872b09fe261c277814d1315177627c89890ee213fc27789871842262a2cbccdf29d10dfe2c0911d0f2646dc3bd837e8b2b0dfc2a1c2d90f2d104e2a185970b2a104a2a1c5dd0e62150c877448b8dba076a155c48b05551a6e57189af01b2266a349d367156d1a2e636826d04f631fa1a6c15106991a1611a8d42875326f41d48a7e8cff10bc513467581e239f2339c3dd132519a61ee8a8e80bf58ec02f464f98ae1e1c62d40538b6616c4029864e8cc335cc3c38d6e81cb0394940465d874a0e8c4e4465987ba2aea328c3dd156d06ae3288285035519460d5828b1d11017e04a805f004d16f65b68b6f0b79193e65f8cbd0b790a266cc8eff05123b4a131ca3104c6) (q (ReplayFast.packedGroup 6 0x16cc3cc81eb17750c9e2a2854f06ae129405283270dbe08f2193c2dd064d0d5e05283571c9a0ee411e8327864e00245e043b98a1229ec1ed83dd03622ab2193c23d00120c9a1abc4f50b66168c3cc85090aba2a545568ccd06530ca425a878719710ca63c38bc0864f2e842898bb6814b0c9c23b832880f316d42d8850f00f2043c052802686530c9cb12850d0a1215442a283290c8238ba194c3270082540c2d985a30f3202342a283272c4a14242a887632abe0ee2193c329011a0c9a194c5450a9e132c25243278a8a153c252863703f6143428485a3064e57dc391867106ad0c9e71483d704e20ca4600832719450ca6194833117ed0f5e2a2854f094a38a42d985a31c3a1e5470e955f0a12157453d43bf8da619bc86343b98df233521d6c7972bed0e1e1588be6869f3314128867e83d71e1c5564105864e09c2012c08d03d60094082426584620e1c098895b004107ae6778265011a03bc04696cb023a07aa168c36310190aee83a83148537052ca05428dad960232118c34f1b520082109cae513622672103c4851c6600bc3e441df993e08fc62b41839c260a340c18e1283a718f4025821682fb1ec43d7854b02f9033e2f085090b9a033a0e7c1db0a3a02820d5c5d1082905860e98161088a0be427c808d2d9606ac0e796d10db606b20e7c1ab03a6058422281cf0db65b420e7c1d302c211140d582f909f20234b6584ff0e8e5b4494b86370a6a51320d5c1d302c2111417c84f9011a5b2c27f92e70e8e06ac1f581df057651320d5c1d302c2111417c84f9011a5b2c973874703560aec0ed41618a0605840e992e7005a0a6c27c808d2d96073c10389930de64f5423c82d0840f073c04685d107d616420e7c1d305360fec97384ff09f202340e7888f2aa2081c1d941cf886613e40e7816103a64b9c016829b09fe26244c9897b081238ec379900a839f074c281829b09f20234b6582310866073c36e944c82c313bc0e9816101e20a6c27c808d2d9608c421981cf18fa084c0b886dd051719ec6e9421383a60584078829b09f20234b6582310866073c84a8c7d217a03a400586dd0766374c10983ad0cf508c627c8231051615620b0c4f9011a03c4b6581d325ce00b414d84ff07ce32041dc80210dee0efc0b093d50a0a11d41eb43bf804213bc27c808d01e25b2c27f86dd077e11dcb26965307650efe1f48e25077d0f9e27781d309fe03c404584f9011a0e0407583e7080603dc07880eb1a05100e07896cb00d6273cb6c8d7487cf03c473843bf81e203ac3c98ae519fa0a4466c429b83a64b9c27c821d0e8e02340d594f505760ecc14d81ac8767023401d811505f25b2a15dc5cf29ad06ae27c808d0a065b2c0d58137826e0a8a145c08d0856092453d846d07d614141eb82698d0618f421f4249811a15e42e68248846313e415180df0c7a087411884ff140908c6151808d085629ec236850504610876134808c83a71d1c0e9821d03ce13e404696cb04e71254326421d83ce13e404696cb01be087479186e0843b079421581e709f20234b6582ab1c8e0b6c53d863701be04942fa843b04fa53d41eb94612ca5074e04681d308f2079c27c808d2d96122a0efc6410d9653d429a41d384e610e421b81e709f20234b6581df0e8e10ac0e9888f05b629ec14582bb0b9e11d431e94d708b6085c19c93d904390c5e13d8dde85170a4413c86dd1f6d074e0f384f9011a5b2c0e9427383ce13e404696cb07d606ac0e9c1d31eaa36e20e9c317011906ae2e884b10119033e22684bd019e594a01cc3e700721744258403983a611d4a26402184e202341d98039004213e4138808d035603c40f284372d960a2c15582a309de580413984d3082e288a139c8a504e50a2e1388039035600840eb808d092e0034139804103ca15040a980f109f25b2c21a8437080626e2139c6830859075e0f2808d0a82054c01684e901e213e4b65843701ce037c1eb8641095e003421685f50c2209f438f403983ae09c401084f9007202340d580f12d9609cc0ef828b035603c401084f904e20234b6584ef01d605e406980d715a50a2e285885b1ba509ce1388021035603c427c808d00725b2c0eb84ef04e6084c285800b001a374c074909510b509ce1388021035603c427c808d2d96075c0d641cf839e02320ebc27103ae1b7422041d784e200840ef81ab01e213e404696cb092a00e4138827310b6075a139c27105c602320ebc08d0da211d40eb828b04e636ca042c5892e1100862ab8085004206ac078858d0dba0efc151458d84e20f9c046455784e2023423a808483af3c5c7a182cb058a3804a5c8f0a810b00840eb803904e202342c6808510b6155c2cac59504f609cc7a045959e2e0a347d64085804209c40468595010a04522cac2710b1a008404684370aae4a6a2c6c02103ae00e4138808d01be216c7504417882e3682010c271011a12541388021011a142c0ed4021804209c22c5c187001a57aa2acc08d092a09ba20bc2eb082e36741268ce2882f0a2c6ff80f31a5d0bce1798dc4882b12f43cb41d783ae09c404683b3835600e407889371d5a158c11285590b16074a0ebca5b04e2075c01c81ab1372288c52785712c0e1f7c8a0881310d650ac52f96432e0e2982171c085054500e613881ab01e20b8c0858a5b02e2105c04684f903be5b2c3ea8039039e) (ReplayFast.packedGroup 6 0x1b4c27c858119fe007c97c40c78d821b1427c87350b021b3436892bb087e33fc19a8705070502ae4f586cf01e213bc055899901d61cd427f858109f2024c6c080c701ba3af47188d831c72046625a8a7681bb27ac36084b9015627ac36280f109de008407384ff0e6a16042f295f306b207a467f92f923e625a4a2181932049031e4f580c70dae0452063c0ab02da039c0788735018e07a406e80df06b22c5206ed5310b4233fa063c0e72be60d2c06f953119fd02ae5e580f109f2023401285ab2d96031c1d940a581e213e42778581014a02ac0738bcb081e03ac1098a81011a00942d596cb0306031e06f81d72be502ae27f809301e213e42c0837f01560ef416f92f903f607fc4ab86d9076502ae54083bb05e20b52052c4ff012603c427c84ef0b0231f403080a506fe2a02052c0e7004227ac20783770d722d745ab8a8f0a2e2d5200fc341059e007c00881ff018d024e27c87350b9a0614b518a0501ce0e7203cc3ff2d59014e02b802680630d441dd853680531a1c37040098b66168c32083ac800f001c28484f508d9001e27a80a5000e0d1419c8009006201e4014805318f631c4a208a9b096a2eac14b813c80a7120427a80a5000e0cfc1a28339001200c403c802901261a3c2da85a301560374128824f046e014c3278655295a1e1c5cc40dd815601e401480a5001202340038339068a0cfc27a85090aa2037457f8329052e492463682d3027d037624084f5014a001c19f8345067200240188079005210bc04940ab890213d40528007067e0d1419c8009006201e40148093011a02ac14b8c6d146a094412783cf191a128c5c240ab885e2d545838251049e02ac65984a3171d02ae25a8bb909462db2049c08d18e632646518c890f0e0f3c6368297176212d45aa8b1705de392203cc5b3014a001c00483450b4606c43cc402980620294004808d000e0ce41a2833f0a1215442a9802906f601e46368299199631fc64f842f24920b4c128824f197a2fb45ca40798aa2154c0528007067e0ce4014837b0062002402581fb04b232140498c9f054201e46d18e36812702940038339067e00a400483450aa202342848545085e0f3c64980930ed2323412882d2812715442a9837b0caa422c11e4029814a00240038339012631b401482a10231024e01880a5001202340038339067e0a6463f8c9f191e10bc0498af518ad024e2a78545294651cc252402980620294004800706720cfc02581fb04b200a404994a300f3153c2a284a500f2016c7878c10812707ec0528007067e0ce400480310052023404994a3069d024e0528031000e0ce40f54029811a024c01481eb1e1219fa049c25901ba368c1e78c71057a311a018c0a50012001c19c8481053a0a4c14f809318d90026052800706720d1419f854f0a8a00c40e984a51c9a02ac14880a5000e0cfc1a283390062074c004813b0506420c63641d38c6e116a09dc0a5000e0cfc64f8339191e315c1a985510aa60dec1a285450ed207e465e81df15f102ae0528007068a16cc2d187990062002419c833f0aa2154c5e08baf17622eec141878718da420c1bd8ba706a649245a687490dbe2ee2018c009000e074c0188bbb050e2eaa018c285052231fa004c4f50a9e151400480310d1651dc08d848d094900c627a854f0a8a33cc252811b2d9500260e98007814a153c2a280070676002401884a5027602ac679826c827704ec2a2854f00621294004832717560a4436c8c7e864f00c42a2854f07ad0a0e13d8279177504ee052800700120cec09d80ab29e609b60f58c6c8277029400383410aa600c4829800909ea04ec149829918e631ec63f8bab050612d44e0413b814a001c004833b090231b40f5829f012500c600480a5000e0cec0188e4d18e204ec14c813d879e31b209dc0070c8213b2018c0070c8213b400480a5000e0d0419d831109ea1204046813d18da0a4c0558c7317e631ec6388c7f175600c425a8453145629dc41983a30fb604ea09ec0a5000e002419d813d29e607ae1e78c70827b1204049c13d01260f3c6454093812604661e78c8e812700d425a809308a500260528007067604640f58c6d001207ec6cd83cf047b0ac45ea4009814a001c19d81eb18da002409e41eb823202940048007068219040558bb103d62eec276829883d70a1c046842f09462ee41288a26823302940048007068216d42d985b10a9e154c2d18545094a414c08c80ab17622e842de824f085e05ec36c8bbb050e02344ee4119814a001c19d8c6d0012046409ec3cf175d0466636826d000e15142a784a50c8207ec15083be80530f3c6444007823200a400380ab18da320c052826d011a30042a9813d173207ac19990531946093c0bd842f13b907ae636813f879e324a09ec1190052001c0558c6d190607ec6cd83868233001c27a854f0a8a33cc14e84a502325b2a014c007015600a411e813d19de1a2a09ec5b30a12168c150879903d631fa014c007015631b41368028815713d43584029800e02940fd82a1052e083c0148d9b18da0ac45f540298a9e15141df84a4800f0294240854f0a8a0d5c252832707ce2e041f480070db20ee2003c3e906221424004802917e631ec22a8833106e29ec3ed87d1027a04fc1ed8007015601ac51743e99782002464143e78a8a153c1ab83d78dbe12921dcc5090b46))))) (q (q (q (ReplayFast.packedGroup 6 0x10642598785202e3d348108e8100fa11f200bcfb9083200ec262800509661e1478f8e631f663edc0fa86270cfa1a62009c7e903e9001620c803b002e004c00280e707aa030c0ab870d0282106a002c08d025e004c20c803b002e09c40618157213e15fc04b80bb01ce0d6cb0f85e7241a13d464b82c700ea29fc513839f020e001487b41078bce2b04a8883c308420b5203ad20d07e20234138820521ee00141e18d08802713e4163871b0de207449068135011a13940a881bf025e023420c803b018202ec0618135002e1bc438d814309ca01d40b28719068604542eb879702e6004c0e581070206086a009c631032a004c0dd4167820e040c06e4151946229f455a8aa115522ac439588d30ad20e9491b41438032244c44491ca82831df42d68157213e15fc04b8167072e0b62097c4190076030427c920d011a07bc20c8793084a42ac195412d8482081a00bc4f90a9a04c4096850f002e106401d80bb018202340a885e7025e05ec27280e9192a05ac210819303e606545a482650282050c1b9873d0e4618cc06e80be82f713d4408412f825e008c28784190076030409881510bce0c1c046817b03260e640f9417b802e106401d80c102d61394a064151811a07bc212832a819f1d7c3c9407591ba0542039c139146d014e6b7901b04823e12017c08d03be00bc7e0829100a635ba017c08d019e05ec1488d6f202a406c7c28073005e121402a84bf2a3601d419d8e7f0f8608847fa417b9bb2377c6ed8ce51b56189c242802f00aa192cb7040cf811a05ec1488dd91bb633946d58055019e36641aa84371ba905ee6b7807302f6118473f403189f200c412c84ef05f213fc42089870d1e262445d898b06e20f14309898c8063058401882f989f20be417f808d003600944c48991132613fc1dd80450e2a1c4c34884651c76405217fc259003e264212cc25913090be63398161130900c600d8031132105e61c5817914fd0bce02b88a501d10bc617484d885c71204291428b866618b213cc48d052d018603089930ef2263c4b583d900a245ac4c682792b3625ea13cc3d900a20f6c0e8896b085607cc4b28983071a45820f3c3d904e106fe4448a2e833306fc046416d92b605b2022c7650332123402290bf0e061ce40aacf2503cd01160cc848d0462011413c828b04ca08c40f3970d02a90a2e1a4828b166a1ccc184428b84ca562c11842798462099455e958a83330664269427784f23edc1488db8833318dc0fd82170996002c0cc970306b22b1c2f18217001a594ca26843704ee0a2a13cc279062d066623c80de8327064c0f9413d89ea066206ec0dd02790b5679b8f71046a3fe209ecd37027a20c4699413d849a259a04ac4851f6901ce6b790152036377c7c2813d00e5014e12a901a807b00f404a805285a713f40f942c788321e4a014c02901bd006e00d8020857b12547e842ad8ba2150a153c3db14fd0a3613582f282f305e45134287867245d2141c2ad1d7101ce310807281bb34dc12580dc84bf0edc12f426d84da289a13dc1af141d000631384b50d2a2214000426f82ca108a130c26115061a04531426d843e298a135c285050e377a12cc139132901ce242864b00e619aa032c52908323aca031c06500c65c3ca8841d79f5235342428faa82fb075c0be424982e21d049548c65037108f637881b4842719d44b5898700e238aa002c6e7060a001439141f9930a02a453b41eb89fe022a0f3c265202600820efd007052237420d5c5850355075e0eb8f770466358a0ebc24d0d0906ae3b194c7059d05f60be8f3e830b144c54a417d9e16090469a41798726298a0b6c349004104ee7a48f11048234ea06ec23f04aa34aa067c7ff104612143064073890a21e443d882f0f8e38cc0548072807300e409d8039011a05b4124850509f211b410e813f07f205b427c813f01ba180414681e7019e02320b6c13f04de00e409dc43308721b5c0be40cf8bb2000a01cc13f007202340df801f011a04ec39d8179019e21043a080df0076112c0b692e7086e374c17f8f9a819f06ac28e80cf02d905e60c2803902761d0439d855b0a9631f4046801f1e4a151c137885b03ae11342318cc91e4613840bc81610d35075e046803b0b2a5b2c21b8c14830b13e40c281e5011a00e4b658c7d003e058427784ff2da603ac34d808b058e33620c2c039011a5b2c0c140398276152c3a0873b011a007c15381e72d4213ec8fe8025018e05b401c818388f2513201ccf250a8e00e20b6d4f50e3a3994320803a827f13e4012413b82760be4153413b89f20234b658c7d09de03ac00f81610d3613e4012808d2da602346bf827b027635ea09ed0230e92406a09dc08d1e4615d206ec56b0119031e09096ca815702ac5fa832d185102ae18d831917dd0296339898480130d04004409d892a0b8a049c84f09b5007e00f8093013a140c45d409d803e160420793608127007c281806187ba0f8c0468984803f007c1ee801f085613fc04980f109f213bc2c080610cae2a3c5528b3d2abe0b5416f83b10702272c53886750139018627c877909525b2c135401f89f213fc049801f18fa0184277867514ee29e456d8a7b09aa29d200fc0a50f0a03c427c85810156007c04680250776474c2d596cb1c2a104c16a401f8e6a160400f92f50f62169c8f0892f083d007e36286c1018e) (ReplayFast.packedGroup 6 0xf145b487928333005c05f922f14da29f44898371241a2a5c55483db036a1bc41d5904d112e3cbc0284195802e29e20b9c01700a209b412b416380de01420b0c3dd027302fc09c8161156e2ac49178841238229bc34789c902c626440ee84fb09e2239c9738a9915461ae456e8aaa82c757fc37881630fc20f6c5ba904d0a9a1c6c54c83ab1555058600f8ab3003e57445368b9115521de405f807d0e1e1e54028873f0bae087c54b951f08a23df209cc139156e02fc3bc891b241a0dc454c8aab12721bc43c982f52a4904e60b08139124206cc53841618e6a058408e815b140624820b0c3ef0272272c1c680bf28422bea09cc173023902fe0ca80bf02721d1c1ee816082732a340ca8669032a240c0cc8371151204e4508922f14ca0e3c396920d150a171c1ec8021064615dc54541bd963606d20d9c11d083a0ec417e4139833206540d98a8b02720fcc0de8987137e4ee48a6925d150e2a3cb078a8c837b005c0de8139036606dc0cc8195120607bc547815b12ee2a320dec139032a06cc54580bf0f0a261c0de8160827304e40ca81b31516066490684f3150e052454241b38a0600c42778a8709f206540d98a8f0a722a120d9c017032a00c40cc84ef150e0354ab187f1100a06dc3bc879109521ae416b4199817e2a420bdc017084104e63348194817f06541fa877702f604e427c84ef017e2a120bdc19502f62a340cc83dd07b607445474199ab2e065600b8a7482f7005c0bd8a8f03ce2a2c63488b110be1cac0ca89bf07ee584a0cacc69116a448c8af902d151105ee46a8a8a81b70ffc81682e901b5059e1ff82e92d5505864818a8f15222a341ed8106817f102c54340a9802e07ca03cc01713224c244b5915f03cd01ce00b81b703de10043ce808d1de101460548167146e0ffc0398a3100a228940b08a33071615bc5ec89f300f228d405f934880a30144519816182c202ec054417387b60742028c073146202a402889b50ae2059c51b83ff074e2f644f995a7269210c451a80bf8de205ca028c161017e28cc0548167146e01cc518930d07b2170402840bf802e058459c80be80a328bc8af805082cf05840b38a25015223ac1b8807314624834b19817b136a15c4896886b10e6217c415861705c2041c0da8a330de21cb4b09417b815223ac0ad8a3302c2059c512872d07160dc4517807314624834b19856f225a432c435887300a2217c41583852a7a0fb4378843102e70b840da416781524834515807314621d049179243140e0524516415b85be0472054c017144d01ce03984f9145501ce0398a37003e056c519407389de005c3ce8a2700e6005c0788e6d002e289c0b085d102f628b42f480a9017e1ddc1fa816703a21e8451988b50fe605ca0bdd18525ce03fa0b9c017144e4b845bf83a70dc626d20b3c1610e561cc451989a3144902a600b80f109660bec0548fea82b713e4515816109fe28a447595ff10820dc41e283fd0de2056c517416382be1f920b0c0170bdd05767688f791c8904fe00b8a80825f04fc097415786c64174116415180de0b220a6c01701e207cc7d741439f0212147be4141a0ea409209fc32f065a3a0a097cf4f06623952096c12d06320cb411a944b067a392a096ce8506320cb474e833d1c81047601080e702160f7c083410b802e0f82083c1b109b903be223802881832b4436286c1059d01166ac8fed1fde371c7b48ff1096a011205dc3db07b2074401040ad82d2058c18540a1802e29da04bc11d06f101f600b81e680bf1e7400b8ab50e5629f427e84f30a022a5c550814d15150156170805f00aa2ad202fc01700be3d8c02a865909fa06c43c986f100f9015602a805e80fb497c1ec832122be58cc87d8a73155e0ebc0b488890a2a04d43c18e0880bf005c0db81ef05c20b7457589771002017c3158a3480bf06c43c986f103660ba44ca405580aa10bc00b84011ec6017c2b789f306ce06dc03e808d802e109203ec0171ff618741d78e7b13ae09c202fc2e5146101560db82e504c5011602a812c80733f3c6a984851f9900de3268495051900be1de946a80471de41008011004607ec073891b15ae1c3c8b5834c805b005c20f402592720cc49814017806e140c00b401b93b20a3a00bc01700360234050808d0a3a005c04681db00370a9400d802d077601f4046888f07d611c401b82db09f21604012970901be011421b8641207e374c10b800b04520dd402f402d806e01f4046888f00360b6c0f284f902c200b4b6981eb004a5b2c01c8075044609dc21c83392106074c017403989f200940b0808d111e0b6c01c801b07d60874320833b0e3a53d410b800d012e10dc34b950d169e374a04bc42d01bd01f6152807d006e023409f944c80fb066401b407584d6371202fc037007219ea01bc08d04b600dc02f815d011a0fac559810b0ac602b47ac405f854a00de00b81cf0119005e36e808d092a0234077808d092a33bc32640058d52028400240138cba0ea2002c419002e0014259878500263c7c7318fb703ea1fec3dd85f880271e141e68e7b1e8a3ec4009900e802f139420c81150dae02342a68421083200ec2628005018603042598785002e01d416582c5022a00ec04b80370c46017c7024037806e01f204bcf8500be38e203ec629063e220c3fb8209041640941b0836d0dbe059c2134075898a)) (q (ReplayFast.packedGroup 6 0x1e4c38581d1023a008424180dd019e0edc042815109be0864004800f20aa428c00b8e6d00a20fc42108039008a1b5c05e80fb03ae01bc6b282c51a8505460d880dd076e00ec43b81b101ba0edc06781d1023a014404280eb802e0fc4210817c81bb005c2c481b10f261c3438581d101ce5c2402882ad16f2546c6608229043502b62c481b10f261c2c38081d10042039c241850105ee13cc155951b04321d5c005800f07422ddc09480dd0c8e02b410a4085802e01442c481b10f261c2c0e8811d0042039c24180850a020bdc27982ab2a3608643ab800b001e0e845bb812901ba5c24323822902d209bc13040dd8f2600243ac80cf031a11fc3704085802e01440d887930e16074408e80e7130a037486e84ff238213bc0ac80bf084a26640758ae1010a01bc0cd8cf681bb005c0e8898500a216240d887930042120c0a8817f017e01bc0c480dd16f2033c1db9605015654445e48d310636341a06ec01702a206c40bf818900a207444c280bf00de16243c9870d0e02008466080dd019e0edc0c99505044a2f2468a40ddae1208a426980dc831306c43c9870d03a2204433381b10f26074401082bb002e1e4c1db8e53214638fa0bfc01703a226140d8879300422f3433b95db031201ec0e9817e83b7581418a41d3832e0cf47878bf88313005c275898500a247cc386802102fe0cf46608b87044a03745e481890326072c4cc8de882a3005c4c281b10f26546c0bf80170b1206c43c9951b03a21d5c5bc870b0432003c1db90a300a226140108151017d05fe00b8025039e09c427581950cee03c406b817f23e601444de81f31ea201ac6f182f31a0905fe00b802509d6065406b8391029e1afc531841100a205fcb08876f100e43dc42893f10141073e33b85850e1e308c9cd91b707a106fe3318b2b00a106ce00b80a108a224e437887930d1e06c40fc84ba82bf0ef4034414f802e2a0a082c01724f9020604080be8097005c773804b1d2e0c94138404b802e041400b80e71c9e1bfc2fb804b004e04c476f831304e1034e5ed801700a20f040698e9706320cb476f8e4f02620d8c0a795aa81a7005c1e083c900a2034c727833106363c0c76f875f0eae0d8c77e8d2904823ab2069c01707820f2439c81532a3618bc7b340bd802e0bec14940738b4a16dc3cb406980e601a42778aa280e72ac405e8aab00e6286c0348aa301262ae48168873105621ac41e886721f2057c1ff856500d22a8c48e89190f46467c35d86bd0a7a1cbc27584e5017e2a6422889390ace122430f85fd04aa46d205ec01702be0a9c5ba83dd156e1c6c0da409389d6008a039c15f01262aac03981990ca101ce558815f157201cc86f80691546170c05e4093956240b4433906d26a2034c04989908213476405f40bd89ce2a62049c06909e62a8a034c4cf00d2024c0af80bd156201a40a48a99241a194205ec15f00d213fc27c80bf1eae2a62049c9ad15720b342ce809280d3133c50d80bd135a008c27f8ab102be02f450d84cf135a008c35c850109ea264454c82e901ae0424afc886710e621243ec927109a201a4328815f05d2246c1e2877924d60dc491787930f560fb45558a6f0de2152c2af843111120e341c08135034e272205eca1b036602f4558850109ea264454c80d7172506f61ae81b4817b2ac40af80bf017a15b455c83ff03fa3c842f941b3943613fc01184f9017e2a646a88ab88127036416685930aaa16643f8853d0125058e27f802282bf005c53f40d181a2049c9d340d19da604846cc406d802e0d9a011c017016613bc27c80bd003e008c05f8a8114fe29dc53c80d114c6057c2e68503230626144de806d1a7e1f7c4248adb1859057e00b8a7f0e5a357453d83ab10ba21540af8849137a160c61640d1802e02f405984ef14f213e453b801f14fe008c54080bf2552092435c8e6f14f502f61ee80bd0166008c05f8a7101a22cfc4c940d1883a13bc95484ad154a1ae417889ca817b008c1ee80bd155a02cc05f84f909de2a6c06881618a0600c2068caa510fe058c26a40bd87ba008c05980bf25ce0fbc0ee81d9132621844e540b3802e008c2f58023016602f4abd80b302c2014405f86650ae647ac576889e8167005c02880bd004602fc09f8a63036617140de80d10cca0e4c05941bd802e06cc47f8023027e171405e8a6300a202fc0ad90e7137906ce00b80230bd5041e00b89db020d02f601180bf030206cc06880bd028f199402840d1802e058453f40bd802e17ac2b683e10bc6034409f942b10d620f405e8195237201448dd8071130a2d0c4de40bd802e06040d9817109e61b2416192c92d76169c0f983af06062b64070820d017a051c1188c35211503461ee961510ce212406841b987e246ac02840d183724aa406886b90d921c9c5524139ab2a46ba083ca63072a26f2012c01711fd008e3bc80bf0046140c25483db002e210434795ff0de21de42548199241a07e453d928914ed008e00b922f0ef21e14012813914fe008c53192f5020e33ec791825b07f6237c0284025804a06663bc916b01ce0dc2012c199245e483405f9633037a009453d8a6b07b61cb41c7893d036906f60cc922f241a028453380ed87b61cb41c781bc804b00941ed823d1271009600b80ed004a09c2076c01711fe06fc35c86c50d821b241ae819501da1e4a0dfc01711fe) (q (ReplayFast.packedGroup 6 0x3bc4aaf8051284210347698069012e1ce4015876d13961b7c2a4803081ab015406a89651575035606a802b027e1ddc1fa822b08162acc27c8a9a81ab015409f80cf812e50847694055819e2aec02a8a7123f6036406a8a1d03b22acc09f80cf15760754015822b154a47640b3c4eb017d035602a80cf00ff44d455d405581b2015401581e31566033c55d813f03aa355450e4055819e2aec09f8055154a01fc1158ab280ff01fc05f8055154a03640678abb027e076450e840101aa49bc3e980dba6e2014202ac4ef00aa01fc05f80cf1576036409f8ab30ada4764433886b21f220f4028806f0eee0fd43d0853d2abe12246cf84e51679015606c80cf157604fc0348055143a07643f58ab280ab015401580cf157601a439580db25ba2a9206dc055036e13bc08c405580d2033c55d813f01b2078c0ea8ab3143a14ec02a840123b6014203fc07f0a0213fc08c407f81b61ce403f86b901b2076455981d5005605a40678abb027e0ffc1158aa518a212ac55640db81b2076406d8ab280ff03640ec8ab300fe036e03480cf15760754015813f0d26059a03fc0d903b22acc0ea802b02d2033c55d813f0e7201fc06d968b04562a9206dc02101b2076455981d50056033c55d813f0a12036c556407f81b2076455981d50056161c0b480cf157604fc490830300fe08ac55284732452038480040cf81b2248406e80d9019e28740ec8ab3027e06e6b0a8873105606e2067c0d9027e073c06781e300e5033e0db8119027e13bc27c8aa5019e2a6a0e7c92102b60362073c9df00a103760ad806881b3037406c8ab301d602a40d589cb027e29c455d94210e89037606c80a901ba272c559813f157615c427e8a9b0b8644b4439882b16be014206ec0d901d602a409f809707b60f4caaf40d9827e13bc27c8aa51536036455d84ff0eee0fd45d280be81b3058c50e81b701ba140c07540cf8a0600ac06a95630fe2213c616809d89fe02fa039c069156601cc015809d154a0364ab1852f066d027655981af07e6139454d85c3115a4f3c028407380d20fcca64882500975564028400983ca027402580cf0dc201cc0e780090e1e4cf4295404b83ca073c039804b00121c3ca98805102362022025c1e5039e002404e80730e1e012c2eb852b2a62014404c93f31011012e039870f01ce1c2c13e83990152012a0f2c1cf001201cc38780210e1a025c14a829d000a2ffca238140839f0274039870f0116006c293828c813b01cc38781b1039e027404581b0839f06c467789d90117025c07d40738f2606c435480732d9601cc3c981b101f601cc3c981b10036193409281f70b161d941de81cf011501ce3c981b1012e006c677864d00e61e4a045c08b01f600ac02880a9042609d20efc587017d030608e80c1004507769d08d2883b7090c02841d7877a40f20d6c22706ca0db40b641838ade15a45544097824e1b7417b8183035a025c17b418382421b740c182f682d7162403141499a0638c42428e348287050c6a4413d85b21492094c01b0d62032a084c4f5017d03b61a09072817704a45ad802a8167199403440798a0202fa030c16b080900c62c4813d0ac100ae018802b017601f405989ed00c202ec4c78079131a17044ca90fb00d102ce03080bb1312263c03c898d0aca17044ca877707ea40b4a1f8bd310ce21ac4c1806921f220f438787a10a7a397405f85670cc63a5203cc079021a018405d899507ea263c8af85d512d615c405989890b8650fc5e9898300d205c439c8b9f188a4fb424889228167018405d915f12d601e408689950eee0fd445d80b310ce43e494f914b00d20c344c140b3a4f2263a03cc061017626544c7897b21be2efca4b85c310ce26344c4807912560422030c061017602cc08c897b1176263c0ad80692c9e497c906877913064f244c486c90292262a030c061017502ce05d80b3131a066433940b38176263c45d80b30b8200ac9178391130603b4034412b829604aa0d5c5010045030633b8ad10e6a1614b7880c10e2606ac30483b483a70bdc05d41d1808252b460d85ff021a08620c9c48101e2022a00bc0172905004e00b8012831b005c1694179802e05e20c4c01704f505fe00b826c82fb005c56d4177802e52f20acc0170bd5054e00b879082a3005c56040af802e02ba09ec01725e504b600b9054821b005c0864119802e07ba07dc01705f503ae00b81ec81bb005c0f440d3802e29f205ec01714c502ee00b8984816b005c50740ad802e0f1a055c01713a502964318050810b005c4de4073892a06c2022ce971a5256ac1268ac71df900ae00b80a48053005c2f140078a12001c3ee4009802e00240e88021005200ac0f980d28057005c01481b10f261c340e8800902a6008427c90dd09fe547c91a821301760ddc66d8d0d0232343a014c1b105ee0aac0e887930e1a00240a9870b00420864007802920ea0852014c1b10f26074406780290055002605681b103a2039c04285890f261c2c08e8073008a037400480cf076e02ac05a82d9058200a405e86d70d1902ae00b8051004206c43c984832c0a03ac82c9055027a02aa022c0170362074404280510f26047401087570076011433b84ff2bb601eca3981d303b6394c21083f1025a3a3a022c1b10f2607443ab870b01ce59340c480398ba209f41334009802e02fc2c481770362) (ReplayFast.packedGroup 6 0x3b341448d950f0e007c030833317ae137c296815d1d92061c06240619da23b343c3801f242607ec6048c0b1d8601cc1e58ec7021e1e642dc87790d12005404681f102e20182087ced10f0e007c2eb85d508da3b2425a8a9502ba0cfc01040d18002020c76180d106ca0f2c76340d1810651cca5c8b010176530ca03408380020d8c1459473160100062fd810f01a23b2c76282551a36020c02d80010c7a13b414c9473008205a4498940682d33b14793863900d1043e0878deb1dc208ec74f410f9d96101c762408385ce17ec020805b0106021c0ef8c0928e605a40e8400181a23b2c76282551a36000408d8288800303447658ec504aa346c11f8e9b00b617eca45811b1b2a3b34767867d036651940008ec881a30344128823b05723a7c02d81d529163b8c08782bf1be507562fd80d104a20ae4020823b1d3e016c6088c130106021c0ef81d501a2094411d8e9f295a0ae2068c5fb1dc2093c11b8d231d4a016c11480410cb63be4068810f1bed034602d8c171832020c04380d103ab42dc0b49472839f3f5c0e18eb11d86073c1588df0839f51c41598eda83873b9476181cf03aa3b640e180511dae09447108ed483ab2fb40e7c0511d86347405d824529863a2a0e1c3ed065600a41e5805103860a4c745824b1daa073c1268d1c839f303c606805b295a51cc30a865f04ce003404b8e51033e020a0e1c05107963b0c12881c31da904ce9098132838705441e58ec3181e30341b5836900a22d1c12982471a3a3a2c02d819f0082022406841c19dd23a3c1238ec681175a14adf808a837b016c04340fb9662158404380fa825715fc09541b78c7e04a2040c1df0102068a0dac3dd003d03c607896c8810f03c4043411981e23862041c0f1010503a607880e8815303c408c407981e202a2015c07900550206040802a836713f401541b189e600aa089c1130055047e08f802a824f049c0154121824200aa087c10f0055048e091802a8237046c01540b7816e00aa08bc117005506be0ea802a812f025c015413f800606f2060c8b9018104f609f813c82ef09a414c40658006019200bc01702ed06ae001845e830f000c2664029800600a20a6c003093d04fe0018418810f1204043413b89021192094c48108d504962408466817f126c05f4105893a02fa07ec459017d03ee24980be81f3124405f40e1891e02fa06cc4a3017d035624c80be81a3128405f407b80f602fa067c57b017d032e001858e818f32942178c84817304ec07c824d1e65022e03a801e80ff3754a1d8e2c80e73b0c18e8ed080db000c0da405f93aa00c600181b08037000c0d88ebb0f25000e001808b00361642001c00300623af404580368063022c3268cef00bd000e001811f00da00c201fc1c3007d00c6045828d0062017e04580ca8063006c02f80b90061017e04581288007022c02f800300be01cc27e808b0d6209fa02fc07300be01cc67781e080e7022c039828880eb0024034407381161254b67406d811609ca02fc099030d015680d8d6f090a405201fc1c5038e0aa2018c4490f2d006e01f801b024e03ea00dc01b052200c477f403f803600c4053828c8063006c053803f00620af431e84ec807f006c05385d50bae11b415e403180360a1401f86d9006100fe36e8fd88063006c142878f014e17442ea85d70dba3f946ab8fdd090a002405f80690a02586401596d7029a144c4168ed2803700c401f85d700361ac467780ca807f175c063403180aa00fc01582dd006217442ea85d714f60284069856500be13ac0be80fc80bf00c42eb85d1007e034c2ea8a7b205a21a442281b3017d00fe01f805580ea01542ea85d71f321b64236863d1bb6376428080bf090a13b46724055928a00aa018c5d7006200acb6582ed1b8a03ec018c0310bae025c00d80550d621e3c0654055812e006c67787928063025c092803100be1e3c14640318ba216fc2ea800900d2060c02a912d10ce21242e8800900d2025c2ea85d70b7e140427980bf00da00c4557869f0d7e2a7a036ca9d2d622a4a018d303127204d4378803080ab025c2e8800900d2015450c806d05c2044c279889b1af9017e3c986cf078901562e8800900d2017c0d58ab4807f0b7406840318baa175c7cc846d0445008e39a811d02b600bc49783bd03f6202c028401f806229c400f8a1d007e2aec01181ab09fe00ac5598055139601cc54d8d4500a101ce01f8abb003e287427a802280ab00fc55d801f143a008c27f8ab3006206ac0158a71027e24840ad80690ade0fbc02896c705de20a43de91230de240b4a1c8aad224e2a6a01fc01f143a015409f803f156613e427f92e701fe19b459e8ef4807f00fc552803114e21cc409f822b0a623e840158a9b09ee02fa01fc13f0f3a007c50e803114e2015449084f30056337417480690e8a272c0b2810500fa059490881d72cc600fc070401f806201fc0188a7100aa01cc559801f09de13fc0348aa5017e0704036802a80e7015409f8073019e00aa039c5e90062138c5384031806228740d7813f01aa01cc27784f9154a2a6c27f88db017d0356018813f00aa042c1d880d5003e43b488680ff1575035650e8055027e0354015809718a90356559813f090e41b4aaf8867205a57e48ec8aad153624ac05f403181aa2a9427580bf01aa2a940498abb00aa04fc1f885e7183a)))) (q (q (ReplayFast.packedGroup 6 0x134171804f00d601740d98793003e056408583dd23ba32b44358a7b0eaa3fa4042405d80d601740268053802a013c003807b016e014a03dc4690bfe499c0038051010e01de11480b880d70134260852102490176003804d00d6013c03984c50076099c30081ff05c6182409e801f0252146c284861109ca014400b806f0b721984b1a80cd00360174180816d06de0552039c469290e523c09b402d800e1724016406b809a013c003806b098a0484234948f022901ae026804f000e014e04b82aa809f18ec041403399ca34ec6b78d71006630aa023cbc3173603cc5f5403d9bb638d40798d6c807318fc0db84690e3601d2008c03d0ba213e40188f6b08d204ec00680110af200e405d403d82c213e400f8007007a1b7436f805100de013c0248047026d013e23481250c7e17342bc92e70cc244a40c88192808f07fc00f800b001a010c330863f027617340858145273201a201ec16109de13e4003802d085211a4005800d0092010c07480f4805b0aac08a80490111006e04f801380ae03a2003c4df009e190c039846d08d2033c00980070526006ca32814b21aa05740d08165066600b4099401b80e611b4009801b003e00f40038293053e0a74321804f08d2033c02380530152025a029c14b02ca06bc0d396090666198459280f30266044403b404780e6519201ec073008d001e0398643009e11a404e8027000e01cc321804f08d202a4015400780e611b4009814b0c86013c23480cf02ca001c1a09465034d001e039846d0026190c02784691fd216a400380bf00a5001e009816500e611b40a58643009e11a4067810d000e07ec86a81a3034a2d840e6808101f601ec2e9803d0192037c0bd8447055d014e003810d00e6006c2368643009e11a4067801302ca007c028814b035e519409581a72a220ccc706878700a60a840bb80f5039204ca009c07308da004c38a805101a203b4042806b01d6006c00f846d0e2a190c0278469019e043400381fb028e03f439c817101f103f607e8050828f007c02881fb076203f605e88190182053a035c29f03a6021400d801f00f201aca328d2481db01cc00d81b481a301cc009846d0b9a03b40c5401380e603440098079008f190c02794b08027014400980730036007c068804f01fa055c14f8ee71dfe582402340fd88da190c0278469019e441a075c0eb00010346039804f0c8611a4015407389f203440c680fd00e503e63b480f90ac103f6068814700f201440b4890f01f905a6027864302d1051e0688193020903460a381050982190c02781291fd21bc427c814703660144321804f02525c7403486650ae603448af810d000e021c59887290e96227c89191d902b1051e27c804f0c8603440d9814702d304a408441478296051c0d081a702ca02a20aec1a32a3a06a20abc0790001051eb04951d225504ce099845c826308040ff813102670f341e58f9e826308040ff845c823718dc269410f80ea042a002c003000901d68fc86f10042014427c807500120e7c034407589f204240d984e5001201d4034874d1a82227c5768aa081a3077c2bf8128819b065c0c940c580f2077203ac66500e902eea1894170075001614a829d0009020e261846880e7025c013406187ba002400f4059828e01a2013c051000300040308eaf0106016405d8073280d00060008059004e08e406286d91d4d0316013800100b202ec04180611d3215f4347853306660f3c74e405980c215f400086d30db2045429980df1a52036408d819301060ccc0cf83af0656016472d817a80c3018469480271d5a08e476940bb817608cc11c8e888177009cb768e9a81130264a43406180c2009c688406180c2020e0138ade80b30104041818f00b20222041d625021a010431b93bb0cf21d6c1de8b310111018602080012c12592c3c9801f1dfe011e3c38f02804f00045f680010caa422c00080bb004e09e455f402780021954a5695608003018401380c52dde011c0138b0100c20314b7780011c42009c03080c52dde020c19540c5847608bc7484047804e2c040008e210106009c0e083cb0385009e06280d1004e33bc31e80470afa146427680ba808f0a640e74027808e03440628001019a009c14b8e210655009e0668001008e0344062806101be016c02081fb28e60d94087802704ba070ca4583cb0efd043e67c836906ca037c0e183cb1dde3bac18e87870042007c19f8132819b011c06880c500c2033406f8ee50175033614b8d1904a64a32023c06105d615f41448099008e06cc06640d180020184062813101a233e4087815d0476055c753415d9dee055e3c38793003d04c6068863d09da0a64098823b050504c674e83cf1d310316030800106660a2c0688cf90082043ca8180c4821f3aac11d8efa818b00041998061018a18b4378833309be0344020810f1dee365c7798787096a007c0c381311c9614b40c24131826224ea087c23b1b223a8c753878708ae1444289828720c50316000833300c2011c10c85ff018a043c068c0d104a6345a087c6030bfe055a068cea50472348a062c06100020314168906306620082062c197214101860008ecb01a22c4c74d82351d12010403080c52a060ccca0340c5846a3a24030940700c2037c67c8ed11d9a1e1c1998fc7003d01ce199819d079a0d84763406199f23b440208f132986) (ReplayFast.packedGroup 6 0x2a845368aa90bb6129ca9e8507112a204c2cf82b500a1009e00b8001225a21cc415804a804b024c008401b804601a400d8011002a000403c89648047005403080168037005400080790e8e041c0568ee6802b005400cc01f07ba005e0088163002e02f40088025018201a4000817302ce001400b80bd00220094060806901a615bc050800128721cb44338849102605f40ca92710a7e05e40bf815106bd005e00280a10002004401280c100d2034c2b7943910ce212420e81710e82024c0be819527e230b493886b908de5aec3d981df00f100460028001002213bc07b948917d2005400f877307ba028405a8189032a172c2ef401580622102008c0110dae054c00a40118022000200ac0230001002e8f6808a800f0184034400180a2025c0008029000a002c00a80070032028436c8017012e047c08986d312a230fa00cc00b00a20064091809707b20f74010801f041a00c4611806d00d258241d28fcb1eea08e46b04019812e37341ee81170356007a00bcf851efa12d408f8daa8027184430c860b07ba0f6400f813f0041001e0028097000e22046e680508017005432a82290016089c02881b10cc6025c08f802b02c2003408d86d909a619e4b11801700120ec400f802f00e20064031816b0eba021417280128033001479c80c7014100560918015012e00ac08f8113001a04dc15581ab0d9e042c0a4901d0032006a00ac007024600ac04b811f022603bc01381490dc2015406f826700660054a4582b70285009e01580070d9e0a6480e803d0596052200dc2bf1fb90066028802b0166006c43b8097076200640ed401b812e029400cc2990dc100460548026800b00440148051036613e401d801900ea457c00284e5241a00e40048069074a0b9c26480c301961e4cb048fca803306cc028810900de00141738d570366004401480c3000a014426484e509f2042400f801900de0b9c01d80a7037a009c00f819b02020a043eb87890be2056200cc05105ce198c369801b1fc606f4081809a800b13e40088029000a00ec02884c7018600d40d9802d0212021c00c805709ca1b7c00f803f02160f74332829b01ba00e2016c01100520a7401d81b30212014403786df17362e740dd80b9010200b403483110b1204b201dc035036604240c9803b0dbe13e4062403b8366014427c8156807305f40698a7b032a5adc0a7403580520032017c3dd0071006e037803905de355a009cfe10f0e3f92008c1b3021200a4009843d00a201bc08d84e5005e17fc845801b041e19041088075003e0044330401b8076006c05c402f808200a4009843d006a0aac00686070366139427c8109023601e4322805100ca01bc00f8043005e00e40ad80b28087014402180690e260112020c029002610f40068bad03661394084811b03ba37ec0c98b6101ed00d60148013041e043a009c013008e13e40d98023803e05641ee94fb2e3e02d2009c4e5004600a400681b3096604242218bad00821b5c36f8ef51b323c0477f81dd1dfa00d46158193011e004c5b040418556037c7d7801b00822d840e5816f01e1011e014800d00c9008e01184f9036600a400684e500ca007c1ee802e808b0f9401040438dbe19941d2808103364012017c0d3032a053c2e2884c804713e401180af02620e22011c1b309f201e401186630212016408e8735005d008e27281b309f200a40068065003e01e408484431d6600fc36f90d9004619e201fc04d1c6900f67d980951a9d00e60ca80d302724772019cfdd1fb237140488d568023015c043400d80a2003405f8105000e02e4003800d01aa041407080bf002100b60af8020802306ec0518011198a0df45cd40119ca25442006c007008a004408f81270556013c0069501054500460228011000e01e405485e7007200b401981b7025218d404080511ed601a40dd80b90b120edc8f890788067001c01e8049001a002c01c8011008a01e405481650bce1394269808101d201a40238589006500f6005802d0072001c312813b0bfe01aa016c0390022011403c80a902ca179c00385090afe00b400580490067134c028806b216e02e2016c0390022011403c80a902ca001c027802d00660464234807b0dae11ec2ff86070c7e038c05881ad00cd00ce027802d007201140088007098a130401d81ff0966142405485e70086014c01f85b9011e1b5c36f8051007a01bc01940538152179c00a85b9208e16ec0e387af015601fa021c5090152179c0294039808a004405485e700f2001c02181910336013c118863f036e147cb728509007600e4029c09f038a16e201cc043000e004402280790322066c118863f08d2001c0218011008a01e40cd81910462139401c8051010e007c02d8427009b0f740be4045800e01340348045098a134c039404580a6011400380770092020c04b805c8107001c03b804909a6010c02680690103549c0284077809a01a493380738f7e0142029c045000e014a026c045000e0134029c053009204da029c04f022a00ec09084c5290d0136022804d00a6003c133860108d204a4ac6914f0215014e022800700a6002c024804309a6099c304806b80ee014202ed5010555014e022800700a61724a484053800e0134022809700e6099c30081292b1a00840a0812e808b003400a800700a606cc028808700890136008844f026a)) (q (ReplayFast.packedGroup 4 0x1c0098011001e2ad40018aa918d222dc41580150022003c0098ab507fe00041748431073600848af8158802b00440078013156a0ffc00082e9002d000e00a8002802f5b144e34003800a00440078013156a2a5c1ff80e5003e000c22885c7122a2444633808b0b321dd400b83ab24c2216432484b6802f00c48cd4015800a00440098a97000222c441e889900a1004e002800109de003c0098aa701ae2a7404e88c510a61f6406d4013836a0ffc277800f0002004c07f91c101ee52240468e2c8027017c03e40118bd206e4003400f802e01f400280150046009c0128019002e004400085af0712072404983dd0026007c30d800f006203d4370811901b1003e0028023003a009c2d78025002e004c30d8fe300320f741c4801b0002003c41a80992a021ac4a438edd0dc23f8479583471aae51ecb1e91a0803b005c1748000801f000400780110046009c1e9801700260c3a007c005003a003ca434027800a000410180368047009c0118069002e004400a8051074a0b741f88431104e217c0ac819900da48bc0c186f12a7a29b2013c051004601a400b80012c2a21cc41583f12ab100960028015002e004400089071226060447d85c301cd006600a8017000e00444b28005004a054400a801700320664036814d03061bc42df8027152e) (q (ReplayFast.packedGroup 2 0x142003c4ef0002001c03c8003010a1db40b34007800a000c0b380a109de034c8ec886b107a21a4826886721f2170c2b6800f029e00048a5919f261a02f429e8069037e002412f801f0de20f8c1d5800d0216519c53d4003800a00440078013156a0ffc54b80010006059c55086bf1a7214f400540038026) (ReplayFast.packedGroup 0 0x1400180a1000e0654007814f000205f435f84d70fa61f2c069809d02ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33901 : (runProg 6 (evenMask 217) (s33901,get4 s33901 0) p33901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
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
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h78 h84 h87 h93 h104 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33901 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3512,Z7759,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1582,Z6226,Z1582,Z1582⟩,⟨(R u113 Z2507 113),Z7074,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3811,Z185,Z185⟩,⟨Z1107,(R (R Z5155 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1837,Z6480,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4152 u14 14) u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1278,(R Z5375 u84 84),Z1278,Z1278⟩,⟨(R u120 (R u104 Z2094 104) 120),Z6746,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨Z2973,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4755 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1413,Z5982,Z1413,Z1413⟩,⟨(R u107 Z2274 107),Z6898,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3145 109),(R (R Z7560 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3603,(R (R Z7850 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z960,(R (R (R Z5073 u14 14) u78 78) u84 84),Z960,Z960⟩,⟨(R (R Z1620 u87 87) u93 93),Z6294,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2525 49),Z7125,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1140,(R (R Z5173 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u104 Z1881 104),Z6558,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2768,(R Z7312 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u104 Z395 104),(R (R Z4182 u14 14) u78 78),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1316,Z5489,Z1316,Z1316⟩,⟨Z2199,(R Z6772 u16 16),Z2199,Z2199⟩,⟨Z2995,Z7423,Z2995,Z2995⟩⟩,⟨⟨Z612,Z4800,Z612,Z612⟩,⟨Z1429,Z6034,Z1429,Z1429⟩,⟨(R u109 Z2313 109),Z6941,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3234 u64 64),Z7589,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R (R Z5094 u14 14) u78 78),Z999,Z999⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z6346 u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2557 113),(R Z7174 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3998,Z289,Z289⟩,⟨(R u23 Z1159 23),(R Z5199 u84 84),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u104 Z1980 104),Z6678,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u120 Z2815 120),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z488,(R Z4276 u84 84),Z488,Z488⟩,⟨Z1348,Z5690,Z1348,Z1348⟩,⟨(R u43 Z2224 43),Z6796,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),Z7464,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z750,(R (R Z4913 u14 14) u78 78),Z750,Z750⟩,⟨(R Z1460 u84 84),Z6094,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2330 45),Z6978,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,Z7639,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5126 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1775,Z6404,Z1775,Z1775⟩,⟨Z2626,Z7215,Z2626,Z2626⟩⟩,⟨⟨Z341,Z4096,Z341,Z341⟩,⟨(R u23 Z1203 23),Z5276,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2048,Z6718,Z2048,Z2048⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7357 u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4632,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1387,Z5786,Z1387,Z1387⟩,⟨(R u107 Z2241 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3094,Z7508,Z3094,Z3094⟩⟩,⟨⟨Z820,(R Z4949 u84 84),Z820,Z820⟩,⟨(R u30 (R u29 Z1526 29) 30),Z6150,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3433,(R (R Z7684 u64 64) u128 128),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R (R Z7768 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z906,(R (R Z5058 u14 14) u78 78),Z906,Z906⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z6246 u16 16),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u113 Z2511 113),Z7085,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3823,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1111,(R (R Z5159 u14 14) u78 78),Z1111,Z1111⟩,⟨(R Z1859 u40 40),Z6494,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2725 113),(R Z7295 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4160 u14 14) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1302 u93 93),(R Z5381 u84 84),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6750,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2979,Z7401,Z2979,Z2979⟩⟩,⟨⟨Z594,(R (R Z4760 u14 14) u78 78),Z594,Z594⟩,⟨Z1417,Z5992,Z1417,Z1417⟩,⟨(R u107 Z2278 107),Z6905,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u30 Z3178 30),Z7567,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5079 u14 14) u78 78) u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6306,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2529 49),Z7149,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨(R Z1146 u94 94),(R (R Z5178 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z1905 45),Z6610,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2774 120),(R Z7317 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z400,(R Z4192 u84 84),Z400,Z400⟩,⟨(R u30 Z1320 30),Z5609,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2204,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2204,Z2204⟩,⟨Z2999,Z7430,Z2999,Z2999⟩⟩,⟨⟨Z616,Z4810,Z616,Z616⟩,⟨Z1433,Z6048,Z1433,Z1433⟩,⟨(R u109 Z2317 109),Z6956,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3255,Z7605,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R (R Z5099 u14 14) u78 78),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6360,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7178 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z4020,Z296,Z296⟩,⟨(R u23 Z1163 23),Z5214,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u104 Z1985 104),Z6692,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u120 Z2821 120),(R Z7336 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z500,Z4422,Z500,Z500⟩,⟨(R Z1355 u94 94),Z5697,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3067,(R (R Z7482 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z758,(R (R Z4918 u14 14) u78 78),Z758,Z758⟩,⟨(R Z1465 u84 84),(R Z6108 u16 16),(R Z1465 u84 84),(R Z1465 u84 84)⟩,⟨(R u45 Z2335 45),Z6988,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,Z7648,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1095,(R (R Z5131 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1780,Z6436,Z1780,Z1780⟩,⟨(R Z2651 u56 56),Z7234,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4124 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1209 23),(R Z5342 u84 84),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u104 Z2080 104),(R Z6732 u16 16),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u113 Z2928 113),(R Z7372 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4732,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1394,Z5844,Z1394,Z1394⟩,⟨(R u43 Z2245 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3102,Z7514,Z3102,Z3102⟩⟩,⟨⟨(R Z824 u78 78),Z4963,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u30 Z1537 30),(R (R Z6165 u64 64) u128 128),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨Z2435,(R Z7053 u16 16),Z2435,Z2435⟩,⟨Z3439,Z7695,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,(R (R Z7816 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z928,(R (R Z5064 u14 14) u78 78),Z928,Z928⟩,⟨(R u23 Z1590 23),(R Z6254 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2515 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1115 30),(R (R Z5164 u14 14) u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1866,Z6522,Z1866,Z1866⟩,⟨Z2754,(R Z7302 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z387,(R (R Z4169 u14 14) u78 78),Z387,Z387⟩,⟨Z1307,(R Z5387 u84 84),Z1307,Z1307⟩,⟨Z2155,Z6762,Z2155,Z2155⟩,⟨Z2986,(R (R Z7410 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z602,(R (R Z4765 u14 14) u78 78),Z602,Z602⟩,⟨Z1421,Z6010,Z1421,Z1421⟩,⟨(R u45 Z2301 45),(R Z6918 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3205 u128 128),Z7573,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,(R (R (R Z5083 u14 14) u78 78) u84 84),Z991,Z991⟩,⟨(R (R Z1650 u16 16) u64 64),Z6320,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3883,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u23 Z1151 23),(R (R Z5184 u14 14) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1939,(R (R Z6628 u64 64) u128 128),Z1939,Z1939⟩,⟨Z2778,(R Z7321 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z4216,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1326 30),Z5615,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2213 43),Z6782,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),Z7440,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4887,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1443,Z6062,Z1443,Z1443⟩,⟨(R u109 Z2322 109),Z6961,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3262 u128 128),(R (R Z7611 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3686,Z87,Z87⟩,⟨Z1007,(R (R Z5117 u14 14) u78 78),Z1007,Z1007⟩,⟨Z1742,Z6372,Z1742,Z1742⟩,⟨(R u113 Z2603 113),Z7192,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,(R (R Z4052 u14 14) u78 78),Z300,Z300⟩,⟨(R u23 Z1167 23),Z5235,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2015,Z6702,Z2015,Z2015⟩,⟨(R u120 Z2870 120),(R Z7341 u16 16),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4496,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,Z5754,Z1360,Z1360⟩,⟨(R u107 Z2233 107),Z6819,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3076,Z7489,Z3076,Z3076⟩⟩,⟨⟨Z775,Z4924,Z775,Z775⟩,⟨(R u30 (R u29 Z1472 29) 30),Z6116,(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,⟨(R u109 Z2358 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3380,Z7663,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨Z1099,(R (R Z5136 u14 14) u78 78),Z1099,Z1099⟩,⟨(R u43 Z1789 43),Z6450,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2662,Z7238,Z2662,Z2662⟩⟩,⟨⟨Z353,(R (R Z4130 u14 14) u78 78),Z353,Z353⟩,⟨(R Z1227 u56 56),(R Z5349 u84 84),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u104 Z2084 104),Z6736,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2946,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z557 107),Z4742,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1399,Z5958,Z1399,Z1399⟩,⟨(R u43 Z2249 43),(R (R Z6882 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3108 45),Z7523,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z828,Z5001,Z828,Z828⟩,⟨(R u29 (R u23 Z1574 23) 29),Z6178,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7057 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3464,Z7708,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R (R Z7832 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),(R (R Z5068 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1605,(R Z6276 u16 16),Z1605,Z1605⟩,⟨(R u113 Z2519 113),Z7108,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,(R (R Z5169 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u104 Z1874 104),Z6542,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2759,(R Z7307 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z391,(R (R Z4177 u14 14) u78 78),Z391,Z391⟩,⟨(R u30 Z1312 30),(R Z5411 u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2178,(R Z6766 u16 16),Z2178,Z2178⟩,⟨Z2990,Z7416,Z2990,Z2990⟩⟩,⟨⟨Z607,Z4774,Z607,Z607⟩,⟨Z1425,Z6022,Z1425,Z1425⟩,⟨(R u45 Z2309 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3209 u94 94),Z7583,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,(R (R Z5089 u14 14) u78 78),Z995,Z995⟩,⟨Z1668,Z6334,Z1668,Z1668⟩,⟨(R u113 Z2553 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3976,Z277,Z277⟩,⟨(R u23 Z1155 23),(R (R Z5191 u14 14) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z1965 u40 40),Z6646,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2787,(R Z7327 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z475,(R Z4264 u84 84),Z475,Z475⟩,⟨Z1341,Z5669,Z1341,Z1341⟩,⟨(R u43 Z2218 43),Z6790,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3035 107),Z7448,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4908 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1451,Z6082,Z1451,Z1451⟩,⟨(R u109 Z2326 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3326,(R (R Z7631 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R (R Z5121 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1768,Z6392,Z1768,Z1768⟩,⟨(R u113 Z2613 113),Z7205,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4072,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1173 23),Z5268,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R Z2021 u40 40),Z6713,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z7348 u16 16),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4584,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1381,Z5774,Z1381,Z1381⟩,⟨(R u107 Z2237 107),Z6831,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3082,(R (R Z7500 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z810,(R Z4939 u84 84),Z810,Z810⟩,⟨(R u30 (R u29 Z1520 29) 30),Z6132,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3399,(R (R Z7672 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z174,Z3794,Z174,Z174⟩,⟨(R u30 Z1103 30),(R (R Z5150 u14 14) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u107 Z1827 107),Z6464,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2678 u84 84),(R (R Z7256 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z365,(R (R Z4140 u14 14) u78 78),Z365,Z365⟩,⟨(R u120 Z1247 120),(R Z5360 u84 84),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 (R u104 Z2089 104) 120),Z6741,(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨Z2965,(R Z7389 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z573,Z4750,Z573,Z573⟩,⟨Z1409,Z5970,Z1409,Z1409⟩,⟨(R u107 Z2269 107),Z6887,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3134 109),Z7543,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5026,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,Z6206,Z1578,Z1578⟩,⟨(R u49 Z2491 49),(R Z7065 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3495,Z7743,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z7760,(R u1 Z5 1)⟩,⟨Z883,Z5044,Z883,Z883⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z6230 u64 64) u128 128),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u113 Z2508 113),Z7078,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3813,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1108,(R (R Z5156 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1847,Z6486,Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,(R (R Z4154 u14 14) u78 78),Z380,Z380⟩,⟨Z1283,(R Z5376 u84 84),Z1283,Z1283⟩,⟨(R u120 (R u104 Z2095 104) 120),(R (R Z6747 u64 64) u128 128),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨Z2975,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z589,(R (R Z4756 u14 14) u78 78),Z589,Z589⟩,⟨Z1414,Z5984,Z1414,Z1414⟩,⟨(R u107 Z2275 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3153 u93 93),Z7561,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R (R Z7851 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z982,(R (R (R Z5075 u14 14) u78 78) u84 84),Z982,Z982⟩,⟨(R Z1621 u93 93),Z6296,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2526 49),Z7132,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1142 u94 94),(R (R Z5175 u14 14) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1882 104),Z6562,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2769,(R Z7313 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4183 u14 14) u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1317,Z5494,Z1317,Z1317⟩,⟨Z2201,(R Z6774 u16 16),Z2201,Z2201⟩,⟨Z2996,Z7424,Z2996,Z2996⟩⟩,⟨⟨Z613,Z4804,Z613,Z613⟩,⟨Z1430,(R Z6040 u16 16),Z1430,Z1430⟩,⟨(R u109 Z2314 109),Z6942,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3235 u64 64),Z7592,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1000,(R (R Z5095 u14 14) u78 78),Z1000,Z1000⟩,⟨(R Z1676 u128 128),(R (R Z6348 u64 64) u128 128),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2558 113),(R Z7175 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z4004,Z292,Z292⟩,⟨(R u23 Z1160 23),(R Z5201 u84 84),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u104 Z1981 104),Z6682,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u120 Z2816 120),(R Z7332 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z489,(R Z4280 u84 84),Z489,Z489⟩,⟨Z1349,Z5692,Z1349,Z1349⟩,⟨(R u43 Z2225 43),Z6798,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),Z7465,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z751,(R (R Z4914 u14 14) u78 78),Z751,Z751⟩,⟨(R Z1461 u84 84),(R (R Z6098 u64 64) u128 128),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2331 45),Z6980,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,Z7640,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),(R (R Z5128 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1777,Z6412,Z1777,Z1777⟩,⟨Z2628,(R (R Z7226 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z344,Z4100,Z344,Z344⟩,⟨(R u23 Z1204 23),Z5295,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u104 Z2076 104),Z6719,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2902 49),(R Z7359 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4676,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1388,Z5802,Z1388,Z1388⟩,⟨Z2242,Z6858,Z2242,Z2242⟩,⟨(R Z3099 u128 128),Z7509,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z821,(R Z4951 u84 84),Z821,Z821⟩,⟨(R u30 (R u29 Z1528 29) 30),Z6152,(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7037 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3434,(R (R Z7686 u64 64) u128 128),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7801,(R u65 Z19 65)⟩,⟨Z908,(R (R Z5060 u14 14) u78 78),Z908,Z908⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z6248 u16 16),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2512 113),Z7090,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3830,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u30 Z1112 30),(R (R Z5160 u14 14) u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1862 u40 40),Z6506,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2726 113),(R Z7296 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z384,(R (R Z4164 u14 14) u78 78),Z384,Z384⟩,⟨Z1304,(R Z5382 u84 84),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6754,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2983,Z7403,Z2983,Z2983⟩⟩,⟨⟨Z596,(R (R Z4761 u14 14) u78 78),Z596,Z596⟩,⟨Z1418,Z5998,Z1418,Z1418⟩,⟨Z2294,Z6913,Z2294,Z2294⟩,⟨(R Z3179 u64 64),Z7568,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5080 u14 14) u78 78) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1625,Z6310,Z1625,Z1625⟩,⟨(R u49 Z2530 49),Z7150,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3880,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1147 u94 94),(R (R Z5180 u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1924 109),Z6612,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2775 120),(R Z7318 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4196,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,Z5610,Z1321,Z1321⟩,⟨Z2205,Z6779,Z2205,Z2205⟩,⟨(R u43 Z3005 43),(R (R Z7433 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z617,Z4848,Z617,Z617⟩,⟨Z1438,Z6054,Z1438,Z1438⟩,⟨(R u109 Z2319 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),Z7607,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,(R (R Z5100 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6362,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7183 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4032,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1164 23),Z5215,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1988,Z6694,Z1988,Z1988⟩,⟨(R Z2839 u87 87),(R Z7338 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z501,Z4424,Z501,Z501⟩,⟨(R Z1356 u94 94),Z5701,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2229 107),Z6806,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3073 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z772,(R (R Z4919 u14 14) u78 78),Z772,Z772⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6110,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u45 Z2337 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3373,(R (R Z7651 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z158,Z3760,Z158,Z158⟩,⟨Z1096,(R (R Z5132 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1781,Z6440,Z1781,Z1781⟩,⟨Z2652,Z7235,Z2652,Z2652⟩⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1213,(R Z5344 u84 84),Z1213,Z1213⟩,⟨(R u120 (R u104 Z2081 104) 120),Z6733,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u113 Z2934 113),(R Z7373 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4733 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1395,Z5854,Z1395,Z1395⟩,⟨(R u43 Z2246 43),Z6875,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3103 u128 128),Z7517,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z825 u78 78),Z4984,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u30 (R Z1545 u14 14) 30),(R (R Z6166 u64 64) u128 128),(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7054 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3460,(R (R Z7696 u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R (R Z7817 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),(R (R Z5065 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1591,(R Z6256 u16 16),Z1591,Z1591⟩,⟨(R u113 Z2516 113),Z7103,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1122,(R (R Z5165 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1867,Z6526,Z1867,Z1867⟩,⟨(R Z2756 u56 56),(R Z7303 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u104 Z388 104),(R (R Z4170 u14 14) u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u30 Z1308 30),(R Z5388 u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2175,(R (R Z6763 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2987,Z7411,Z2987,Z2987⟩⟩,⟨⟨Z603,(R (R Z4766 u14 14) u78 78),Z603,Z603⟩,⟨Z1422,Z6012,Z1422,Z1422⟩,⟨(R u45 Z2306 45),(R Z6919 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7574,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,(R (R (R Z5085 u14 14) u78 78) u84 84),Z992,Z992⟩,⟨Z1656,Z6322,Z1656,Z1656⟩,⟨(R u113 Z2550 113),Z7164,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3884,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u23 Z1152 23),(R (R Z5185 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1943,Z6634,Z1943,Z1943⟩,⟨Z2779,(R Z7322 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z455,Z4224,Z455,Z455⟩,⟨Z1335,Z5633,Z1335,Z1335⟩,⟨(R u43 Z2214 43),Z6783,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3028 107),Z7442,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4904 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1445,Z6070,Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z6963,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R (R Z7617 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,(R (R Z5118 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1754,Z6382,Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z7200,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4056,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1168 23),Z5240,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2017 u40 40),(R (R Z6708 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R Z508 u78 78),Z4568,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1362,Z5762,Z1362,Z1362⟩,⟨(R u107 Z2234 107),Z6821,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3077 u64 64),Z7490,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z776,Z4928,Z776,Z776⟩,⟨(R u30 (R u29 Z1473 29) 30),Z6120,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u109 Z2360 109),Z7012,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3392,Z7664,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z164,Z3764,Z164,Z164⟩,⟨(R u30 Z1100 30),(R (R Z5137 u14 14) u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u107 Z1815 107),Z6454,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2665 120),Z7240,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z354,(R (R Z4131 u14 14) u78 78),Z354,Z354⟩,⟨Z1241,(R Z5351 u84 84),Z1241,Z1241⟩,⟨(R u120 (R u104 Z2085 104) 120),Z6737,(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨Z2958,(R Z7378 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z558 107),Z4744,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1404,Z5960,Z1404,Z1404⟩,⟨(R u43 Z2250 43),(R (R Z6883 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7526,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z829 u78 78),Z5022,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u29 Z1575 29),Z6186,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7058 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3465,(R (R Z7711 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3583,(R (R Z7845 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z934,(R (R Z5070 u14 14) u78 78),Z934,Z934⟩,⟨Z1608,(R Z6280 u16 16),Z1608,Z1608⟩,⟨(R u113 Z2521 113),Z7110,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1131,(R (R Z5170 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u104 Z1875 104),Z6550,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R Z2760 u56 56),(R Z7308 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4178 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u30 Z1313 30),Z5434,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2196,(R Z6767 u16 16),Z2196,Z2196⟩,⟨Z2991,Z7418,Z2991,Z2991⟩⟩,⟨⟨Z608,Z4781,Z608,Z608⟩,⟨Z1426,(R (R Z6026 u64 64) u128 128),Z1426,Z1426⟩,⟨(R u45 Z2310 45),Z6933,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3210 u94 94) u128 128),Z7584,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,(R (R Z5090 u14 14) u78 78),Z996,Z996⟩,⟨(R Z1672 u94 94),Z6336,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2554 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,(R (R Z3978 u14 14) u78 78),Z283,Z283⟩,⟨(R u23 Z1156 23),(R (R Z5192 u14 14) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z1966 u40 40),(R (R Z6650 u64 64) u128 128),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u23 Z2802 23),(R Z7328 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4266 u84 84),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1342,Z5671,Z1342,Z1342⟩,⟨(R u43 Z2221 43),(R (R Z6792 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3037 107),Z7451,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4909 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1452,Z6086,Z1452,Z1452⟩,⟨(R u109 Z2327 109),Z6972,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3328,(R (R Z7632 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5122 u14 14) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1771,Z6394,Z1771,Z1771⟩,⟨(R u113 Z2614 113),Z7208,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z4076,Z328,Z328⟩,⟨(R u23 Z1174 23),Z5270,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2022,Z6714,Z2022,Z2022⟩,⟨(R u120 Z2879 120),(R Z7350 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z512,Z4588,Z512,Z512⟩,⟨Z1382,Z5776,Z1382,Z1382⟩,⟨(R u107 Z2238 107),Z6834,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3087,Z7502,Z3087,Z3087⟩⟩,⟨⟨Z811,(R Z4940 u84 84),Z811,Z811⟩,⟨(R u30 (R u29 Z1521 29) 30),Z6138,(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3417,Z7678,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z176,Z3799,Z176,Z176⟩,⟨(R u30 Z1104 30),(R (R Z5151 u14 14) u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u107 Z1828 107),Z6466,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2681,(R (R Z7271 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4142 u14 14) u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5361 u84 84),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u104 Z2090 104),Z6743,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2968,(R Z7390 u16 16),Z2968,Z2968⟩⟩,⟨⟨Z579,(R (R Z4751 u14 14) u78 78),Z579,Z579⟩,⟨Z1410,Z5972,Z1410,Z1410⟩,⟨(R u107 Z2270 107),Z6888,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3137 109),(R (R Z7545 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5031,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,Z6214,Z1579,Z1579⟩,⟨(R u49 Z2496 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,(R (R Z7747 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R (R Z7762 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z894,Z5048,Z894,Z894⟩,⟨(R u29 Z1584 29),(R Z6240 u16 16),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2509 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3816,Z189,Z189⟩,⟨(R u30 Z1109 30),(R (R Z5157 u14 14) u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1853,(R (R Z6490 u64 64) u128 128),Z1853,Z1853⟩,⟨(R u113 Z2718 113),(R Z7293 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z381,(R (R Z4156 u14 14) u78 78),Z381,Z381⟩,⟨Z1284,(R Z5379 u84 84),Z1284,Z1284⟩,⟨(R u104 Z2097 104),(R Z6748 u16 16),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2976,Z7399,Z2976,Z2976⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4758 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1415,Z5986,Z1415,Z1415⟩,⟨(R u107 Z2276 107),Z6903,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3158,(R (R Z7563 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5076 u14 14) u78 78) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R (R Z1622 u87 87) u93 93),Z6300,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2527 49),Z7134,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨(R Z1143 u94 94),(R (R Z5176 u14 14) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,(R (R Z6566 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u120 Z2771 120),(R Z7315 u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z4184 u14 14) u78 78),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u30 Z1318 30),Z5507,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2202,(R Z6775 u16 16),Z2202,Z2202⟩,⟨Z2997,Z7426,Z2997,Z2997⟩⟩,⟨⟨Z614,Z4805,Z614,Z614⟩,⟨Z1431,Z6044,Z1431,Z1431⟩,⟨(R u109 Z2315 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3236 u64 64),Z7594,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,(R (R Z5096 u14 14) u78 78),Z1001,Z1001⟩,⟨(R (R Z1677 u94 94) u128 128),Z6356,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨Z2574,(R Z7176 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R Z294 u78 78),Z4012,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1161 23),(R Z5203 u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u104 Z1982 104),(R (R Z6686 u64 64) u128 128),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u120 Z2818 120),(R Z7333 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z495,Z4318,Z495,Z495⟩,⟨Z1353,Z5693,Z1353,Z1353⟩,⟨(R u107 Z2226 107),Z6801,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3047,(R (R Z7467 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z752,(R (R Z4915 u14 14) u78 78),Z752,Z752⟩,⟨(R Z1463 u84 84),(R (R Z6100 u64 64) u128 128),(R Z1463 u84 84),(R Z1463 u84 84)⟩,⟨(R u45 Z2332 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3352,(R (R Z7642 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1093 u93 93),(R (R Z5129 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1778,Z6420,Z1778,Z1778⟩,⟨Z2648,Z7227,Z2648,Z2648⟩⟩,⟨⟨(R Z347 u87 87),Z4104,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1206 23),Z5296,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R Z6730 u64 64) u128 128),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u113 Z2921 113),(R Z7360 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4704,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1391,Z5808,Z1391,Z1391⟩,⟨(R u43 Z2243 43),Z6860,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3100 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z822,Z4960,Z822,Z822⟩,⟨(R u30 Z1532 30),Z6160,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7041,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3436,(R (R Z7687 u64 64) u128 128),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R (R Z7811 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5061 u14 14) u78 78),Z926,Z926⟩,⟨(R u29 Z1588 29),(R Z6250 u16 16),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2513 113),Z7091,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3842,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u30 Z1113 30),(R (R Z5162 u14 14) u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z1863 u40 40),Z6514,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2731,(R Z7297 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z385,(R (R Z4166 u14 14) u78 78),Z385,Z385⟩,⟨(R Z1305 u93 93),(R Z5383 u84 84),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6757,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2984,Z7406,Z2984,Z2984⟩⟩,⟨⟨Z597,(R (R Z4762 u14 14) u78 78),Z597,Z597⟩,⟨Z1419,Z6000,Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3189,Z7570,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z988 u87 87),(R (R (R Z5081 u14 14) u78 78) u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u30 Z1626 30),Z6312,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2531 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3881,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u23 Z1149 23),(R (R Z5181 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1930 109),Z6620,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2776 120),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1324 30),Z5611,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2206,Z6780,Z2206,Z2206⟩,⟨(R u43 Z3009 43),Z7434,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z618,Z4873,Z618,Z618⟩,⟨Z1440,Z6056,Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6959,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u128 128),Z7608,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R (R Z5101 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6364,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7186 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4048,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1165 23),Z5217,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1994,(R (R Z6698 u64 64) u128 128),Z1994,Z1994⟩,⟨(R u120 Z2867 120),(R Z7339 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z505,Z4448,Z505,Z505⟩,⟨(R Z1358 u94 94),Z5705,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2230 107),Z6810,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3074 u64 64),(R (R Z7487 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z773,(R (R Z4920 u14 14) u78 78),Z773,Z773⟩,⟨(R u30 (R u29 Z1468 29) 30),Z6112,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u109 Z2356 109),Z6996,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3375,Z7660,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3761,Z159,Z159⟩,⟨(R u30 Z1097 30),(R (R Z5133 u14 14) u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1782,(R (R Z6446 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u120 Z2659 120),Z7236,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1215,(R Z5345 u84 84),Z1215,Z1215⟩,⟨(R u104 Z2082 104),Z6734,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u113 Z2937 113),(R Z7374 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4734,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,Z5954,Z1397,Z1397⟩,⟨(R u43 Z2247 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3104 u128 128),Z7519,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z826 u78 78),Z4986,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1572,(R (R Z6168 u64 64) u128 128),Z1572,Z1572⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7055 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3462,Z7705,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R (R Z7829 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z931 u84 84),(R (R Z5066 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u23 Z1592 23),(R Z6264 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2517 113),Z7104,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,(R (R Z5166 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u104 Z1870 104),(R (R Z6530 u64 64) u128 128),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R Z2757 u56 56),(R Z7305 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4171 u14 14) u78 78),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1309,(R Z5389 u84 84),Z1309,Z1309⟩,⟨Z2176,(R Z6764 u16 16),Z2176,Z2176⟩,⟨Z2988,Z7412,Z2988,Z2988⟩⟩,⟨⟨Z604,(R (R Z4767 u14 14) u78 78),Z604,Z604⟩,⟨Z1423,Z6014,Z1423,Z1423⟩,⟨(R u45 Z2307 45),(R Z6920 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7576,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,(R (R (R Z5086 u14 14) u78 78) u84 84),Z993,Z993⟩,⟨Z1657,Z6330,Z1657,Z1657⟩,⟨(R u113 Z2551 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3885,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1153 23),(R (R Z5186 u14 14) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1962,Z6638,Z1962,Z1962⟩,⟨Z2780,(R Z7324 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨Z1336,Z5663,Z1336,Z1336⟩,⟨(R u43 Z2216 43),Z6785,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3031 107),(R (R Z7443 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z4905 u14 14) u78 78) u84 84),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1446,Z6072,Z1446,Z1446⟩,⟨(R u109 Z2324 109),Z6967,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3319,(R (R Z7626 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,(R (R Z5119 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1755,Z6384,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,(R Z4060 u84 84),Z309,Z309⟩,⟨(R u23 Z1171 23),Z5251,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R Z2018 u40 40),(R (R Z6710 u64 64) u128 128),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u120 Z2873 120),(R Z7343 u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z509,Z4572,Z509,Z509⟩,⟨Z1365,Z5766,Z1365,Z1365⟩,⟨(R u107 Z2235 107),Z6824,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3078 u64 64),Z7493,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z808,Z4934,Z808,Z808⟩,⟨(R u29 Z1477 29),Z6126,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3394,(R (R Z7666 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z165,Z3765,Z165,Z165⟩,⟨Z1101,(R (R Z5148 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u107 Z1818 107),Z6456,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2668,(R (R Z7247 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z356,(R (R Z4132 u14 14) u78 78),Z356,Z356⟩,⟨(R u120 Z1242 120),(R Z5353 u84 84),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 (R u104 Z2087 104) 120),Z6738,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨Z2959,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z559,Z4748,Z559,Z559⟩,⟨Z1407,Z5962,Z1407,Z1407⟩,⟨(R u43 Z2251 43),(R Z6885 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3117 45),(R (R Z7530 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5023,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1576 29),Z6190,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u104 Z2476 104),(R Z7060 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3467,(R (R Z7729 u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R (R Z7847 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z936,(R (R Z5071 u14 14) u78 78),Z936,Z936⟩,⟨Z1617,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1617,Z1617⟩,⟨(R u49 Z2523 49),Z7115,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3862,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1133,(R (R Z5171 u14 14) u78 78),Z1133,Z1133⟩,⟨(R u104 Z1876 104),Z6552,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u120 Z2762 120),(R Z7309 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z393,(R (R Z4179 u14 14) u78 78),Z393,Z393⟩,⟨(R u30 Z1314 30),Z5440,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2197,(R Z6768 u16 16),Z2197,Z2197⟩,⟨Z2993,Z7419,Z2993,Z2993⟩⟩,⟨⟨Z610,Z4782,Z610,Z610⟩,⟨Z1427,(R (R Z6028 u64 64) u128 128),Z1427,Z1427⟩,⟨(R u45 Z2311 45),Z6934,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3211,Z7585,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,(R (R Z5092 u14 14) u78 78),Z997,Z997⟩,⟨(R (R Z1673 u94 94) u128 128),Z6338,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2555 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,(R (R Z3980 u14 14) u78 78),Z285,Z285⟩,⟨(R u23 Z1157 23),(R Z5195 u84 84),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R Z1967 u40 40),Z6674,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u23 Z2805 23),(R Z7329 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4268 u84 84),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1343,Z5678,Z1343,Z1343⟩,⟨(R u43 Z2222 43),Z6794,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),(R (R Z7452 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4911 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1455,Z6088,Z1455,Z1455⟩,⟨(R u109 Z2328 109),Z6975,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,Z7633,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1078,(R (R Z5124 u14 14) u78 78),Z1078,Z1078⟩,⟨Z1772,(R (R Z6398 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2616 113),Z7211,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,Z4084,Z331,Z331⟩,⟨Z1201,Z5271,Z1201,Z1201⟩,⟨(R u104 Z2032 104),(R Z6715 u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u120 (R u104 Z2882 104) 120),(R Z7351 u16 16),(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4592,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1383,Z5777,Z1383,Z1383⟩,⟨(R u107 Z2239 107),(R (R Z6838 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3092,Z7504,Z3092,Z3092⟩⟩,⟨⟨Z812,(R Z4942 u84 84),Z812,Z812⟩,⟨(R u30 (R u29 Z1523 29) 30),Z6140,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7032,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3418,(R (R Z7681 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z178,Z3800,Z178,Z178⟩,⟨Z1105,(R (R Z5152 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u107 Z1830 107),Z6476,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2682 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4144 u14 14) u78 78),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1254,(R Z5362 u84 84),Z1254,Z1254⟩,⟨(R u120 (R u104 Z2091 104) 120),Z6744,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨Z2971,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1411,Z5976,Z1411,Z1411⟩,⟨(R u107 Z2271 107),Z6889,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3139 109),(R (R Z7551 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5037,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1580 23),Z6218,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2505 49),Z7069,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,Z7749,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R (R Z7765 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z904,(R (R (R Z5057 u14 14) u78 78) u84 84),Z904,Z904⟩,⟨(R u29 Z1585 29),(R Z6244 u16 16),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2510 113),Z7083,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3817,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1110 30),(R (R Z5158 u14 14) u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z1858 u40 40),(R (R Z6492 u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2720 113),(R Z7294 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z382,(R (R Z4158 u14 14) u78 78),Z382,Z382⟩,⟨(R Z1301 u93 93),(R Z5380 u84 84),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6749,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2978,Z7400,Z2978,Z2978⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4759 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,Z5990,Z1416,Z1416⟩,⟨(R u107 Z2277 107),Z6904,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u30 Z3176 30),(R (R Z7566 u64 64) u128 128),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R Z5078 u14 14) u78 78) u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R Z1623 u87 87),Z6304,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2528 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R Z1145 u94 94),(R (R Z5177 u14 14) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 Z1892 45),(R (R Z6568 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2773 120),(R Z7316 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u104 Z399 104),(R (R Z4188 u14 14) u78 78),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u30 Z1319 30),Z5588,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2203,(R Z6777 u16 16),Z2203,Z2203⟩,⟨Z2998,Z7429,Z2998,Z2998⟩⟩,⟨⟨Z615,Z4806,Z615,Z615⟩,⟨Z1432,Z6046,Z1432,Z1432⟩,⟨(R u109 Z2316 109),Z6947,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,(R (R Z7596 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,(R (R Z5097 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6358,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2575,(R Z7177 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),Z4016,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1162 23),(R Z5207 u84 84),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u104 Z1984 104),(R (R Z6688 u64 64) u128 128),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u120 Z2819 120),(R Z7335 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z499,Z4322,Z499,Z499⟩,⟨(R Z1354 u94 94),Z5695,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2227 107),Z6803,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3052,Z7480,Z3052,Z3052⟩⟩,⟨⟨Z753,(R (R Z4916 u14 14) u78 78),Z753,Z753⟩,⟨(R Z1464 u84 84),Z6102,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2334 45),Z6984,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,Z7647,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5130 u14 14) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1779,Z6432,Z1779,Z1779⟩,⟨(R Z2650 u56 56),Z7228,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z348,Z4120,Z348,Z348⟩,⟨(R u23 Z1207 23),Z5298,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u104 Z2079 104),Z6731,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u113 Z2924 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4708,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1392,Z5826,Z1392,Z1392⟩,⟨(R u43 Z2244 43),(R (R Z6862 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3101 u128 128),Z7512,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z823,Z4961,Z823,Z823⟩,⟨(R u30 Z1534 30),Z6162,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7050,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3437,Z7690,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R (R Z7814 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z927,(R (R Z5063 u14 14) u78 78),Z927,Z927⟩,⟨(R u23 Z1589 23),(R Z6252 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2514 113),Z7092,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3847,Z194,Z194⟩,⟨Z1114,(R (R Z5163 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u104 Z1864 104),Z6518,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2734,(R Z7299 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4168 u14 14) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1306 u93 93),(R Z5385 u84 84),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6760,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2985,Z7408,Z2985,Z2985⟩⟩,⟨⟨Z599,(R (R Z4763 u14 14) u78 78),Z599,Z599⟩,⟨Z1420,Z6002,Z1420,Z1420⟩,⟨(R u45 Z2300 45),(R Z6917 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3201,Z7571,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R (R (R Z5082 u14 14) u78 78) u84 84),Z990,Z990⟩,⟨(R u30 Z1636 30),Z6318,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2532 49),Z7155,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z270,Z3882,Z270,Z270⟩,⟨(R u23 Z1150 23),(R (R Z5182 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z1931 109),(R (R Z6626 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2777,(R Z7320 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z437 65),Z4208,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1325 30),Z5614,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2212 43),Z6781,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3011 43),Z7436,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4886,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z6058,Z1442,Z1442⟩,⟨(R u109 Z2321 109),Z6960,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3261 u128 128),Z7609,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1006,(R (R Z5115 u14 14) u78 78),Z1006,Z1006⟩,⟨Z1731,Z6370,Z1731,Z1731⟩,⟨(R u113 Z2602 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4050 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1166 23),Z5221,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1996,(R (R Z6700 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7340 u16 16),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4476,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1359 u94 94),Z5706,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2232 107),(R (R Z6817 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3075 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z774,(R Z4921 u84 84),Z774,Z774⟩,⟨(R u30 (R u29 Z1471 29) 30),Z6114,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u109 Z2357 109),Z6997,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3378,Z7662,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z160,Z3762,Z160,Z160⟩,⟨Z1098,(R (R Z5135 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1784,(R (R Z6448 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u120 Z2660 120),(R (R Z7237 u64 64) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4129 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1218,(R Z5347 u84 84),Z1218,Z1218⟩,⟨(R u120 (R u104 Z2083 104) 120),Z6735,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨Z2942,(R Z7375 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z556 107),(R Z4735 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1398,Z5956,Z1398,Z1398⟩,⟨(R u43 Z2248 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3105,(R (R Z7521 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z827 u78 78),Z4990,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u29 Z1573 29),Z6174,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7056 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3463,Z7707,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R (R Z7831 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),(R (R Z5067 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1604,(R Z6274 u16 16),Z1604,Z1604⟩,⟨(R u113 Z2518 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3859,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,(R (R Z5167 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1873,Z6540,Z1873,Z1873⟩,⟨(R Z2758 u56 56),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z390,(R (R Z4172 u14 14) u78 78),Z390,Z390⟩,⟨Z1310,(R Z5395 u84 84),Z1310,Z1310⟩,⟨Z2177,(R Z6765 u16 16),Z2177,Z2177⟩,⟨Z2989,Z7415,Z2989,Z2989⟩⟩,⟨⟨Z605,Z4769,Z605,Z605⟩,⟨Z1424,Z6018,Z1424,Z1424⟩,⟨(R u45 Z2308 45),(R Z6927 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7577 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z994,(R (R (R Z5087 u14 14) u78 78) u84 84),Z994,Z994⟩,⟨Z1659,Z6332,Z1659,Z1659⟩,⟨(R u113 Z2552 113),Z7167,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3886,Z276,Z276⟩,⟨(R u23 Z1154 23),(R (R Z5190 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z1964 u40 40),Z6642,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2785,(R Z7325 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z463,Z4252,Z463,Z463⟩,⟨Z1337,Z5666,Z1337,Z1337⟩,⟨(R u43 Z2217 43),Z6788,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3033 107),Z7445,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z724,(R (R Z4906 u14 14) u78 78),Z724,Z724⟩,⟨Z1449,Z6074,Z1449,Z1449⟩,⟨(R u109 Z2325 109),Z6969,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3321,(R (R Z7629 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1014,(R (R Z5120 u14 14) u78 78),Z1014,Z1014⟩,⟨Z1756,Z6386,Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z7203,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4064,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1172 23),Z5257,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R Z2020 u40 40),(R (R Z6712 u64 64) u128 128),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u120 (R u104 Z2876 104) 120),(R Z7345 u16 16),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4582,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1371,Z5772,Z1371,Z1371⟩,⟨(R u107 Z2236 107),(R (R Z6828 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3080,Z7498,Z3080,Z3080⟩⟩,⟨⟨Z809,Z4936,Z809,Z809⟩,⟨(R u29 Z1492 29),Z6130,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2363 109),Z7018,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3395,Z7669,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z172,Z3767,Z172,Z172⟩,⟨Z1102,(R (R Z5149 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u107 Z1819 107),Z6462,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2671 120),Z7255,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z359,(R (R Z4138 u14 14) u78 78),Z359,Z359⟩,⟨(R u120 Z1243 120),(R Z5354 u84 84),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u104 Z2088 104),Z6740,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2962,(R Z7388 u16 16),Z2962,Z2962⟩⟩,⟨⟨Z565,Z4749,Z565,Z565⟩,⟨Z1408,(R Z5968 u16 16),Z1408,Z1408⟩,⟨(R u43 Z2252 43),Z6886,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7541,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5024,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1577 23),Z6194,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R Z2484 u128 128),(R Z7063 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3491,(R (R Z7732 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3602,(R (R Z7848 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u23 Z941 23),(R (R Z5072 u14 14) u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2524 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,(R (R Z5172 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1879,Z6554,Z1879,Z1879⟩,⟨(R u120 Z2764 120),(R Z7310 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4180 u14 14) u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1315,Z5442,Z1315,Z1315⟩,⟨Z2198,(R Z6769 u16 16),Z2198,Z2198⟩,⟨Z2994,(R (R Z7422 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z611,(R Z4796 u84 84),Z611,Z611⟩,⟨Z1428,Z6032,Z1428,Z1428⟩,⟨(R u45 Z2312 45),Z6935,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3232 u64 64),(R (R Z7587 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,(R (R Z5093 u14 14) u78 78),Z998,Z998⟩,⟨(R (R Z1674 u94 94) u128 128),Z6340,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2556 113),(R Z7173 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,(R Z3988 u84 84),Z286,Z286⟩,⟨(R u23 Z1158 23),(R Z5198 u84 84),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z1969 u40 40),Z6676,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u23 Z2807 23),(R Z7330 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4274 u84 84),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1347,Z5688,Z1347,Z1347⟩,⟨(R u43 Z2223 43),Z6795,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),Z7463,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4912 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1458,Z6092,Z1458,Z1458⟩,⟨Z2329,Z6977,Z2329,Z2329⟩,⟨Z3337,Z7635,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5125 u14 14) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1774,(R (R Z6400 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u113 Z2617 113),Z7212,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z335,Z4088,Z335,Z335⟩,⟨(R u23 Z1202 23),Z5274,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2041,Z6717,Z2041,Z2041⟩,⟨(R u120 (R u104 Z2885 104) 120),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4604,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,Z5778,Z1385,Z1385⟩,⟨(R u107 Z2240 107),Z6843,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3093,Z7507,Z3093,Z3093⟩⟩,⟨⟨Z813,(R Z4943 u84 84),Z813,Z813⟩,⟨(R u30 (R u29 Z1524 29) 30),Z6142,(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3432,Z7683,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z182,Z3810,Z182,Z182⟩,⟨(R u30 Z1106 30),(R (R Z5154 u14 14) u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1833,Z6478,Z1833,Z1833⟩,⟨(R u49 Z2688 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4150 u14 14) u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u29 Z1255 29),(R Z5374 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 (R u104 Z2092 104) 120),Z6745,(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨Z2972,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4753 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1412,Z5980,Z1412,Z1412⟩,⟨(R u107 Z2272 107),Z6897,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3143 109),Z7558,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5040,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1581 23),Z6222,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2506 113),Z7070,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R (R Z7753 u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33901 ok33901)
