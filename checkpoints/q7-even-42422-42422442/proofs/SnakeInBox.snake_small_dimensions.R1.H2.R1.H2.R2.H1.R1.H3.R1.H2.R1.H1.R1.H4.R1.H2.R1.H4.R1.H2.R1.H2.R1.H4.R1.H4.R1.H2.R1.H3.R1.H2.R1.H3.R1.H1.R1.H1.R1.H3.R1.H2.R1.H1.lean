import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s19807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86865713889310) (lf 57349) (lf 57349)) (node (lf 11544125578) (lf 6493992579054663139336) (lf 11544125578) (lf 11544125578)) (node (lf 53331750412361) (lf 8560226089090658467876) (lf 53331750412361) (lf 53331750412361)) (lf 3162411)) (node (node (lf 9887652990688889487364) (lf 954873077803057192) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189365777) (lf 134151156957196) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564368585) (lf 9003056039848619868208) (lf 14564368585) (lf 14564368585)) (lf 3490145)) (node (node (lf 1220629) (lf 100059853537332) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 6936804512115580141582) (lf 101717107859607) (lf 101717107859607)) (lf 13282160193960348811304) (lf 116561319460928)) (node (node (lf 10671546511) (lf 109957605818432) (lf 10671546511) (lf 10671546511)) (node (lf 5302181895) (lf 828759099197292592) (lf 5302181895) (lf 5302181895)) (lf 112434676543674628493180980) (lf 79171280175120))) (node (node (node (lf 1089541) (lf 900806791725056030) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 8707610875103090622472) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858317001) (lf 6936777503711955402790) (lf 114912858317001) (lf 114912858317001)) (lf 3522869)) (node (node (lf 113809185431687) (lf 94564442865708) (lf 113809185431687) (lf 113809185431687)) (node (lf 132503030849709) (lf 801734195516096524) (lf 132503030849709) (lf 132503030849709)) (node (lf 794719) (lf 9003074055346641010738) (lf 794719) (lf 794719)) (lf 3244399)) (node (node (lf 12282175639) (lf 112158508154932) (lf 12282175639) (lf 12282175639)) (node (lf 11511056563710483300376) (lf 8707601874500905631764) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 110016824881924623630630956) (lf 13087244384)) (node (node (lf 88255274414894044026257412) (lf 131949717749824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614661) (lf 103364831330364) (lf 114912455614661) (lf 114912455614661)) (lf 8389566525) (lf 1080943082923098128))) (node (node (node (lf 9597689991) (lf 86869740879902) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 7231952413996934955016) (lf 130304812884133) (lf 130304812884133)) (node (lf 696403) (lf 8707655929791062081578) (lf 696403) (lf 696403)) (lf 3522881)) (node (node (lf 1187857) (lf 900814491796176940) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 1044932977064558604) (lf 31339638579237) (lf 31339638579237)) (node (lf 7315726437) (lf 1044938475025793084) (lf 7315726437) (lf 7315726437)) (lf 3383707)) (node (node (lf 101715631349911) (lf 100063880151094) (lf 101715631349911) (lf 101715631349911)) (node (lf 68723839311925) (lf 9002839851673342902292) (lf 68723839311925) (lf 68723839311925)) (lf 13503521126143398363182) (lf 783705503087001616)) (node (node (lf 126456052375686) (lf 1080977167783559246) (lf 126456052375686) (lf 126456052375686)) (node (lf 5302231115) (lf 747687705479266340) (lf 5302231115) (lf 5302231115)) (lf 3514795) (lf 774702703086764056))) (node (node (node (lf 84122371432583) (lf 100059853537320) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049777679) (lf 9003056017858387312648) (lf 61026049777679) (lf 61026049777679)) (node (lf 680007) (lf 9002812845468741419056) (lf 680007) (lf 680007)) (lf 3457359)) (node (node (lf 114909770817679) (lf 95663954542638) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325524299813) (lf 747685508603494414) (lf 64325524299813) (lf 64325524299813)) (lf 15906676901) (lf 107214061174830)) (node (node (lf 7969822190145161560200) (lf 927851479636181050) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1630403) (lf 765703206855852070) (lf 1630403) (lf 1630403)) (lf 7583965233) (lf 79169132593168)) (node (node (lf 57728185999397) (lf 7674485120582419595272) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 6936777502612443775012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3522841) (lf 83569326637080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774706003769131038) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350187) (lf 7674584199774221926408) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412305) (lf 1044925280886259748) (lf 53331750412305) (lf 53331750412305)) (lf 3359023)) (node (node (lf 9887797121270329483268) (lf 113256140750888) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 35737416622097) (lf 828752495148040204) (lf 35737416622097) (lf 35737416622097)) (node (lf 14564270233) (lf 8560118010396182773810) (lf 14564270233) (lf 14564270233)) (lf 3228003)) (node (node (lf 14295408787) (lf 6442926132) (lf 14295408787) (lf 14295408787)) (node (lf 828762948696850582) (lf 738678309751390228) (lf 828762948696850582) (lf 828762948696850582)) (lf 15638257865) (lf 109964249792584)) (node (node (lf 88521357598865) (lf 954875276826345536) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503843527) (lf 828760198708920370) (lf 15503843527) (lf 15503843527)) (lf 7986896951) (lf 7600959357463881646096))) (node (node (node (lf 2483134469) (lf 1080950779504230430) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723173) (lf 7674611221371986198536) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858284177) (lf 7674674288259443916838) (lf 114912858284177) (lf 114912858284177)) (lf 3211577)) (node (node (lf 96217938911371) (lf 819749698503360556) (lf 96217938911371) (lf 96217938911371)) (node (lf 131953275027628) (lf 936842186350477324) (lf 131953275027628) (lf 131953275027628)) (node (lf 843877) (lf 9002857885863061717048) (lf 843877) (lf 843877)) (lf 3228021)) (node (node (lf 12282224791) (lf 116554675683380) (lf 12282224791) (lf 12282224791)) (node (lf 32439015923739) (lf 6567833605142233874452) (lf 32439015923739) (lf 32439015923739)) (lf 132507057823917) (lf 684626312090026000)) (node (node (lf 15302172804) (lf 927851480844189768) (lf 15302172804) (lf 15302172804)) (node (lf 114912455598217) (lf 1062963872007028816) (lf 114912455598217) (lf 114912455598217)) (lf 14020088509751603462204) (lf 711652310450946072))) (node (node (node (lf 10134610055) (lf 94566321848360) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 828737105609293832) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762089264516544363790356) (lf 6936804527508742930474) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3260741)) (node (node (lf 26939175854089) (lf 927836089560449068) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538661834773) (lf 1044936275599491084) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852630117) (lf 8707908152260916215888) (lf 7852630117) (lf 7852630117)) (lf 107212048400400)) (node (node (lf 119307817394325) (lf 954863183003811894) (lf 119307817394325) (lf 119307817394325)) (node (lf 1548460) (lf 9003074038853966594068) (lf 1548460) (lf 1548460)) (lf 7584211053) (lf 900799095143464976)) (node (node (lf 22542605918217) (lf 116556554829908) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 6936741473815424745508) (lf 59928820162629) (lf 59928820162629)) (lf 3293453) (lf 783709902341521432))) (node (node (node (lf 110511187435657) (lf 109955995090984) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524510375) (lf 846754799297871884) (lf 97318524510375) (lf 97318524510375)) (node (lf 974871) (lf 828759095841849392) (lf 974871) (lf 974871)) (lf 3391829)) (node (node (lf 114910844559497) (lf 927837185984954414) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337380) (lf 846764700405825550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1892455) (lf 113262784528436)) (node (node (lf 12617777300) (lf 112156629106746) (lf 12617777300) (lf 12617777300)) (node (lf 97926681115943859833552900) (lf 846768000148668454) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132506789224625) (lf 79173159125008)) (node (node (lf 57727649128457) (lf 7674512142180183867400) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644899552838074382) (lf 9002812838871671652388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3473695) (lf 83569326686232)))) (node (node (node (node (lf 1597573) (lf 783713204902936606) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 9002749773083725561864) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388905489) (lf 8560054953404329705510) (lf 44535388905489) (lf 44535388905489)) (lf 3178801)) (node (node (lf 43433863553039) (lf 131948912312360) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416605713) (lf 1062939679260966924) (lf 35737416605713) (lf 35737416605713)) (node (lf 614427) (lf 8560136024794692288562) (lf 614427) (lf 614427)) (lf 3211625)) (node (node (lf 954846693886673028) (lf 113254932676660) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 846764700808478740) (lf 31339772813337) (lf 31339772813337)) (lf 16175145161) (lf 112163273277516)) (node (node (lf 319523) (lf 113256140750912) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 1098976176351641650) (lf 1646665) (lf 1646665)) (lf 16443449529) (lf 7600977371862391160848))) (node (node (node (lf 10000343173) (lf 900806795214782494) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511147) (lf 7674638242969750470664) (lf 103915728511147) (lf 103915728511147)) (node (lf 132505178579089) (lf 8560136018197622521894) (lf 132505178579089) (lf 132505178579089)) (lf 3506491)) (node (node (lf 113810124955783) (lf 900814488306450476) (lf 113810124955783) (lf 113810124955783)) (node (lf 32439284441139) (lf 846773490995822604) (lf 32439284441139) (lf 32439284441139)) (node (lf 876647) (lf 8707908139066776682552) (lf 876647) (lf 876647)) (lf 3449251)) (node (node (lf 10330428896601853558792) (lf 131949717749812) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 9002803822876323872788) (lf 1548349) (lf 1548349)) (lf 131957302001836) (lf 684626316519211024)) (node (node (lf 88859811120685952419553314) (lf 1080973870054113352) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035209) (lf 129753110397036) (lf 128107132035209) (lf 128107132035209)) (lf 7584096321) (lf 83566776352792))) (node (node (node (lf 13356032135) (lf 95663954444328) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349391) (lf 846751504118808584) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470204565) (lf 8560136020396645777450) (lf 134704470204565) (lf 134704470204565)) (lf 3424585)) (node (node (lf 44531361882121) (lf 94566322274348) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 936852081955274764) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852564517) (lf 1062977062791118952) (lf 7852564517) (lf 7852564517)) (lf 107212987432990)) (node (node (lf 119307817394313) (lf 1080963974449463350) (lf 119307817394313) (lf 119307817394313)) (node (lf 12215238814) (lf 801730904363253796) (lf 12215238814) (lf 12215238814)) (lf 7584211025) (lf 79173159026704)) (node (node (lf 57727649128487) (lf 87970057125896) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947140) (lf 6567833613938326896676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3522833) (lf 83567179104280))) (node (node (node (lf 900803497552822404) (lf 112155286831144) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524477583) (lf 936830091722391564) (lf 97318524477583) (lf 97318524477583)) (node (lf 14497136790) (lf 8560136023695180660784) (lf 14497136790) (lf 14497136790)) (lf 3359067)) (node (node (lf 936845489248256136) (lf 918829987938271278) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11437233557518980268054) (lf 87970460581902) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6912794663) (lf 107214598307894)) (node (node (lf 1540244) (lf 113258019799098) (lf 1540244) (lf 1540244)) (node (lf 117111747289221) (lf 1062940782262845478) (lf 117111747289221) (lf 117111747289221)) (lf 132506990543024) (lf 79169132642320)) (node (node (lf 32438747488267) (lf 801728703729385480) (lf 32438747488267) (lf 32438747488267)) (node (lf 13960339598) (lf 8707691955289546227748) (lf 13960339598) (lf 13960339598)) (lf 3195173) (lf 900803494800850968)))) (node (node (node (node (lf 1204363) (lf 819742000042917918) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 6789149491433807593480) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192777) (lf 7231916401692590342182) (lf 62128917192777) (lf 62128917192777)) (lf 3375413)) (node (node (lf 96216999387275) (lf 783720901484331052) (lf 96216999387275) (lf 96216999387275)) (node (lf 62126769446929) (lf 846767993437601804) (lf 62126769446929) (lf 62126769446929)) (node (lf 8389402717) (lf 936846586410565682) (lf 8389402717) (lf 8389402717)) (lf 3195245)) (node (node (lf 3691241495) (lf 8322023476) (lf 3691241495) (lf 3691241495)) (node (lf 35737953542185) (lf 6493992585651732906004) (lf 35737953542185) (lf 35737953542185)) (lf 7449960491) (lf 116561319788628)) (node (node (lf 55528088969221) (lf 1080980466318344256) (lf 55528088969221) (lf 55528088969221)) (node (lf 99135164195684672269221896) (lf 1098979474886524984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16376332472) (lf 8855364976076177129488))) (node (node (node (lf 13221666949) (lf 927828391100006430) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884139) (lf 7674647250169005228040) (lf 130304812884139) (lf 130304812884139)) (node (lf 8855378520966094717072) (lf 6567833617236861780010) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3375425)) (node (node (lf 7600770206283894702214) (lf 94564442964012) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12215279762) (lf 1062946276330831884) (lf 12215279762) (lf 12215279762)) (node (lf 1876163) (lf 8707746011679214305340) (lf 1876163) (lf 1876163)) (lf 3391869)) (node (node (lf 10330573028832560971784) (lf 927841584031465526) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33539064504365) (lf 9002812830075578630164) (lf 33539064504365) (lf 33539064504365)) (lf 13503521126143666995278) (lf 7526983229984559317008)) (node (node (lf 127005875298439) (lf 954875279510765644) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560226109437932765320) (lf 6936723459416915230756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3252619) (lf 954846689523728408))) (node (node (node (lf 22541666230281) (lf 113254932578344) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026184060943) (lf 8707800026287440527368) (lf 61026184060943) (lf 61026184060943)) (node (lf 729171) (lf 9003056036550084984874) (lf 729171) (lf 729171)) (lf 3457357)) (node (node (lf 10035389090457605750796) (lf 95663954493486) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638464533) (lf 1098981670956531724) (lf 31339638464533) (lf 31339638464533)) (lf 15638241477) (lf 13087014952)) (node (node (lf 7969714099905612644488) (lf 116553870213178) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543153) (lf 1044925284241702948) (lf 4362543153) (lf 4362543153)) (lf 7584194641) (lf 783705504295010320)) (node (node (lf 31339370061861) (lf 936823494652559368) (lf 31339370061861) (lf 31339370061861)) (node (lf 15839371460) (lf 8560081973902582349860) (lf 15839371460) (lf 15839371460)) (lf 3408153) (lf 819738701508034584))) (node (node (node (lf 2885787659) (lf 131948912050216) (lf 2885787659) (lf 2885787659)) (node (lf 11745419407) (lf 101165807632396) (lf 11745419407) (lf 11745419407)) (node (lf 5973385241) (lf 8560226095687728234544) (lf 5973385241) (lf 5973385241)) (lf 3375457)) (node (node (lf 82814444134824463330082835) (lf 954858786836348974) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416639155) (lf 6936741461720796839950) (lf 12416639155) (lf 12416639155)) (lf 127558852591782) (lf 13087244346)) (node (node (lf 1288081172555055118) (lf 8322285626) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 8412670170696942895236) (lf 882798996190953514) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007157) (lf 900799095143661584)) (node (node (lf 90068884532266470469812234) (lf 936836692550746120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523156041) (lf 8707709969688055742500) (lf 44535523156041) (lf 44535523156041)) (lf 3162407) (lf 927825094444171288))))) (node (node (node (node (node (lf 90117) (lf 86867861372958) (lf 90117) (lf 90117)) (node (lf 11678343306) (lf 6567779555349635563528) (lf 11678343306) (lf 11678343306)) (node (lf 62127843434569) (lf 936838889829171236) (lf 62127843434569) (lf 62127843434569)) (lf 3195179)) (node (node (lf 9887797105876965343236) (lf 109957605818408) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622121) (lf 765702099425329164) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777877) (lf 1062946276465541168) (lf 1777877) (lf 1777877)) (lf 3514795)) (node (node (lf 46732801155093) (lf 100062001020980) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388647) (lf 7674692289463813898254) (lf 12282388647) (lf 12282388647)) (lf 13282160193960214593576) (lf 13087014976)) (node (node (lf 87971601760398) (lf 1080973869248479296) (lf 87971601760398) (lf 87971601760398)) (node (lf 13893181639) (lf 846773497706807344) (lf 13893181639) (lf 13893181639)) (lf 13724936101521842143284) (lf 1080943082922835984))) (node (node (node (lf 872488965) (lf 918821190502973470) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 747672312316477448) (lf 59927477755949) (lf 59927477755949)) (node (lf 132505178595533) (lf 7231925408891845099558) (lf 132505178595533) (lf 132505178595533)) (lf 3359031)) (node (node (lf 96217938927759) (lf 94566321913900) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030849681) (lf 828755793682972684) (lf 132503030849681) (lf 132503030849681)) (node (lf 778319) (lf 7674692312553558081592) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 10671546515) (lf 954876376337989684) (lf 10671546515) (lf 10671546515)) (node (lf 12416639129) (lf 9002749779680795328532) (lf 12416639129) (lf 12416639129)) (lf 110016382146554406048989228) (lf 131954482577520)) (node (node (lf 11544076420) (lf 7600977402648716738632) (lf 11544076420) (lf 11544076420)) (node (lf 128106595147973) (lf 1098981673909780540) (lf 128106595147973) (lf 128106595147973)) (lf 8389500989) (lf 79173159485456))) (node (node (node (lf 10134560903) (lf 1080950780309930014) (lf 10134560903) (lf 10134560903)) (node (lf 846773498580123812) (lf 7674674271766769500168) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 679955) (lf 6789203553321033809962) (lf 679955) (lf 679955)) (lf 3547567)) (node (node (lf 9346855575561) (lf 8855355984270085161004) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 1098976173398310924) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852597349) (lf 1062952873535307836) (lf 7852597349) (lf 7852597349)) (lf 107212047908880)) (node (node (lf 101715094462601) (lf 900819987475267638) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570810925) (lf 9002857866071852417044) (lf 68723570810925) (lf 68723570810925)) (lf 13503516619794991923246) (lf 819734300642836496)) (node (node (lf 1035927981531652230) (lf 113258019946574) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7181295691) (lf 6494019616045590200356) (lf 7181295691) (lf 7181295691)) (lf 3547567) (lf 7379472332187444281368))) (node (node (node (lf 84122371432581) (lf 100062001020968) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142049619144025096206) (lf 9003074032256896827400) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 679959) (lf 7674674293757002055728) (lf 679959) (lf 679959)) (lf 3490127)) (node (node (lf 114910844559503) (lf 95665833590830) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325524299797) (lf 765699907113009166) (lf 64325524299797) (lf 64325524299797)) (lf 16443547845) (lf 107214061436974)) (node (node (lf 3959676955) (lf 109957605818426) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 792724804620124198) (lf 1613893) (lf 1613893)) (lf 132507057856721) (lf 918813493921480720)) (node (node (lf 57727112224777) (lf 6051198663690790535176) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 7231925407792333471780) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3359007) (lf 83571205685272)))) (node (node (node (node (lf 1106053) (lf 774706005648179230) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 8560027915313891016712) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 9003074047650059616292) (lf 62127843434513) (lf 62127843434513)) (lf 3408175)) (node (node (lf 1171471) (lf 113258019799080) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 846766893925957644) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777817) (lf 8707691962986127622194) (lf 1777817) (lf 1777817)) (lf 3309923)) (node (node (lf 10268876933) (lf 8321974324) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 747685509006147604) (lf 1515577) (lf 1515577)) (lf 16175145189) (lf 1080973874818842696)) (node (node (lf 10805780625) (lf 112156629106752) (lf 10805780625) (lf 10805780625)) (node (lf 13893165191) (lf 846774597218435122) (lf 13893165191) (lf 13893165191)) (lf 7986798647) (lf 7822320286348798918672))) (node (node (node (lf 4630618117) (lf 86869740617758) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 8560054936911655288840) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595473) (lf 8560118003799113007142) (lf 132505178595473) (lf 132505178595473)) (lf 3359035)) (node (node (lf 113810124955787) (lf 94562295431212) (lf 113810124955787) (lf 113810124955787)) (node (lf 1080961229026328720) (lf 1062942977795899404) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 876645) (lf 8560172056890246201400) (lf 876645) (lf 876645)) (lf 3277173)) (node (node (lf 12282159239) (lf 116556554731572) (lf 12282159239) (lf 12282159239)) (node (lf 1414163272303001642) (lf 6789194534027151147028) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 132507057627309) (lf 684626312492679184)) (node (node (lf 1368103) (lf 8855365006862502707272) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 114359947608144) (lf 128107668906181) (lf 128107668906181)) (lf 8389533793) (lf 711652312329994264))) (node (node (node (lf 11208351879) (lf 95661001654312) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877965025444) (lf 7674692286165279014920) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 102762974726248130400632852) (lf 8560118005998136262698) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293509)) (node (node (lf 44531361898505) (lf 954857685445673004) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325524299827) (lf 1062950674377408524) (lf 64325524299827) (lf 64325524299827)) (node (lf 7315693637) (lf 1044949470142070864) (lf 7315693637) (lf 7315693637)) (lf 107212584779800)) (node (node (lf 101715094446217) (lf 954863184882860086) (lf 101715094446217) (lf 101715094446217)) (node (lf 1499311) (lf 747687708834709540) (lf 1499311) (lf 1499311)) (lf 62129856946225) (lf 918813493921382416)) (node (node (lf 57727112241189) (lf 1080980467123880020) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 7674611236765148987428) (lf 44535388872717) (lf 44535388872717)) (lf 3326221) (lf 7379481339386699038744))) (node (node (node (lf 684626317392527492) (lf 6442926120) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879702699) (lf 936826793187459084) (lf 11879702699) (lf 11879702699)) (node (lf 1777863) (lf 9002839867066505691184) (lf 1777863) (lf 1777863)) (lf 3473749)) (node (node (lf 114910844690577) (lf 95663954591790) (lf 114910844690577) (lf 114910844690577)) (node (lf 93091568025198314593337364) (lf 936836692953399310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7449944167) (lf 13087014964)) (node (node (lf 1310868) (lf 112158508154938) (lf 1310868) (lf 1310868)) (node (lf 117111747322053) (lf 882796797167697958) (lf 117111747322053) (lf 117111747322053)) (lf 132506990739664) (lf 819734301314039824)) (node (node (lf 57728185999369) (lf 9002677715489687502856) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858267791) (lf 6936804524210208047140) (lf 114912858267791) (lf 114912858267791)) (lf 3490079) (lf 1080947480969347096)))) (node (node (node (node (lf 1138823) (lf 86865713987614) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 6272640657369000624136) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192781) (lf 6567833615037838524454) (lf 62128917192781) (lf 62128917192781)) (lf 3211569)) (node (node (lf 43432789794827) (lf 8322285608) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737416572945) (lf 1098968476816801804) (lf 35737416572945) (lf 35737416572945)) (node (lf 12765570287955020955674) (lf 9002857882564526833714) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3228009)) (node (node (lf 1237015) (lf 116553870213172) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 1044923084413141012) (lf 35737953558569) (lf 35737953558569)) (lf 1080992019110461640) (lf 113262784675918)) (node (node (lf 352291) (lf 1080977167783411776) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 846777895753318456) (lf 57729796874309) (lf 57729796874309)) (lf 15638143161) (lf 918813495263854608))) (node (node (node (lf 11074084997) (lf 918821191845249054) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 8560081958509419560968) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178546321) (lf 846767996793225254) (lf 132505178546321) (lf 132505178546321)) (lf 3178813)) (node (node (lf 113811198697607) (lf 918828887084367916) (lf 113811198697607) (lf 113811198697607)) (node (lf 92487031319405306755432466) (lf 882802288551657484) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 942115) (lf 1044936276002537528) (lf 942115) (lf 942115)) (lf 3187075)) (node (node (lf 10330573011789929414664) (lf 100059853570102) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738222026805) (lf 6789203541226405904404) (lf 35738222026805) (lf 35738222026805)) (lf 1080994217999302828) (lf 6420178585559972954128)) (node (node (lf 88859811084653856798556166) (lf 927853679867445324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906121) (lf 6494001601647080685604) (lf 128107668906121) (lf 128107668906121)) (lf 3162371) (lf 83567179005976))) (node (node (node (lf 1122313) (lf 95665833492520) (lf 1122313) (lf 1122313)) (node (lf 61026184060971) (lf 9002857859474782650376) (lf 61026184060971) (lf 61026184060971)) (node (lf 134154915848388) (lf 8707709972986590625834) (lf 134154915848388) (lf 134154915848388)) (lf 3457353)) (node (node (lf 44533509398541) (lf 1080958476891324460) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538930286629) (lf 1044938474622779404) (lf 33538930286629) (lf 33538930286629)) (node (lf 6778560549) (lf 1099005860212752488) (lf 6778560549) (lf 6778560549)) (lf 107212987695134)) (node (node (lf 119309428072601) (lf 109955995140154) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738222010417) (lf 828752502127525924) (lf 35738222010417) (lf 35738222010417)) (lf 7584210993) (lf 774698305040252944)) (node (node (lf 31338833174537) (lf 792708304429219848) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323589) (lf 6789194542823244169252) (lf 130306155323589) (lf 130306155323589)) (lf 3391763) (lf 83569326587928))) (node (node (node (lf 900803498022609030) (lf 113254932676648) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702671) (lf 90170691190796) (lf 11879702671) (lf 11879702671)) (node (lf 1777753) (lf 8707709976285125509168) (lf 1777753) (lf 1777753)) (lf 3391835)) (node (node (lf 936845490254913678) (lf 927837187193028654) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 11437512781245968695334) (lf 6789140487533087719438) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 15638257863) (lf 107214598537270)) (node (node (lf 1302559) (lf 116554675683386) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 91270203424806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132506722107568) (lf 900799095143612432)) (node (node (lf 58827831894059) (lf 828750301493657608) (lf 58827831894059) (lf 58827831894059)) (node (lf 114363102445710) (lf 9002839860469435924516) (lf 114363102445710) (lf 114363102445710)) (lf 3227941) (lf 900803496679899160)))) (node (node (node (node (lf 1597579) (lf 86865714036766) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 6936723444023752441864) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750363153) (lf 7674638259462424887334) (lf 53331750363153) (lf 53331750363153)) (lf 3391797)) (node (node (lf 113809185431691) (lf 94561892728876) (lf 113809185431691) (lf 113809185431691)) (node (lf 91880723694654925561987088) (lf 882796790993436684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241820749) (lf 9002947954557074407474) (lf 6241820749) (lf 6241820749)) (lf 3244397)) (node (node (lf 10268893331) (lf 109957605818420) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542169) (lf 6567779561946705330196) (lf 35737953542169) (lf 35737953542169)) (lf 1941613) (lf 131948912312355)) (node (node (lf 88253503491431971867082756) (lf 116556554731584) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527523827993837576) (lf 936852087324147772) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 134155989614776) (lf 927820696397660176))) (node (node (node (lf 13221798021) (lf 8855364983772758523934) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 8560090965708674318344) (lf 103915728511141) (lf 103915728511141)) (node (lf 1080978823360118928) (lf 6789194546121779052586) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3408193)) (node (node (lf 7600842263877932630150) (lf 1080958476085624876) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466514) (lf 1098975073886666764) (lf 1466514) (lf 1466514)) (node (lf 1892547) (lf 8560226102284798001212) (lf 1892547) (lf 1892547)) (lf 3416479)) (node (node (lf 84122774184073) (lf 954863182198341686) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860085) (lf 7674674278363839266836) (lf 68723570860085) (lf 68723570860085)) (lf 13503521126143666995246) (lf 711647912404434960)) (node (node (lf 100067236438150) (lf 1080976068271931468) (lf 100067236438150) (lf 100067236438150)) (node (lf 8560262138234951729288) (lf 7674593222366639472676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3318163) (lf 83569326489624))) (node (node (node (lf 40133852274697) (lf 6442876968) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841409253391) (lf 936823496666382344) (lf 25841409253391) (lf 25841409253391)) (node (lf 729159) (lf 6789203556619568693296) (lf 729159) (lf 729159)) (lf 3359055)) (node (node (lf 10035389090457605750792) (lf 95665833541678) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864357) (lf 107759522054156) (lf 64325255864357) (lf 64325255864357)) (lf 15638241445) (lf 107213926957100)) (node (node (lf 7969822190145161576596) (lf 6442975290) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1441187618913452080) (lf 1062939682751217700) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7584194609) (lf 7379481334988652527632)) (node (node (lf 26940786647049) (lf 720654014831771656) (lf 26940786647049) (lf 26940786647049)) (node (lf 129756332400836) (lf 8707655926492527198244) (lf 129756332400836) (lf 129756332400836)) (lf 3424537) (lf 819738703387082776))) (node (node (node (lf 2885804043) (lf 8322023464) (lf 2885804043) (lf 2885804043)) (node (lf 792729753094504590) (lf 103364830920716) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 6510288969) (lf 9002947953457562779696) (lf 6510288969) (lf 6510288969)) (lf 3408225)) (node (node (lf 10134659219) (lf 1080959575597514798) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 6936768483318561112078) (lf 101717107957927) (lf 101717107957927)) (lf 1908841) (lf 109964249595968)) (node (node (lf 1288081172555022350) (lf 131949717749818) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8412670172895966150788) (lf 1062942981286101034) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727329300533) (lf 918813493921579024)) (node (node (lf 96218878664843) (lf 1044923083607834632) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750412365) (lf 846766897281597476) (lf 53331750412365) (lf 53331750412365)) (lf 3211559) (lf 1080947480969609240))))) (node (node (node (node (node (lf 548869) (lf 86869740421150) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 6789140484234552836104) (lf 1417261) (lf 1417261)) (node (lf 44535523123217) (lf 9002947946860493013028) (lf 44535523123217) (lf 44535523123217)) (lf 3244331)) (node (node (lf 81000834017446539126980612) (lf 109959484866600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189333009) (lf 792723697592205324) (lf 26941189333009) (lf 26941189333009)) (node (lf 14564368537) (lf 6936804531906789441586) (lf 14564368537) (lf 14564368537)) (lf 3539297)) (node (node (lf 10182981059645083369476) (lf 100063880069172) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388631) (lf 8560136005003482988558) (lf 12282388631) (lf 12282388631)) (lf 16175145191) (lf 131954482479168)) (node (node (lf 10805829785) (lf 109959484866624) (lf 10805829785) (lf 10805829785)) (node (lf 15503794375) (lf 1044931881311469616) (lf 15503794375) (lf 15503794375)) (lf 16443547861) (lf 79173159223312))) (node (node (node (lf 2483101701) (lf 927828389891932190) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 6789167505832317108232) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858316945) (lf 8560090982201348735014) (lf 114912858316945) (lf 114912858316945)) (lf 3408183)) (node (node (lf 113810124972175) (lf 819749694476828716) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030833297) (lf 846770192460890124) (lf 132503030833297) (lf 132503030833297)) (node (lf 778271) (lf 8560136028093227171896) (lf 778271) (lf 778271)) (lf 3342703)) (node (node (lf 12282159251) (lf 113256140750900) (lf 12282159251) (lf 12282159251)) (node (lf 12416630936) (lf 6789149498030877360148) (lf 12416630936) (lf 12416630936)) (lf 110016824868412175078228012) (lf 684626310882066448)) (node (node (lf 15302230181) (lf 918844281589432392) (lf 15302230181) (lf 15302230181)) (node (lf 128107132035271) (lf 936856485370658884) (lf 128107132035271) (lf 128107132035271)) (lf 8389369917) (lf 1080943083728535568))) (node (node (node (lf 11208302727) (lf 94562295316520) (lf 11208302727) (lf 11208302727)) (node (lf 1062946280693907620) (lf 8560117987306438590472) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 64327135043605) (lf 8560090984400371990570) (lf 64327135043605) (lf 64327135043605)) (lf 3178821)) (node (node (lf 26939175854093) (lf 918828890305691692) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 882806686598234124) (lf 64325255864371) (lf 64325255864371)) (node (lf 7047258181) (lf 8707800059272789360708) (lf 7047258181) (lf 7047258181)) (lf 107212048171024)) (node (node (lf 88520954912905) (lf 918834385984782390) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658630518499585720364) (lf 8560226080294565445652) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 1974385) (lf 79168729841680)) (node (node (lf 26940786663461) (lf 1080977168588996686) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214667) (lf 6567806592340562624548) (lf 5302214667) (lf 5302214667)) (lf 3178765) (lf 774702705234247704))) (node (node (node (lf 110510650499205) (lf 100063880069160) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328842871013457934) (lf 87970459795468) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 974919) (lf 8560118009296671146032) (lf 974919) (lf 974919)) (lf 3539279)) (node (node (lf 97317584773257) (lf 900815587818078254) (lf 97317584773257) (lf 97317584773257)) (node (lf 64324987297813) (lf 792721504877281294) (lf 64324987297813) (lf 64324987297813)) (lf 16443547813) (lf 107214061666350)) (node (node (lf 3959644179) (lf 1080973869248479290) (lf 3959644179) (lf 3959644179)) (node (lf 46734412161093) (lf 801732003874881574) (lf 46734412161093) (lf 46734412161093)) (lf 132507057856689) (lf 927820693310439440)) (node (node (lf 31339370061833) (lf 6567707497755597504520) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465358) (lf 7674647265562168016932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3408159) (lf 900803493190172696)))) (node (node (node (node (lf 1138821) (lf 783713200876404766) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 8707601867903835865096) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395977) (lf 6494019617145101828134) (lf 53331750395977) (lf 53331750395977)) (lf 3440943)) (node (node (lf 25840603766799) (lf 116554675683368) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695688721) (lf 936838887815544844) (lf 62125695688721) (lf 62125695688721)) (node (lf 761931) (lf 828760195353477170) (lf 761931) (lf 761931)) (lf 3342691)) (node (node (lf 14295441557) (lf 109955995140148) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558581) (lf 801728704534691860) (lf 35737953558581) (lf 35737953558581)) (lf 132506789388489) (lf 109964250021960)) (node (node (lf 88521290481808) (lf 1080976068271767616) (lf 88521290481808) (lf 88521290481808)) (node (lf 15503777927) (lf 936846589766008882) (lf 15503777927) (lf 15503777927)) (lf 16443580633) (lf 8855337954478412857360))) (node (node (node (lf 2483200005) (lf 900806793335734302) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723149) (lf 6789194527430081380360) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178579145) (lf 9002839861568947552294) (lf 132505178579145) (lf 132505178579145)) (lf 3391803)) (node (node (lf 113811198697611) (lf 94564442914860) (lf 113811198697611) (lf 113811198697611)) (node (lf 131953275027600) (lf 801737494051029004) (lf 131953275027600) (lf 131953275027600)) (node (lf 942181) (lf 936849884945449016) (lf 942181) (lf 942181)) (lf 3309941)) (node (node (lf 6715326495144419672198) (lf 131948912312372) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414163272303001626) (lf 7674638249566820237332) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 130307497500845) (lf 7822104113566684741648)) (node (node (lf 30239724216359) (lf 1080973869248675912) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 1098992669026058320) (lf 128106595131529) (lf 128106595131529)) (lf 8389533761) (lf 783709901133512728))) (node (node (node (lf 13355835527) (lf 95661806960680) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 8560136001704948105224) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 9002839863767970807850) (lf 134704738771141) (lf 134704738771141)) (lf 3342661)) (node (node (lf 44533509398543) (lf 954857687324721196) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 1098979471933243404) (lf 29140480991253) (lf 29140480991253)) (node (lf 7315693605) (lf 9003056057440805912656) (lf 7315693605) (lf 7315693605)) (lf 107212585041944)) (node (node (lf 119309428007061) (lf 1080963973644025910) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499295) (lf 765702107344224292) (lf 1499295) (lf 1499295)) (lf 7584211049) (lf 954842291477217296)) (node (node (lf 31339370061863) (lf 131949717749856) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162573) (lf 8707628904894762926116) (lf 59928820162573) (lf 59928820162573)) (lf 3375377) (lf 783709904489005080))) (node (node (node (lf 7379382255801213173892) (lf 8321974312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318524510351) (lf 738671705165299724) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777815) (lf 7231970450385677025328) (lf 1777815) (lf 1777815)) (lf 3490133)) (node (node (lf 792721505079378056) (lf 1080959575597252654) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 93091568025198314593222676) (lf 1044923084010487822) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7047274535) (lf 13087244340)) (node (node (lf 12617777300) (lf 113256140750906) (lf 12617777300) (lf 12617777300)) (node (lf 117111478853765) (lf 936839992696242214) (lf 117111478853765) (lf 117111478853765)) (lf 132506990739632) (lf 819734303461523472)) (node (node (lf 1400875) (lf 738678308946083848) (lf 1400875) (lf 1400875)) (node (lf 13960339654) (lf 7674674287159932289060) (lf 13960339654) (lf 13960339654)) (lf 3522847) (lf 83571205734424)))) (node (node (node (node (lf 1204359) (lf 86867861471262) (lf 1204359) (lf 1204359)) (node (lf 33538124898317) (lf 6494001586253917896712) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750395921) (lf 6789194543922755797030) (lf 53331750395921) (lf 53331750395921)) (lf 3244337)) (node (node (lf 43433863667727) (lf 131949717749800) (lf 43433863667727) (lf 43433863667727)) (node (lf 62126769446953) (lf 792724797103849484) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510321749) (lf 8560172053591711318066) (lf 6510321749) (lf 6510321749)) (lf 3342697)) (node (node (lf 2080579607) (lf 6442975284) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558553) (lf 1098966279941685268) (lf 35737953558553) (lf 35737953558553)) (lf 7449976939) (lf 113262784905294)) (node (node (lf 1351717) (lf 113258019799104) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 936849888300892216) (lf 57729259970569) (lf 57729259970569)) (lf 16376463576) (lf 8855355968876922372112))) (node (node (node (lf 13221568645) (lf 8855355976573503766558) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 6789203534629336137736) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080978823360118984) (lf 8560226090190170095654) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3244349)) (node (node (lf 113811198828687) (lf 927836086473326636) (lf 113811198828687) (lf 113811198828687)) (node (lf 12215279762) (lf 936845484885409804) (lf 12215279762) (lf 12215279762)) (node (lf 106994141370981130044981282) (lf 9003056044246666379320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 10330573028832560988180) (lf 100062001053750) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738222026797) (lf 7674647256766074994708) (lf 35738222026797) (lf 35738222026797)) (lf 130307430383788) (lf 711647910256951312)) (node (node (lf 88859811120685952352403462) (lf 8855365009061525962828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262142083443769540) (lf 6567788577942053109796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 3187075) (lf 918817891967893528))) (node (node (node (lf 13745036271623) (lf 4295393320) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941189316623) (lf 7674728314962298044424) (lf 26941189316623) (lf 26941189316623)) (node (lf 118761551593620) (lf 846770195816480810) (lf 118761551593620) (lf 118761551593620)) (lf 3539273)) (node (node (lf 44533509398537) (lf 95661807009838) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538930286613) (lf 1062952873400696844) (lf 33538930286613) (lf 33538930286613)) (lf 15906709733) (lf 107212987924510)) (node (node (lf 119309428007049) (lf 112155286831162) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575929) (lf 846766900637040676) (lf 4362575929) (lf 4362575929)) (lf 7584194665) (lf 774698307187736592)) (node (node (lf 57728185999399) (lf 828737101985054728) (lf 57728185999399) (lf 57728185999399)) (node (lf 13960323268) (lf 6936768495413189017636) (lf 13960323268) (lf 13960323268)) (lf 3293461) (lf 83571205636120))) (node (node (node (lf 900803498022609028) (lf 116553870213160) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11745452199) (lf 96767761055756) (lf 11745452199) (lf 11745452199)) (node (lf 6510288981) (lf 846773494351364144) (lf 6510288981) (lf 6510288981)) (lf 3473755)) (node (node (lf 936845490254913672) (lf 927837189072076846) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 11437512781245968695318) (lf 6936714440123032567822) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 15638257831) (lf 13086752826)) (node (node (lf 10551960965571011592206) (lf 116556554731578) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 1098969579281874982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1085497268139327664) (lf 79171280125968)) (node (node (lf 90067113590792198824411146) (lf 846764700003172360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893157006) (lf 7674692301558441803812) (lf 13893157006) (lf 13893157006)) (lf 3309861) (lf 8855355973274968883224)))) (node (node (node (node (lf 1597587) (lf 86867861520414) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 7674593206973476683784) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 8560081975002093977638) (lf 62127843385361) (lf 62127843385361)) (lf 3424565)) (node (node (lf 87420906365063) (lf 94562295382060) (lf 87420906365063) (lf 87420906365063)) (node (lf 91882494582086001678942224) (lf 1044926379994693644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8389369941) (lf 1044932977467654194) (lf 8389369941) (lf 8389369941)) (lf 3309933)) (node (node (lf 10671562903) (lf 109959484866612) (lf 10671562903) (lf 10671562903)) (node (lf 31339638497305) (lf 6789140490831622602772) (lf 31339638497305) (lf 31339638497305)) (lf 68727060930637) (lf 131948912312387)) (node (node (lf 88255274414894044227608610) (lf 131948912312384) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99135754527527676485877768) (lf 1044938478381236284) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15571026104) (lf 954842292282884112))) (node (node (node (lf 2617319431) (lf 927828392979054622) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 9002812823478508863496) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080978823360086160) (lf 6936768498711723900970) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3440961)) (node (node (lf 7600842271574581174410) (lf 94566322012204) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12215279762) (lf 828760191729549324) (lf 12215279762) (lf 12215279762)) (node (lf 15436906690) (lf 8707800054874742849596) (lf 15436906690) (lf 15436906690)) (lf 3506557)) (node (node (lf 101715094462613) (lf 100062001102902) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570860077) (lf 8560117993903508357140) (lf 68723570860077) (lf 68723570860077)) (lf 110620845065368920025317422) (lf 8855148803294062952464)) (node (node (lf 126456052433063) (lf 112158508318796) (lf 126456052433063) (lf 126456052433063)) (node (lf 8560262142083443769480) (lf 8560036937906308562980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3326211) (lf 83571205537816))) (node (node (node (lf 40134926016521) (lf 131948911951912) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810471) (lf 9002947931467330224136) (lf 61026049810471) (lf 61026049810471)) (node (lf 974937) (lf 7674647272159237783600) (lf 974937) (lf 974937)) (lf 3408207)) (node (node (lf 97316511015049) (lf 819750793988456494) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864341) (lf 6789068429939049660430) (lf 64325255864341) (lf 64325255864341)) (lf 16443613413) (lf 107213927219244)) (node (node (lf 7969822186296669536392) (lf 131948912050234) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 90170691797028) (lf 565315) (lf 565315)) (lf 7584161873) (lf 783705506442493968)) (node (node (lf 57727649128485) (lf 6493893499862860808200) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 9002803831672416895012) (lf 1695823) (lf 1695823)) (lf 3473689) (lf 83567179153432))) (node (node (node (lf 11476787339) (lf 918844280247222312) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 114359947362316) (lf 1450033) (lf 1450033)) (node (lf 6510288921) (lf 8707908134668730171440) (lf 6510288921) (lf 6510288921)) (lf 3440993)) (node (node (lf 12013707411) (lf 95665833902126) (lf 12013707411) (lf 12013707411)) (node (lf 12416639143) (lf 7674638246268285353998) (lf 12416639143) (lf 12416639143)) (lf 13282160193960349040712) (lf 112163272884288)) (node (node (lf 10805829783) (lf 918844280247222336) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 93469226680362) (lf 1630279) (lf 1630279)) (lf 68727329169461) (lf 927820693310537744)) (node (node (lf 11678351531) (lf 1098966279136378888) (lf 11678351531) (lf 11678351531)) (node (lf 62127843434573) (lf 9002857874867945439268) (lf 62127843434573) (lf 62127843434573)) (lf 3227943) (lf 83571205996568))))) (node (node (node (node (node (lf 90119) (lf 774706001621647390) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 6936714436824497684488) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 8707908128071660404772) (lf 62128917192783) (lf 62128917192783)) (lf 3326251)) (node (node (lf 9887797121270128132100) (lf 112156629106728) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695688745) (lf 801730896981164044) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777865) (lf 7674674294856513683506) (lf 1777865) (lf 1777865)) (lf 3162467)) (node (node (lf 10268876947) (lf 4295442484) (lf 10268876947) (lf 10268876947)) (node (lf 12282290327) (lf 846754802653691918) (lf 12282290327) (lf 12282290327)) (lf 132506789404873) (lf 13087244352)) (node (node (lf 10805829777) (lf 927853678659469376) (lf 10805829777) (lf 10805829777)) (node (lf 13490512007) (lf 96767761563696) (lf 13490512007) (lf 13490512007)) (lf 16443539668) (lf 7527172381168909221904))) (node (node (node (lf 4630585349) (lf 86867861569566) (lf 4630585349) (lf 4630585349)) (node (lf 33538124849165) (lf 6936741458422261956616) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595529) (lf 6936804525309719674918) (lf 132505178595529) (lf 132505178595529)) (lf 3424567)) (node (node (lf 113811198713999) (lf 819749696624312364) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318457409680) (lf 882798990016725004) (lf 97318457409680) (lf 97318457409680)) (node (lf 12986944728738600517712) (lf 846777892397875256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3482023)) (node (node (lf 10671546503) (lf 113258019799092) (lf 10671546503) (lf 10671546503)) (node (lf 33539064487979) (lf 6789167512429386874900) (lf 33539064487979) (lf 33539064487979)) (lf 132507057823949) (lf 6420151563962208682000)) (node (node (lf 125355869642884) (lf 8855355999663247949896) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595147913) (lf 1044949473497514064) (lf 128106595147913) (lf 128106595147913)) (lf 68727329366077) (lf 711652308303462424))) (node (node (node (lf 13355786375) (lf 94564442800168) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877965025450) (lf 8707691939896383438856) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 102762974726248130400632900) (lf 9002812842170206535722) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227973)) (node (node (lf 44531361898509) (lf 927836087681400876) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661834789) (lf 936849882931986444) (lf 33538661834789) (lf 33538661834789)) (node (lf 7047258149) (lf 936856482015215684) (lf 7047258149) (lf 7047258149)) (lf 1080971122617221136)) (node (node (lf 101715631349909) (lf 927841585239539766) (lf 101715631349909) (lf 101715631349909)) (node (lf 11658900736126696718380) (lf 9002947938064399990804) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 62129856946281) (lf 79169132494864)) (node (node (lf 31338833174565) (lf 1080980466318442580) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 6789167521225479897124) (lf 1679437) (lf 1679437)) (lf 3244301) (lf 774702707113295896))) (node (node (node (lf 110511187370117) (lf 4295442472) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328842871013425166) (lf 792711602964119564) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 581655) (lf 8707691961886615994416) (lf 581655) (lf 581655)) (lf 3375445)) (node (node (lf 114909770817673) (lf 918829986595995694) (lf 114909770817673) (lf 114909770817673)) (node (lf 93089501971846011145191444) (lf 828750301896310798) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15369543845) (lf 13086752820)) (node (node (lf 12684894357) (lf 109959484866618) (lf 12684894357) (lf 12684894357)) (node (lf 97926681079912863791333380) (lf 828753601639153702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132507057660081) (lf 79171280076816)) (node (node (lf 57728186064937) (lf 6789068426640514777096) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929432590) (lf 8707664933691781955620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3440927) (lf 927825091357048856)))) (node (node (node (node (lf 1204357) (lf 783713203023888414) (lf 1204357) (lf 1204357)) (node (lf 33538124898341) (lf 738665113061720072) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418185) (lf 6936741474914936373286) (lf 62127843418185) (lf 62127843418185)) (lf 3506479)) (node (node (lf 43432789811215) (lf 116556554731560) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605737) (lf 1044925280483049484) (lf 35737416605737) (lf 35737416605737)) (node (lf 761883) (lf 9002839868166017318962) (lf 761883) (lf 761883)) (lf 3178857)) (node (node (lf 14295408773) (lf 112155286831156) (lf 14295408773) (lf 14295408773)) (node (lf 31339772813353) (lf 828750302298963988) (lf 31339772813353) (lf 31339772813353)) (lf 15638241481) (lf 112163273048140)) (node (node (lf 303139) (lf 112158508154944) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 1044932980823097394) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443580601) (lf 900799098633388048))) (node (node (node (lf 4630814725) (lf 8855337962174994251806) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 6936768480020026228744) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724066449) (lf 7674692302657953431590) (lf 114912724066449) (lf 114912724066449)) (lf 3440955)) (node (node (lf 96217938911367) (lf 94566321963052) (lf 96217938911367) (lf 96217938911367)) (node (lf 131953275011216) (lf 828759092217905164) (lf 131953275011216) (lf 131953275011216)) (node (lf 827427) (lf 9002947957855609290808) (lf 827427) (lf 827427)) (lf 3252619)) (node (node (lf 1253401) (lf 8322285620) (lf 1253401) (lf 1253401)) (node (lf 1414163272302936090) (lf 8560081965106489327636) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 131957302001868) (lf 684626314640162832)) (node (node (lf 30239724199943) (lf 109959485063240) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668971721) (lf 1062977066146562152) (lf 128107668971721) (lf 128107668971721)) (lf 8389402689) (lf 819738698689347608))) (node (node (node (lf 11208417415) (lf 900815587817930792) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 8707709954294892953608) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771093) (lf 7674692304856976687146) (lf 134704738771093) (lf 134704738771093)) (lf 3408201)) (node (node (lf 26939175837705) (lf 1080958476085887020) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 882808885621522444) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852564549) (lf 1062963868651585616) (lf 7852564549) (lf 7852564549)) (lf 107212585271320)) (node (node (lf 101715631349897) (lf 100063880413238) (lf 101715631349897) (lf 101715631349897)) (node (lf 1433759) (lf 792723705108496420) (lf 1433759) (lf 1433759)) (lf 62129856913457) (lf 79171279978512)) (node (node (lf 26940786663433) (lf 639585914816921608) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 9002776810074652622884) (lf 59928551661581) (lf 59928551661581)) (lf 3457297) (lf 783709906368053272))) (node (node (node (lf 900799099506311300) (lf 109955995140136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 828743699054886924) (lf 11879702695) (lf 11879702695)) (node (lf 1630359) (lf 7674692308155511570480) (lf 1630359) (lf 1630359)) (lf 3539285)) (node (node (lf 936836693155233928) (lf 95665833639982) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1499191) (lf 1062937482520002574) (lf 1499191) (lf 1499191)) (lf 7449927719) (lf 107214598045750)) (node (node (lf 1540256) (lf 1080977167783411770) (lf 1540256) (lf 1540256)) (node (lf 125908377247941) (lf 1044926383753330726) (lf 125908377247941) (lf 125908377247941)) (lf 1085497268139327664) (lf 819734305340571664)) (node (node (lf 32438747504683) (lf 792721504474628104) (lf 32438747504683) (lf 32438747504683)) (node (lf 114363102445710) (lf 8560118002699601379364) (lf 114363102445710) (lf 114363102445710)) (lf 3178789) (lf 7822320290746845429784)))) (node (node (node (node (lf 1597575) (lf 86869740519454) (lf 1597575) (lf 1597575)) (node (lf 59927477723179) (lf 6567788562548890320904) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843418129) (lf 6936768496512700645414) (lf 62127843418129) (lf 62127843418129)) (lf 3227955)) (node (node (lf 87420906365067) (lf 783720899605282860) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695639569) (lf 801731996492808204) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510321741) (lf 8707800049377184710706) (lf 6510321741) (lf 6510321741)) (lf 3178861)) (node (node (lf 3691192343) (lf 131948912050228) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 6272631656766815633428) (lf 31339772715033) (lf 31339772715033)) (lf 7315742763) (lf 116561319559252)) (node (node (lf 55528894308389) (lf 116554675683392) (lf 55528894308389) (lf 55528894308389)) (node (lf 99135754527527676485877828) (lf 1044936279357980728) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16376463544) (lf 927820694518611984))) (node (node (node (lf 11074183301) (lf 918821193724297246) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 6936777487219280986120) (lf 130303739125925) (lf 130303739125925)) (node (lf 941365585509941392) (lf 1044926380397887526) (lf 941365585509941392) (lf 941365585509941392)) (lf 3350935)) (node (node (lf 6420178585566483398790) (lf 954857684640202796) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1491123) (lf 1044931877552914444) (lf 1491123) (lf 1491123)) (node (lf 1892581) (lf 7674728343549600366652) (lf 1892581) (lf 1892581)) (lf 3375485)) (node (node (lf 10330573028832560988168) (lf 100063880101942) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723839311931) (lf 8707664924895688933396) (lf 68723839311931) (lf 68723839311931)) (lf 62129856700463) (lf 7379409277394614468624)) (node (node (lf 127005875364007) (lf 954875277631717452) (lf 127005875364007) (lf 127005875364007)) (node (lf 7969930299079227113608) (lf 6789149506826970382372) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3219847) (lf 927825091356852248))) (node (node (node (lf 13745036271621) (lf 112155286732840) (lf 13745036271621) (lf 13745036271621)) (node (lf 61026184060967) (lf 8560226073697495678984) (lf 61026184060967) (lf 61026184060967)) (node (lf 134154915848340) (lf 1044928579421143082) (lf 134154915848340) (lf 134154915848340)) (lf 3375437)) (node (node (lf 10035389073414974177288) (lf 918829986595897390) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524332597) (lf 103361475477516) (lf 64325524332597) (lf 64325524332597)) (lf 16443580645) (lf 13086752808)) (node (node (lf 6789122479188201341064) (lf 113254932676666) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362575921) (lf 936838893184614436) (lf 4362575921) (lf 4362575921)) (lf 62129722695729) (lf 774698309066784784)) (node (node (lf 57727112241161) (lf 846751500762972168) (lf 57727112241161) (lf 57727112241161)) (node (lf 15839396045) (lf 7674638258362913259556) (lf 15839396045) (lf 15839396045)) (lf 3375385) (lf 819738699360550936))) (node (node (node (lf 1138699) (lf 6442975272) (lf 1138699) (lf 1138699)) (node (lf 11745452175) (lf 97867272699916) (lf 11745452175) (lf 11745452175)) (node (lf 5973385289) (lf 9002857881465015205936) (lf 5973385289) (lf 5973385289)) (lf 3318163)) (node (node (lf 3422724115) (lf 954858784957300782) (lf 3422724115) (lf 3422724115)) (node (lf 11437512781245968597014) (lf 6936723447322287325198) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 15503777959) (lf 13087014970)) (node (node (lf 1288081172555055126) (lf 131948912312378) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 8412634141899923931268) (lf 801734202898137130) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852679219) (lf 79173159174160)) (node (node (lf 90068884478223274941366282) (lf 882793497022201864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 8560136017098110894116) (lf 1712209) (lf 1712209)) (lf 3326245) (lf 927825092565123096)))) (node (node (node (node (lf 873778601320824964) (lf 86869740568606) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 59926672416805) (lf 8560036922513145774088) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192721) (lf 6789203551122010554406) (lf 62128917192721) (lf 62128917192721)) (lf 3506485)) (node (node (lf 96216999387271) (lf 918828887084269612) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524526737) (lf 792726996127137804) (lf 97318524526737) (lf 97318524526737)) (node (lf 8389369933) (lf 9003056040948131495986) (lf 8389369933) (lf 8389369933)) (lf 3211631)) (node (node (lf 10268893319) (lf 112156629106740) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 7674584206371291693076) (lf 35737953443865) (lf 35737953443865)) (lf 68726792233005) (lf 131954482479200)) (node (node (lf 88255274378863047984037892) (lf 8322285632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485861384) (lf 1062952876890751036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8389566573) (lf 954842294161932304))) (node (node (node (lf 2617368583) (lf 1080950779504492574) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 6936804508817045258248) (lf 130304812916909) (lf 130304812916909)) (node (lf 1080978823225868432) (lf 8560081977201117233194) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3506497)) (node (node (lf 7600842271574581174406) (lf 900814489917128748) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538930286643) (lf 936846584397053964) (lf 33538930286643) (lf 33538930286643)) (node (lf 1876069) (lf 936852083968704572) (lf 1876069) (lf 1876069)) (lf 3539325)) (node (node (lf 88520954929289) (lf 1080963973643763766) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221977645) (lf 8707691946493453205524) (lf 35738221977645) (lf 35738221977645)) (lf 13503521126143666798638) (lf 711647914283483152)) (node (node (lf 126455515504774) (lf 1080976069077368908) (lf 126455515504774) (lf 126455515504774)) (node (lf 8560262142083443753096) (lf 8707610890496253411364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 3350935) (lf 6715389545532692463640))) (node (node (node (lf 40134926082057) (lf 8321925160) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049810447) (lf 1044909887723470856) (lf 61026049810447) (lf 61026049810447)) (node (lf 729111) (lf 8560090987698906873904) (lf 729111) (lf 729111)) (lf 3440975)) (node (node (lf 97317584773263) (lf 95661807058990) (lf 97317584773263) (lf 97317584773263)) (node (lf 33538661720085) (lf 738678309348737038) (lf 33538661720085) (lf 33538661720085)) (lf 15906676933) (lf 107213927448620)) (node (node (lf 7969822190145161576584) (lf 8322023482) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1614019) (lf 1098968479770247204) (lf 1614019) (lf 1614019)) (lf 7584161841) (lf 783705508321542160)) (node (node (lf 31338833158153) (lf 6936615357632695353352) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806735) (lf 6789203550022498926628) (lf 61028331806735) (lf 61028331806735)) (lf 3490073) (lf 900803493190123544))) (node (node (node (lf 11409670283) (lf 927851479636181032) (lf 11409670283) (lf 11409670283)) (node (lf 35737416622125) (lf 129753110380556) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973286937) (lf 1044931877956026416) (lf 5973286937) (lf 5973286937)) (lf 3473761)) (node (node (lf 97866602414227) (lf 1080959576402952238) (lf 97866602414227) (lf 97866602414227)) (node (lf 12416639127) (lf 6789203537927871021070) (lf 12416639127) (lf 12416639127)) (lf 13282160193960349040680) (lf 113262784528448)) (node (node (lf 10805829775) (lf 927851479636181056) (lf 10805829775) (lf 10805829775)) (node (lf 5302198343) (lf 1098971778305130538) (lf 5302198343) (lf 5302198343)) (lf 13724936101522781798452) (lf 954842291477413904)) (node (node (lf 95669055742090) (lf 6125057697579801018376) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535523155985) (lf 7674728330355460833316) (lf 44535523155985) (lf 44535523155985)) (lf 3326247) (lf 1080947481775046680))))))
set_option maxRecDepth 524288 in
private def p19807 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13dc23842b98042282416682cf13d2297415ac03919cd07d63578692800f064c2fc86010366001c0fb41b58a32296a0d8c5b300110416126803f020a06ca0d3c191049a06cc01f827713c104162778a5a8043008410281f480430d5c52582b514ba069c0da800f004200ec52a803713d2168422284cf148606c4257810501ee0ae2257c577057328e417c82b886a704dc11bc5c30bc104162c081050baa1ab20fcc4e1035106d60da81a909b6138452b8575056a29741ab8a4b14b2169c0da8a310aae06c449841a786ae292c15a8a5d036a28c41a989d90992160c25584af099e29540d38237145207e403c81f70c0216d43198a4b14ba06c42d083468b070d5c52582b514ba168426484e1035206d4518835714960d4c15a8a5d036200ec01b8a5513d211141a386350b721aa42c1476380a211c2264c7f5036a28c41ab8a4b06a60ad452e8a590ec627640d88a55099227a4355c03703511a8e35186aa89930f3c015835d0b4e1324222834706d233c431a476394b206c40da8a3109b6295c2ab81e70aea21721abc2b514ba06c40da8a310fea2954267835709b6138452b8a590aae27641ed83cf113e08d451481f905f7145c0c98079079e0bea1abc2b514ba1fd452a84cf06ba06940d482350482008401b8a2903f2276452c89e9032601e428b83cf088a07dc1b486010d66191215ac2b5068a276411b8a59036206d451883570fea29541ed83cf04ee278407880c50ec50d5e1ab82b5068a08dc4ec8a5903621fd452a83db079e235a34ec6b50c2517260dd85bb8026080a1abc2b5068a139411b81a913b229640d881b5146200ec52a83db079e215c141890e868b13940d242b589ca069451482b514b2145c0da854b03f2064c3fa89d914aa01e41e784cb05f733b40fb42b5945213941208a4b056a0c9c51c82bb001e06a215ac9d90482292c5148193036206d451881f906ae0d120fcca29036a28c41298a5a83630bec0d881f5040a07e40d4800f056a29742dd82bb046e090451c8a29064e292a15ac1f9035200dc4f489d90042003c0fa82050fea295417d81b505a20b8c51c8a4b056a08d41208d0f145229642e48079079e09b613681f683f327640fa820509c207e451481b51462136c52b8a590aae172425f87f514aa00ac03c83cf19fe148a0fac1b5146206942708a5903ea1a72323c6b30bf10bee0c98a2905f607e42dbc4e1046e069217dc1931452081468581a283f316ec34e864714b906c60da8a31036208140d284e114b207d611289d8836306d451881f909c206940d48241046e003c0088037149628a44f482e305aa0b2452e8a4314720ae41778d0f05f607d450e86030b6e17ec0d881d11187163c52b41f98fea295452c85bb14ba172434e8647145207e40d4802113b201e41e78cfa83f316ec52e869d0c8e28a42e48a5909921fd452a81b51462136c52b855713b201e41e78ced03f11fd601d8d008d3b29640da8a31034e069452a84db14ae27641ed83cf118517262e48a588c8f08d452582cb05c633ba2ddca59036a13940d281a9001e008401d803713b229541ed89e90a9616ec2e4c51514b516ee52c84cb079e0d740da85230d361a742dc85bb0c8e17241b48103010e01e4514823514960b541648a4314720ae42c783230aea1fd2688c3c7010d1a362dc85fc8b7f12d42df868c83eb06d40fa8a309a1f0c0c4f146118bf21acc3084d0d80320aea685c00d040107d64ec8079041607d20d8c1b109d212f2684c5fb1a0f1ad43014d0584d207f21a2c079042a0d140fa81ff0c6517160ff85c489cf0d7c01d84e706ed340e1af803b09ce0de22eac5bb0ba9149626d81a483ff1acc30041b5836a08f411d822f14b2292c4ec8a2903fe149452a8d0189ce06a21bdc35f07ae0dea67fc0870d3a33f633b85c899f707e4136c26d0c0133e62e38cf18d5e191a292c9d9005608f452c83cf09960d7411d8a4b045e28a40ff80790a2e064c10281a909ca29742d385250d2e1a6c2da85b90c02191c0fc8369064e1114677ca390d0f03f44f4426d8b6a33ba0ffc0790a2e064c102800f004200ec52a83cf010e17142da860103f20c9c15d8a38836b069c52a81a3034a00dc4f489d90042003c006835d097e136c27084e514ae296452e83cf088a0da432286470b6a16e42fc86870b8e06d451480790432021a0dac1ff049a09b41348a5b13c2287428a84eb007e064425a81b50aee0bbc67841a78076139c0d34cf78d3633d635785f299e7012c0df40fd81fa0aea461c4fb04fa230a678c2b5147133be2e280869187296c2a78573118533b629186010d661a5a674c193007e096c0d940bf8d82178a05ec0bd002602fa508cced19d2284420783f90f3133b66768a110f1a0ff43c44ced99da269c1ff89aa99db105c20589a299d7292c1aa8a4299d310742088405136928463c8879508061e1a4f5c07d0405278e50e8a31049e28a204ec09d03050efe0e881c514150eae1d589eb059a28421d5c2d1059e278a1d1c3ab074611c21dcc3bf08d60ee2673c35f08a2138c1bd4ce58912057a331c67b0a071aec33445018a0612a428045c18b82198a671c38307e5338609b8cdf8bc61b042eb41618646122c0af415782c211b40ab4cdd8a2e148266dc30d05620bd266cc2b106660baa2a5ca5b14b2152c5184cd781fa0ae266ac18f033d) (ReplayFast.packedGroup 6 0x198635386608d2f016c09b468987060fb2343c4f50a251a0623381328c9f016c099463588f6106c25345ed8c8617b2313c6b10c4d18ce33e85f98d62176a2f9c4a102c6129c33c86c1022a17ca2f1c5f90bc518a623e84a102c617ec0bb461784be31d2302c37d08e1180e21283d48c03046426445fd8d061a022fdccdf026901d608a84c880e701cc00580748643142c19045f98d8219e22f9c5e302ed0ae624582b8813b049c04e4097812e060a2eac31b0ba912a623c84410951178634085df8d0618fa2eac44108f2045408181350bae176436086bb0bc619a40bb848f0895170e24385110b3916e6086816c8b6b0c942ce45b38a2215ca2abc163094a0464158832d0c5a1aec2f281768a97042c083801e8a2f1aec35c42b38566211a264c4a502c605da257c2b105d512b633486bb0c9d12ae158832c8953112c09a83278cd21aec2ec415b823a056a190c50509790ae6090815a856721142d7884885371a0c2f5426d8bc61b0431c41b5890616620cfc47d094d00be017819e833b120422a419b86d611520ccc4f7095d041623884f70c6903de34185de800f17f435786a10a7500160108a09000e28a442e8004800f001c0108a0904d609d451881c51439001600380211412063c00286af0c0a06d451881c5143a09e43434005800e041451c8021141217cc34480f7033209bc50e8a5b038e072c28c84ef1486295c264818f059e15dc00281a0833303dc2f980070042282451881d903ba290c52b810514720084504818f0b1e297416785b881ef185c003810514720084504818f095a133426884c7032e296452e8a57033227a407b82b3064e292c2ab823f069106660108a0909a229742698a55000e0664255824d031e00e467383c713b201e41364007820a28e40108a09031e001c50e826f04ea09e45188a2914b6278410386770c0a1abc2f9819b059e0b0452e8a430bc20084504818f0ba9001e003829b1495001e0ce8a29020a28e40108a09058e083c003429b820a28e40108a09034e001c166889e800f0674514819b0bde1acc00341a7840a0d22002c005096906760108a0904d628c452d84ef034e17e435986970bde16cc52d810514720084504818f03360b1c525819d14b2152c26685150a46067c1e3802f0571067611c8348820b0084504818f1186290c0ce8a3103b20c8428b84a90bde1acc2fc85b5143a0a6c2e18a2904ee04144f045c38b6a28741908517095217bc35988c314860084504819d14620764003c00714b50a6e4618a43004228240ce8a3103b216d414d89e30642212a14dc29b13d6278214dc5b5143a230c521819d146209544ec8359053516d61908517095217bc3598601004228240c783030b8618cc02582030b69170e1908517095217bc3598601004228240c7827504f216d63438a288097012c0dd4517833a16d4518429b8642230c52180211412067451881d9043a0314254829b0d3a17c2254c8c314860084504819d146207640cd419d8a2e292c42b84a9118633ac0ce88448a2f06741a441b5836a0084504818f049a09cc0fb807b13c112a64618a43004228240e38602889b121c23843219186290c01084a91411067619082311452276403c8205004228240c7823f14b2145c01484cd1186290c2e18a5703c2067c2f786b30c0207dc12685f30d5e1a6c0ce85fb14aa1ab431488c30b3e297427180fd0b0e11340ae45fb8042282401484cd031e230c52181e1033e17cc35785c711b9170e19082311452276403c8021141200a411f8a590a2e13340ce82051186290c0c785fb143a071c0cf85ef0be61acc35786010b8e07dc12686290b86295446ec3cf010d170e68885c28c53047418283508b8713641af83a306e60ddc242803902b9001e28c80068643081452588c31486008450482d30b8628740e3819b0be21ad4314819d025e008450482d306aa0c822e1c30304de170c00a82bc8d0f296c4f086778a32097c03d81f6868f09c427a8cf2833b067450e834704e2012c2e1c30303750d1e1a38a2913c2170c12f8a5a8b870d1c514807b040a230c52180211412063c2e18a4b05a619dc0cd85ef0d6618040da81f683370084504818f033519de4618a43004228240ce8603943a078452b85fb89ea33ba2e1c19d143a0d1c51482051186290c0108a09031e08fc52c89d904de0c0c2668517005207dc30286af0be606840cf8319061e23720cec347145208144618a43004228240e389f913c20674254c2d90d0d067601f825b031e170c0d984a90962067433b8cfa8b87063c2fc85fb0d661ad42f78603033a12ac67d419b8b86066a4fcc9f901be33fe0bf818c99f701ec12d81f6800f0974277800699df09bc18181bc868f27641188a4b040a08cc52c85a3068d18d602881be868f0084504818f099a00a44618a4314960b4c0d085f30d5e18d4675834686d30d741e783688cef07fc2f7464b8cee192a676c4d50a5d337632385ee91af072c50e48c385f20ada44fc9e902ce27e22dcc5b90341217610889d890af0084504822713b11ab62aa8cdc8d530e1c00f469380f2021a319c0190579178626388c28bab16e40cf45c3804228242dcc02913b116d60108a090b6708744ec45a7827a0c922c1c48108e1155e51881d90aad160626b85128aaf163c52144c98b1e297215cc2b914a912be02881c086af)) (q (ReplayFast.packedGroup 6 0x276c0678ae4833b0db4087819c916b178c34c48b1890e14441da48a5822e15f445245bf88ee196202ac0b507e900262df8055001122ae67583e6914b0c44254489d8206201e18881348ea7108c1f846db80ba036a34cc495094d1a2e046817a8c97058c0bc44b5896a192c1b3466989be0dda321c38f08e116e63458174873702fc0bc437389c60dca098c64302620e6c1a485b88c8704c41cd848511721b6c45e8a5b0646053c0a08147113a229423882b30316115422b875309c612f44558349056e0e1419d82b11162017451b439b873622f2256c3c10ba50e6e1cd81010d3222e445b849508ea12b4225866f0c4204c436d889d091622ac190833b0ca21674452830b095d0e6e34c8669116222e445b88bd095a0e6c1a4816c87c30dfc1f0439b8262125423a81850316201c3a9841b094219e433d867d017e196c28189e9088e288c3a9813109161b6c159805d1a3629643a982b300ba04c40a783230b1e229408c8643116a108c672839a9a37122c2cc8595028213ec302839c8143028400f4d1986f2137c1eb4d17815202bc00f464386fe190a68ac5e3094d344e08e8097013a152a687c36519892e9e20a84a68cd304c445c86990cd22e9c0a585c2974f22e434c8d0f0cd12db65d38b6d03962d5a687c16b0262053c2e148b39166112a685c4491167140c33d84a68d17119c1f14669916e22f4334834902dd19a6098849508ea06140c588070ea6342c4598415094e19ec28186790cb604c424485110cd2109c45a889d011e15f4345844706c60eea685c13103161d4c244842d1a16102445a83830a220ef2685c42d092a11d425386698262122428883b906c619a208dc11f023534061c1843a8d0302c40c1432782060c9c67d444593d20e621cfc39f073a11143404cfb893a040c2be844a8c87023c3214ceb8cc217a2672c27d0ae5337e08b8311026d1a2e1be83830d1533661bf83e28d17283c45a4375806a0dd2095c12b0d152d0e66f81748cb30d9422483d10cb219aa1cbc49b06ca0e5c22441238246007a518c4e306ed283e1e083e2941312441f149e1898e335245dc12301fd0c9e193813287c30f041f047c180720dda360c51b0ad91aee26c83728d331a6445c46b587060ed2359c31719d51ac603886a7806200d422a46a58256011e023847086df0dbc2294699941e22f234ac4dd0b291a2e092801e8ceb0f441f0865b0cad0dee01c837a8c87128c68045f388fa17ca2eac4a50ba90bee10c82fa8c6b0c3466c44d3884e1a22250c4a10c6900be269802e877f064467d436989960da20fbc1cf077d05e62528178836706440d94193832607da1b3c35d06cd06860c781a087c7128c1f1444b8882112a223c441088d05d6252817482f712940bd43e989460fa21f3c4a307cd0f8625183e087cb128c1f246218c8618822f8c6b50be119ce35a86988cb31a9c32c45cf8d4e173a30ec6b10c3916f635d85bc81f31aec07c461b8d76186a2e9c6c10ba518ae360862a8c131b0430446378c6e1a92338c6370d29193631b864c83631acc0d844b58d1612d2249c6750925174e33884928b7b19cc24940f98ba603e2004c5bd001119de08c8177894a05da329c47d094f128425346518916278215cc323057117760c9867686e70d7c1b9437986be0de21bac35f06e90dde1af8376871f0d841c745db804228220b0c12102c1046e00f854b023605621cdca31000a0a9a0cfc4fb0b2d04e624385110b3504c65a187c105660e6c2ee88b902721f04159875300b2170c458841b0b8622c423e84a10ca6339c0cf84670cfa1ac432885db073a04c427d859d0906342c45b4653893222f209cc7c105661d4c02c88bb055e0a5c20f889d063a04e46318a2d090e0ec42ce439b91720acc1cd85dd863a22721cdcd0f1176170c458805f073622dc52d88bc8737170c458849508fa345409b8ce70bba10342008ce50d4e22cc45a846b06fa194c301859d06c613ec1cd4d0f8b5622f25a1c8b9117a16ac45d8b43117a126418587c105661b6c68a8d0f1162017c67383f7081a100467288b3116a0e241eb83d509be12f2687c7c11a2a1b6c6898d0f116d345608a8117100e0d344524d138a2216542c2832505fe12f4688c38508e1343e28885950af20c2c2548d0b82062272680c17509220f8a334c67b0d7619a422084470af216525a1c8bd0f820acc24184870b2222dc458805f113a15f408188ab06920cec5a18a53006201c4677c015022133ae08b8ce788fa128409b8633033d33961fb840107da22d2314c1150c513086288859494bb039c0394a5b89061b6c2d588bb14b30c842ce4a558c5a179251cc2b1184128a61d3847094470d944594a1d8cda1af2507c5ab117512b62be889c872f12b41cb49f9894a04540bb49e98d6219422f5c47f026d177e2f585df06b5278e2fc813093c30c8c2ce49d9850a06b45b144498882112246ec65b0b99227e2ce885d89e611c2341c115026919b6341866c8ba3190c2e847c394be283c0e58a228cb71b0432d4139856601cc516805900ba1f0a098c13908be04c242bc3210b29212e2fc863c9093117c22e82f6908f11b42cc484587f62db235cc42719c51abe08a84a880c701a4672406180c6018400f46ad82c60bd4312c32d0c4a18b635d862c8d3b11041b284468c471b04311469b858e2d4a320c6430c81) (ReplayFast.packedGroup 6 0x118c0ba4a5594aa0cba6dfc43101e9367e4b38d9f12d5346668c83d49b7b0a0c14788989b7723d4047875e9b730a2406d4db7886203ca6dac42507ad0f861fc83e09b670ccc4bc4db186d60ee26d7c36b07a936b6034842f1a4a08fc1eb4445888a19f21c3c19d070e361a6d5c3491b5314ac1eb439b873618e22bac4330ae9283e1fd8a0e9b4f0f046d04da5852622426c4c08f0782127c252816302f236242f284630b79368e65b83cf15a136861ff83e28d530d843544d9f86ca25d26c4c4a50782023c1ff8d8902ea11842de85e49b1b363447d829510a13636141828b112109fe428827f0565338e2148ce299d70ff404a817519d63632335c6610cd5124e33084929b3b017c09b438782560e1a690cd2102b1366e25b852e9a3b029c21a47b980d23472396c7b900ba1cb26ccc27713d5160e0dd81bd009e0d5a1bbc3a90d4e0dda1c3c3870b05365e23683089a7732c45f881e3148d2cfe69d8b3f16420b0459b4305860a11c22e9c4a50ba502860538ce28137026c0504d9589ca06a26c9c42b07e10e2e1c583f48707029c1f840b38706160a00fc0b3003d339e0298ce69b230fec4c94d01877634041dc46b587061ad26c7c3f107ea0e0c21f4d59890a35626c6c5370951362e005800d016d36261e0808f02ea33ac1f14d878212043c00f4d8586660cdc19a88a29b070d84238411b88da046a3cbc41708260ff43cb4d798882126c2de45d382c6174a6b4c6d5003d356608684569a8b062c5994d3d83a234f2093c57d024d0c9e23c83269a27061c689439788ee0e5a685c0e91ab1269e69c89a6934b101c4d2414580620512459c1e11a891a2e24a88b28887046434540f9888603e267dc4e31ad1063e23c8cfa805f063c0174d05846634121b4c02b06d127e6081847d092a112c33380bf13f1321e23a84951a1502760c3809c82b706140ad4675878219d2604c3c1190d2f061b0848b08e12d0638085af0e312c8e1fa843495530d7c21883d4943f120c22947c3943e1f0c0eb81e31781297e58d8b4105822c8a50fca5f186e07246044a0188660eda0fbca011af207dc5de81db143d083e1078aa89b03065459c82291a5928562428a14876f0d7c1b0806909120eda6bfc42b1afb0d841f64d7b886601aa6bcca0114662f640e48c1c91630d7c1b088b09ae335c42d885ab0e0e12f26bbc48308a935d624583611ae7048423848b5916a05da6b8c4bd0e0616b43904d6f961a0b3c5844d6d8dfa0d9438046b581360fba213c4270d6935ae27d856c9ad311441bc4d67882226026b2c08f11e5358e048883c9ac30ad41da4611807e18426afcd2309fd357617e8d5b89ea06f26acc569055d0bee26582fa9aaf23a404787588a4714542914d55808a06fa6a9c0450375354627a81be810317d467e80809a9f21ec2d588769a9300f46a44d4d8a32064a6a5c03f04c23522290c5150a92168c2904d4989de06ca6a3c6790d3311d434c45e38bc605ea65ac6710bfd11a6245859c85e72fcc65a81dd18d50bc6179846905e135160ee81e31459350e243848b00e1020e015836719f2020a6a0c02919a9184e28c8253053a184c0c94d3d807e13b4308c255053a18440d94c8786fe10041f149ab9a7a2cec5f682cd190d269e4d589a7080226d269fc2d905862f4269ecd3d166a0b645f24d3d85820b0c58f4d3b9a760b641618be69a772fc41668c8a9a73104c69c49a587fa100c4d24d39880e10644d149ab87f610344d54d37808604ec6974d3587120fb2699c0ab00fd34c61d684d9006a0de234ac4d50d2915be21582a50add2cce086816a95a72ac45ea822b18e528560868454941728545f78bbd03a6282a50aca15038e077c50f4a15948a07246154a01940207740e881e913fd280650081e303962852500cb3314012aee5ee822715752a3e5478bf715a608746384a8f9a622adc10d8a8e9a63089c1108bd8984b27ec5b781c916b1285e61281e30396285a612cc25039228ea697c03100e12e3e5a88b6503962e3a107c20f17ea0844568420f842a083c5464aa9989e2aa41138bca967334bc59c8aa504262a2a59cc219167134be56a8bf90422314a696cd2d042a089c5e64d2d9556083c5484d2b839607445ea4145828a01aa459c475116530e62e88684916b11d445a4b3984562f22599c1d717652c6e5998b3917d20b7458d4b3985b60b6459c4b33991e2ccc1728bde955b30e45438207155930e6108820b17a12a865508c39043a2f12694c4e10349123624684a6816302c4055801e807700dc01d84549a4f10ac2b944818932125c490419b8902066a04fc25516e5026604c809f003d349621780f49a4719c42fb4d2188da11bc1dd4d1f8676155a68ec43301e912a61e083e4824f040c2544123824e048a452c103114922ae45581748953127425448b7889622dc17545c799ea171a68dc8b7095d33be6778d1d1a3630f41138a9e9a3b081c10e821b1549346e1078211156133be6778bd5150a08545e14cef99de2a0c1108bc899df082c1048a8a81f703ec0964ce5801633ba52dc00d00320442357c4950d5d17ee08a85fb13f1296621b8572946f109c2b9465989360f041cb85550cb10e961d783a508e1288e24a844a8fe311d423c84770fe122f6158876c9173045c09a48a5893a229245bc66d0c3d12be19d84ae8c27341c309436d94ca))) (q (q (ReplayFast.packedGroup 6 0x1a8c2bf84b30aee03e2011c263081207bc6d08101030a04740c1808b05ee0a243458c870d32133c1ae86790cf61a14304865b0ba2099c13283e707ca12a46dc80d9032213c401e807908ce12441e18023096a0d9c2bb864501f303e40d842f784c607bc6d08101030a04740c1808b121a0d344808489081221540d68e2b0c16183c30685030b82189c51183e70af2119c232859906160bda131c11f122216bc49341ef9b42043408f8185023a060c04581ef0dd2248c68987650836244434c86850ba21b6c42c41ef880211ec1c88da1021a04040c2811d0306022c722834d069e122c5e08c390b5e16ac48989071202235448b8d130ec2215414281ad10ae15e467d844b0cce182432d8263181207bc70ac90f1c2a04c261cc11d178236840868e4508f606140c1808b1232344c3b4885f094e30e436d4e498916215a723c8db125614dc2458a23126215e442b4e45892a12644954e438dda152a08fc11f1c8304745e0411f830a04740c180ab023e152c6d0c18502d519ae1e0866b1b4138fe0488db89bb721742894d159bb6105468a4e3d86b609b403a4e3b80b61a5c1ac80da92a30c6c4a6c1030bf524fe4a8893f0b5e253208dc11b02bd0ef624383bc99d3139435543bf8c8e07fc67484b1077d38e6235846f10ba0e9c2894e379c6e2eec0eb8a569c6f06540f18a569c6b06140c14cb5836632d427f4e33864215aa718c40d0d3138ae1428e2a8d0333bc1218130823f047c3404cf986c6285267bc10b02d529d653a80c313dd321667c808697bf047c0234bc384322f0a5d8c121023a0d425c3c85d0746120c1bc444d889a144a0e9c1df03a62ee2578cc2f038e2fd2170c2e117bd2b961658be8946328c416282db17c128c65f582cf1909054e0a9814108e11e7e2c1830102091e7612b853c8eff1dfc3ce85af0f3d19de18685df0ced149e29384bc888b11ec1bf8401088a129a440c6a714611fbe26a8596896b0d7425a478b8f162c445d182dd17251e2e3c58b0f05ae2c523c5c2d505c62e62396c72d1102017c02c878a8e5b1cb43f741a189b20de2016c02d05be0682467c2cd05a22d7a290c5af119d068626681a0834b08ec0d241c189ea0702114c52b07b507060cc81c1009e11c20d0c2290a4233dc0d0409f95ca2e1c04f8af095cb2b9412c826116c52b96572825715c12eae5d585510ab22ec25d5cbab0a922ea26b3cd670f0134b6009800d00dd2e0e5c181c516d12ce6009800d00d50ece59c8d2d045a085c541415582aa0ecc03948b9862a22e234bc47f0d2d38be2178dae9953125c20a86529927061c0c148bd8eea22f43b3427f84fe0a0c1478896991f240c46c8643835a216a0bac163023205d20fcc1f91b32090a0fcc03703f236641234227844e190a5f4cca917d2324c1698c8e995338bc5fe82c1195138be15f82c717e538b6158830f183d38ae0d682669c53122c2cc4e279aee161a701c4db03512fe65e98bef03a22eda569cb1d05a22fca113cbf9044e086c10e8ad4844f2fe455c822715a52fe6114822b043e2ac2321c64317f22a141168ad297f3088c701464397b62a441108bf886af0d5c3214de38836378a712c6791bbd0126024804d08e205342418ce49c4703046f48981083a2672477c8ef0b5623b24a0c93f0b562502710c95d0b56257a287c30d06b5142628785090979377e0bd817908be377a36dc2930db5387e02480fa86df1614241836e944711d45114de788ea379a1cfc47f073d196620186589c3b0e241fa4e1788f6106c0478e1690d301644344e1b88d616726a3c4091412351a70cc5b10f49385e1bf848c9c2b14ac1ec4d319a6200d41bc84e30b3528262048a089c2714ac21683d69c2314241c283b49c1f272c2d8899a9c1b27142d889949c170c443574e0986360c444a04e0789ca161a702c24703f2090a701c225151522063a6805b11013806284859c95fb13742c34a6b94d6033c57e4dff8b6237f62d789309bf70c942cc4df9812a05ea6fbc9170b5624626fac7ed0b561faa6f9c90d1baf0c942e148e79bae239c4c14dd78832375a6f8c0591be1115e24184569be30c5c09b43ef802e006c1b080b707dd282632d80bf011e1ad60bd817908ce2822286c11502f510a621486b48a0f14342834def850a036a283c507097937b63bc840912fd37a66f48779083e260a1c7c4b7071d37ae20d84010ef90ce619c895e9bd3106c20c8782884b029c21283f09bcf12542234de588460f5a148c29105260aca1b8c37108a91e6e04a879a803f02b400f4ddb82c6376a210c4210d11378e02d80da891b17a405f86610cf212341f14de187ae10b46e681708b73102424b84a70cf202fc32d85b8974f125c5d34ddf891e129a2dcc3c1011e16e26eec42307d9376e04681789bb310ac1f649f982c627e2357c1030d5d239e20c88e694af295c60081c91869375e203897e9bab0e242384dd3853e04c26c8c4131b2137463528d2e9b9f2aa438248e78802264a472c8e7081a23926e6c3d919f700e467d45ff8c6e17fa518c4551462115a0d1c0370345372e07680f501160fdc1f14dc9839e35224b7c52b054a092a4b2c37f07f20e6226fc4df09ba114a455c40306fe0254455496192c21064200896e92c325842038964915714dc4554dc78fea0f626e2c61d0c5d370e31585d699c3045467081749b83) (ReplayFast.packedGroup 6 0x11f425c84bb017235c439183e3069a1bcc08b831508c22d0434c867d0bf204d408186ec88c31bcc18a835f09061bb450f871306660ac42bc810105d60fa630288b885eb1bfc05c835f08c21c8438b83370906287c2a0857908aa1bac1a786f102020c6c15886350dc6045c30c86230c56196c17a82f1065a0cac232825b092209741f4446188c21c8205dc0bb0305118605c834d0de2229437543e38dfe10041fb88b10e1902e63e585af0da61f2c2d685af0dfe1c7c05c83f711621c2420283f90d8a2aa438740b98f9616b42d786ff0e3e01d42f485cf0cc2179c2fc85e502c604bc00d801707c61c3c55480b90d8a063404787c715d610b438443e389460f0424f8d790b7a1c5c230848307c617ec04a834b0dc51f2e36a8075017e19e40b184bb097235c409786ff0036005c390872308fa0ee43888aa901721b2404787ca87730fec1dc47cb8e42030420485b90c1e0634388870d085a2baa3e3c115011e38ea38ac43311611c4e1af84548dff1bfc38985af0e291f1658d8a5f05860b345f945418252360a29fc4b9097635c2032c06501e912c629f84b10a811efe29484bc8f5b09c467947658c6e181a3b1c5190a851d5e08b88068eab03144e846e99b2a165236fcaaf1512081c55146dd8dba1eb402d884e8dbb016402e87ca8db715f451146b5940e073c5dc46ad838e3192351c18702dd1a6e0528c928cf7047471a46698636040c341464f88fe193a1abc76306ad197e07e83088c9330b45db82cf183d19165db82cd183d18965b781e11695183e0478e1714123892306c5050b3918263048c63185207145f646098c122f5c0e68bba8c13071c0ec8c1a8c0b186c2ec45d5945a28640e28a0487cb188c66d43c593e6354c5b3427f97121a6c5c941918c0a0f1424a819104fe1b7c09883e50b86230430485790baa1d5c250841b0cf219ec34280bf0a0617446f38365118a0a4419087c7115e167402d807508d6202c6ee834f119238fc44c460984fe1b7c19085968bab064409883e50dbe0c842bc8191078a09fc23487c7115e04c44518d8506920c6c2ea8b93030e202a1e2c191119a1b7c13f83c48c0b23440c8c609032117ee00b801d025a360a2f5c57d0206063c1888d1a832317ec13f81910b2e1b7419043e780b60dfc048840501b623741f344f18b3a120c2c341ef83de1a5a267c4870a1216720c8c6dd04fe064425b8587078b120c2ce83210bf50d162b984310a6906461a2819102610ace61581dd1829064615983c50f8a228418e81910dba09fc1f283410b8622fc02f834917d60c8465281cb184e355451f43c5878a17ea259c1d314350f1613f86090dba0a420c8c609032209fc36e85fb05230c8423441918c1217ec1a787c50dba09fc190859d026211cc241819084ff0c2c159827f096604c41f2834b069e13c42d783370dba229c40483210232058c267860d078a179c05f85f90c720d6c13e82910ae61d5421988bf00be17aa267c6dd0642229c159830b1c920d2415b88a1068a0ac45f08c91065a072c26744f1869e0d2c454880b02c618042f2862d1b0a12ac45144b3915a182445743c580ea18043df427f85660c2c30283230262183413f8dbd114622bc199835b0c7202fc03a83c484ff181409883e5061616bc259889704fe22b41a6880909e2058c1cd460d8f8e16bc3e246058c0a182e24583248c0b160c3028897113218262d781308c0b0acc09886090b5e22a40d681310b5e22bc45481310692361430288a28c130acc09888a711a222b40d6833706922284302c2b7147117ee1f281308bc311fc2e0c1630bf5064645088ad10120644465457f86960c921ddc14b056a0eea2bbc47d022e37c2290c62505e113c6045808d012a1d546c988c6899f18bc31382f087370e6c1ad44b582c63382259c3411b0a226a254c4790321122615886ac87cb0f9446885b111a50f962d68520878b0d3440543c386b6178434c43b9892e129a1c7c8ed11f616bc47f438190a621342d7885086f70814292435d890a114a17bc043028601aa133c4ed1969099601a866884c7081469441a589ca06920f7c84b06b506460b18950823f19742f286b481f32d8c5a781c913dd002602b800881b3048c23840d7891619442c08598807b0dfc1e08dca8047008c01e891480930dfc20283e6807b008c6d086eb030a04740c1810d023e24bc2d6892d0916215c01e83210b3a11c4024838f0b0d00f66d08101021a008c4948185069a240c497849d0dd604740c181070216345c2d6892d191e122c42b857910b60c4c0138ce90096344c3b3811f124a022c28885c3029607dc153803d01ae0fdc1ff83b9123e138c295837a81af18141f1403d8782384c48f40278cba197c28186271092112a011cda1021a008c48985af1255008e01180271b421b9c6898760804f16bc3b48da1023a061404e80971c85008e13184090046009c2d786990cf6140c72082631b420434080834f1c8d009e0118e4104c6102424a847503de36840868101030a04740c1808b121a0d3c24488d50a6e245c72485790896199c32d84710b0e0df426e84e307c60f641e0890e8047098c0f78da10202061408e81830116008c013834f11a9009e20485af0d16321c34c86790cf61a1432d85d107ce0f942548467070212441e2803d0056009c06b403d86ba133c1b386450c92)) (q (ReplayFast.packedGroup 6 0x1a0a110c0a51b25086e11086e10436087456c46e1957631da110cbfd17ba0884549462585ca3182261caad154111de26186e08447315412c8af8841308240c8421588d61652106c49b08ed082610a820d0446082c1044223841a314c1108aaa841b088c112820d1549084e16e8b5e840f081c3e3821304562f0a109ca8504262a7a16bc2d70c4a2cac1668c5a8c4b0b641608b2885af2f4c69f8b1885ab058c52a860085a7040c18e8b1c85970d942068c86859309f406a80c914d50afe15f862516cd0afe15f8b97038e2d6215fc1cb03aa2d4a13fc27f057e03f440442bf8f1609fe13f82bf17160b5416982d716a233a45c842bf85820b1415f82c317462d546748b1084ff2e4c5c4827f05920b2c5878ce917310b565c48b8b05aa2c32055c0ab07e920264048b9316aa0b64588480990122d4c16f8b0e90130b4c16a8b08900f2d5c5ca82c117191e2e07e878b0576003c6ca47cb8f96077c0f28bd88f9731940ed8bee8f8f081c5ed8c4104222ae23e2c7c50f8e31841608bdc8f8f0b6c1628bd08f8b31ac5e982cf18b51e6e2438c208a47151c29144cb899600ac1b3474d898e078c66a41938a3209740c9465980f2072410886588e4b1c5439288ea8e87120c238472591f616b447e445988b229f238ac8ef0b5e16c447f471394a6167c5274521861e0ac40d6852089cb33a427243a98752286a340c1ed0422374c340470b856224f237fc4830dfd02de1b080b90b9a02dc1fa47018b56256a37fc6ff0b0a165237fc4d909ae114a37ec00f00dd1be615281908dcb030c50d46e38b5e2052370c03f09da095465a46df90c60ac4435469d9aea1a721d4c3a91861018603081588db316b441f44e58fea139471346d784b6097c61946d584861b1e67781908d3b0484191848b0ca2133c148885d01ad0ea60f18bb886eb0ea41ba42398472064211ac2350321193617e82790095153e28c859b0a9e13ac2e5c6070c6e14ea120c2410321166e1298d4c811319342e58088848b13942cd422d81d2091210fc4d50ac6144a10cc2571b91085e12281908413082456a4215842a086454f82171561086611682191879085655c8c41042a31ca103c207043a08941058bcc840f087c54882071555087e106821f150502de00b801b016d0fbe0bf80df04e60fbc1a88651031911de23b869c8d870bfc2384683958e1a0c56546b3864638a2356c98106ca265a33fc98506ca266a170c2e114622fa21f7c67f0ad209cc06f817f0a1614141f784bc8d070f245624019802a006405b467f84e6037c15642e195ca0b8233ac3d9087d196628c825d1a9234240c946578cae0a2414c88fa8caf1d7414587a08c431b7c3108bd304162f1a310c21d042230ea307c60f18fe1554641460f8a92153463e46059b7602343cd42f585ea1b8a2a0c37f0a8117ee202860e8bab062c67b45d3806636522e7cd7d017117366bf80b88b7f062c6d645b9830e03ca2a0c4770cb1147e24d85be87df0fbc05c451d88fa1a0a266c4f508d1092e2e685cf017e19fc6ef4227844e092c0c84491899a3352159cbef03ae2eda0e7c74d0e4a1d0c452875081f303e40e682b3169507360e781cd0ba91236246849117ae074460044918396071463c448d986a306c0ee8bba856707645b341e783ce12345fc81cd03aa2f620f3c1e7056607640f08c1c83cf2edc5d981e7177912360e281cb0d5911861fd879888b32ea41e78ba487c70b341f14447888e2dcc1298b60888f095c1278b7c82f302540bc40b9888e02e437b44558b5e1b0a223c0b90dea16bc37c42f58dc216bc3724229886208a2098c163115502e605c82f50262111c38384990d961bfc20486530d0a174436b80590d661bbc22a834b0dc111560488dee888f02e438143d18d9e016c38643b786fe100424642bd8f8a2c6c16282cf15a504c605c84bb09721b0c1e880b90e061bf424b86ff076e1bec20082f50d9604c42f986d0826302e438387030dfa125c37f83b70df6100417a86cb0022006c25d84b9002e0d340c386ef057a0d3c37082030386111c28d851f02620a940d48244888f1bf41bf835f088e35b433a8b7904ba2daa223c35f0906287c22a86e70af2040419d82b106220bac23085a8857b02e4377801d057a1c1c37e86ff0e061bec20084b90e0a14bc21a851d192e0ac437343b7817212ec25c8715076d0ece0c88d8107650b865f4844705c228c2223cbe905ae28c217ac44705ea02e437f86c308b2390436844598e0610241af8163023222d450a8700888f122c05c83611ae61bba08fc497078210242518163011e047c2dc84590b790bd605c82f50dfd0f8e16c8b8885eb1c1c25d84b905ea1bf41e8cd711b9d0ede6b8870485eb0f0438183fb06be12ec25c8a150e0235c45e08705023a280436883d10df502e61f183b705ea02e437f835f0d9a12441e087211b121b142d6871f14021c241fc83d1142a1c5a1e8c49f08820d9423b85d30cae199c1e8859f088d124605c82f50d9a0f8c1db86ff0e1e14fc38f8aa90d8a023c245816306c235cc36c87210de20c4c149833707350f8e17a80b91c821b321dbc6d305eb0bd42d786d5092216bc0b185b1076e150445a811317810ede37f83f7080210241f1870b076e1b1a2a0c35f142a1c62248c5af01721b3a230c6210d7d0bd62d780b91c821b3a05cc2f50b5e) (q (ReplayFast.packedGroup 6 0x5c20a2c0890b760924508814504550ece0618a06860f29541d94145854a08140a281498b9205bc1a68307031a05c40a48104828b15144f5817102de080c009814507520e041d98c3118662ee450d84eb137d0ece1d9886f145e269627684c709fe348c6a043a9934a0ea252ac86f039628be6608261160908ae2dd8a11032215ac15380eb045528461358248934b26940e581d7140d272e3028810937f131c0f18d5f0e9926f651385dd13bd26c617e859c9353289c528825f13bd26965fb8a4d039230c2476cc311772078461348c5870a0e2421b48a5879632e244ac365135d21be5fd826115e90ece56b826114d1092612483b2901b2a640638af68b7715a42e78320879b16ec6a843c99b460f341e48ace8daf1b5c6198c0f04be2bda36bc80d0dae0974583480d98aa098457c47e591da26323e0c8ed131a263c2d5898a8f2b25dc44b895c8e3f0724517470594aa2ac20a8c151027e11c2006c013001a01c20e8c705038a07445fb47059772077461846b58db220a2349c9b10b5e26b22ffc7a111fe1e0a2cfcb9d16d234f457444e78e6216bc39742098246060a064cbb915ea2fdc23b8bfc811303241138089041231cc63a85490912139c2ff830b09ca31dc2ca859f090e120c4df89cd134226c446289ca89cf136c28484bd09ce13cc636869307da0fd421f80e102dd1a4e21a8c6f134e0f244dd44898e0a1c8c2d7871e841315b410483211b322022003c4ef000d091e4cc87eb1342229448b4089811203266e382268113089c12380c90111096608c8488819300cc2ff85d302e2052c35586ff0b2a33946a14089848e089c044856d02e233a40d1859503f211ac2438b2301e10226123856d0412089c12c80c9011117fe2ce85970906381a262c46b087313e425e4259890e05c468082b50b2903261ee84c5019209d44f58d8e8113139c5088439197632dc5688cbd00420e54044425584b230cc12a8b06848f089c26d82198d5605c2064c4e7087e03243ca878d0f4210345688cbd079e32da064c0c913ae034c01040c9819e2b5c56a82191531031606489d7018a277a104c2470411022606780888b8f11ac1fa40c98192033c53444f189e2165a037c06f00e6122c5ef42238446094c1288b068a471ad40ed81c51435096612b825915ed13366a58cdd005d132e44a88910b5e21e210cc515043113162ad855319850a76064829c88c311842e38d4088c300a4349408780f2133404341b3829634ba040c24f0365009601280810e990d9e0ff859a844b11843ca4219843217fc291402b805632141b34089805608941e7808909950e4e0a7814b02d1020e1c983cb098a020a356c4d90f8205c21dbc3b7062a26f2334c4790cd10a666c68877133a0a1c47542978d5a262a14ac2950532267414b8876852b1e8414a87808ee726944d4840f13651d163b9805f0e891d6e39587e500ba1eca3a0c75b00be1d02385c70b1aae023404a877c8e171cd4412809110191716385895a899b17142cd422b973e08ac5aa40d7899a035a095c12b0e8e017c3bc412b80b6016443740b3825602ca52fcd5501e123de446828311ed274614489d08f8f0a843e3495192a21e8a52aca2f01862bea003c0070365294e0068d18949f06b4178485190a21d7414482830e9d28e61528dbe9463016c02e87b0945b14ac6f0479d892e3452291c4ef0f391306260852280ab0d8402a474d804a1d32265c3cf0995286625b8b86877705341dd4a018b9e38ca4a6c47912991d560298e3686db0db453a80c90ea92746046839a92c30a2428744ad91760182231c0bf095a118c264417988f605e21f5c3eb08e106261e0896080c304740c4809700c120261b088089393329c624825f160126f618d89029373120c2c2850b0b2926de2188da89313120c2ca4963833207da4b0c3f919b12546149889285330a646d249238b5e1dda47fc5af1c31232e21688ca91df0a0c3dd48ed91da16c42d789be91db26ec2d689bc91bb1ebc4e385ad1391234e49f88fb035a2242468c8f1128a06b444348cd8b5a24ba31ac63512ed232e2888db0919310bc70848c78a56064204cc0b9013112b625184ac918b10341e1428f84da0a3a451c8a310c60c64481405580aa02e2115c22b14f52146149828910a108a61148190884f144421348c199762fd40e58c2e917f14442438426916306b42c18c14915f0c4c1eb40b5816a0fc2456c41b136116062cc85810b390c4e29684bc851f0a3c18948ab82020b2a1cbc37f07f20e5a30bcafb0c2e30f2103c207042d1b362d786cc876f1f4c18687d882f302541db8178915316bc3d548a7847e0642189c31306b5228e189830d10b522862d687a2852b0a6414a874e8c6b16b44bc43e5856218d445b861908be11741f246438c86240a1d1c4d90746376a44dc96112ee25844b18961080625b2421c4870b291b6642186d88fff16c42d787fe913316b43fe48438b6216bc42146d98db2210244bc5b10b5e25ea430c93f0cab16c42d6894e880b016c20280da809314dc048804886a70d4c32a438388560e0a42cc6950a5d21366c7843a909701a4692480b819e2e02122c4db048920261fa80b88f8f14ac2b647af9c1e16bc2d589988f1726244db85af13710d5e183835686030c041ab46e18dc20c6c18687ae8dc3218418887b28c8b19145924683879a) (ReplayFast.packedGroup 6 0x16dc0038d99101200fc0648013028a003c676812d09aa142425e84f307ea039c0a184f301e60f540a880351432010c03840e780de00d421e83d4807f001c2a280c9007e08146cc88090642003c073838104aa0c1c60b40e7802600fc29480071b32202425e80c90a560804190857308661514102800f114a13a4060824d0436039c132421b801e08bc155829d0c2218545dc8c3119ea1d32100c013007e14ac29480c9101212f41908573118a10e201fc013000e03240c88201003601f410d821d064200fc1a2421d8036003c09684d50ac603cc25e850709e60544006421b90120644009800701920804190800f0ae600fc29a842d1a5a031439387468193004c003823304d607f201fca8f045612fc26e821b055e032460b8c7515f600fc13040c9843a0322132c2650b3e305c5ea8c7515f6133463642af95622a6423b8a688557281c50d886f149908be0078c1717aa21bc638414381ce050a05bc0b7064108ae115822e806700cc2594007800e0916009824389c20862117cc750a9a31c2115c5530abe3302107c3ed071212f20e9c98107f226420e8c7590eba16bc3af41c7842a13e20aac4dd0fdd050e5c18b54801f074460b8d2b18e1001e0038243001d04b61c78523182d003e3638007800e0fbc0b740078dae001c39283810026159c2b287051182003c1ef8a1115ed003e00985650ace230400783f111e5003e0078569075216bc2e380e5029e01cc35c88f4801f23ac47487530d722392003c013000e05140078af715ea1ed40e381cb13be2c0458284d51c72164c238814305fe0c92007c00f045e003c003801309aa0a7c298400f82aa004c00382af040a04b426a820f03a638e4122800f018e08ac2a88ad6848b135471c82aa84571b5c063880d15ae2a9427783df0a3217743b2853c83a7083c13e81d301120c2c1ad8639017e08ac2d685b106960d3c4bc894f0c021b62115c30b04fa0d6c31c80bf04560d2c1a78795127e180441f422b8b260fdc185827d00260f0c42c88dd0b1e0f4c50f420f8bfe16b42d887a2825b04b41d4822b02ab15a430b83a8825b001c00984d5041e04b44768c3317f62b5c71c81c7018e003c6538ba1029e132a096c013000e083c06082af09aa09142a883b11c720aac007c0c1137a05542388b9b00860bdc0a182ff02fa003c09643b189620ec40e480c315150ec600984b109de091410286d7144e0f2c28c86070c6e0ec41d983dd0a850ece4c8808f069e209a1d8c5ab0ec6023c1a7882a848b030426a82451c720ecc155c3b105550ece06083f30922264c4de808f02aa20a4238817d1735091636b84b1048a0ecc54544b18dca2a62122c20509de072451383cb0a32172a107c0070962083c5fd8c550d022b5a107c013000e12c414f8501032212441078d0b048912462a884908a031354212853289631e0c133c7810b561e12003c6d7002615940038af715f22c1c57a8b0509de146426381cb0a8a14ec35081f509fd001e15180130ace15942a286d70dd21c7c3938007186633045fd803f098e099a003c5450dae12c46178c4f007e001a258c54507be12c444487530d72221c208888289630f7c20d84b10d4207d434685011a9630c2393c74f0b5e1d4238fc5450dae21dc3a3871f185e313c01f8cbf000f1464003471f882a1024438875310e51c166198cc103962fea374c0130aca15a41d482a30c2f171c0a7834f0319132e1d88a5c89230f7c4c940038006166a111c2230c2d0226248872680a313d46a88051011112ce6a186e8818b0314382426184c2099a248c49115a2030c581449181a2032c534444d8b1a28a403743c98f0a01744c2438f8a461c7c5ea42ab87ea10f2122c0eb096508be1d4822b81ca171a0efc5ef0921051612284ca8113013c22640138112004c11781df028a08aa0efc0130112077c0098145011221f46e38273109909a64308941127909166a785ad0b62224a117c1450026213c044822b855a077e43e80eb02dd004e0448145048a004c115816e8027091411781450112092413484cb0b920bf4101816f002603946a881de848b08bc0a2808904de0ab2117c145079202240b8816f048a08bc115c0eb07ae1f943fa822a845f0fbc0c6834f071e0aac11786d6848b122c0868147048a161c2cc474b893217ca1e4c84f028a02240b782ad0996039407583a90e960f5c43f87e50d5a0f224decaf119451d2e3a58a4a89672da44fa81c916a9074e0e984b3184d074e4de81c903a62faa4deca07038e28fa476cc3317f60724528487f8b9e142243ec87d197e152465e487d8aa2156466141a385fa077a0a2c1451b8e068a427c24904d602223a4c84f10fe02443a4456991da15a465281c717ed1ed657a81c915ed1d2e5fa81c9185d1d063a5887d00b61ed2393ca4b13ae031c4ef46dd8dba1d0439343cb937a29421e4c3c919720f241e54a11960a072c57a48a594d22bdc58289a515e921be4d284ed137e275a2e3cb5516d2072c5ce45698ad223b20efc1df17ee281c0f58bea83bf171c0ef81e11499171e65281e3147d16ee6608c5104be2c122b4c1d503962faa0d1c1450112068c2dd8569140116ee152856b09ca05bc3cd859507de14962e3843684570f2465e88a515a9068e1158089034605121e5c3cb15a9068e29282a70ad603ac0d181688457051404482a10346))))) (q (q (q (ReplayFast.packedGroup 6 0xb0e6f48e230f0107960ec81e513fd0a961528acd059e2af2152c2c105b62b0a138cc43178e0b3459341fd89860b5c31082c1058607f2112c225189a0b04623422585b60b3c621420b802218343df41fd962e082c53641c397ca30141628bec827b070c09e81fd07fe10244dd41fd83fa070e3cb81c3080e102c3c941c38f2e1e4420f89b2827b270411284151369025e008809d012e361a05ccd590efd01b618d83331c7901562d5803d925a37f448b401d9232007401e893080830cc41e1892e807b16c4497401d90be3514497848b031624ac00e890502420c8c0b082b90082018c0808d31003600f2020c1211256062c191848b02c20ae403180e9020234c401ec91d05960f54490401d9232008c40b801d054a0644138890a803b062c3dc8011031624bc0118817003600746db80f514a60104255401d923a04644958921081a22d40b1890a8037391449583f7086610c42158699123a2484493867906ca111432d80530079005e2068d0e802312242e680b906c212246ee801d09ba006c38184890a021c2423f805b027a004400b806d06be0d8438788090dee022c67f89f706ca1c5c37587430636060425a86d2803b1b1400dc01b093204f400b84890a02137425d85cf07ee20240458d9919fe115432986790d0a02fc2e8850d0b5e1b4437d8055069a378c17a81c3088d006e36484890a0e137423e8501027a004400e801b002e1c1c1e88711099a2e9c40486790d0a022c05f85d10a1a36e46b4805505e9141e05c83611bb9140605c835f117d137609e86cf027a1b3436544898a7e1222213c335000d04f626e8d75027a1bc437785af0de504f67208011003a006c00b813d0da21b4c2d78d68827b04f43838d1f0de904f61af8a150a02122c05c8361027a1c8438c85b10e46109c6ee870d0e2212e6455816a827b12e41af8a150a02161c09e8b410e2d04f61868bc10afa2e6409e816a8a0312e41af8a150b0e2f040a0884689c32f445ee82d11631137637386eb0b5e1bb2266c721082a1c42265c09901d912ce08084568963045c44e44ab8a9605aa248c5530ab633421bbc75514ae235c2ed421986ee08621cbc397161d12161678b5280e31a9c0cd8070848711fc12140d78242035c32f4099814e026223bc7f7012a1f32231c08d1ac90d7624287f5007636541ae444380e6290a1f2c6f7016225b20bdc07507ca05ea214c1cb14090fce2438d1087cf121c70043e591c21dd4046881c87bf04545a1851c879b125c24a878a8797144451b43b3882a0eca0f4c5a314c506660cc83cb13da07a45ac43cb833207740ed89fa877b03f415d83b502b90dae5a882c316a50c1e1b58307085e22ba1dac0150df90ece20f88348763249c269891c850b0a1445843a99c62198c106439785b62c221c7cd6b072d0dde6f58dec86a70d4c0304013883e004a1bac40913250d4e15b88ba868f0c7402c89e6868b0fec4ca4271866a09c218bc1cb1349021e1058086807f0ddc1ba4035806a00fa183c4871191073613e81cc85ef0d2c10142af82c6118a155c33307c90a9e129854e839b06ac0e6429d881a1de2147c11511690a3621885710ae61414293406588660192138c28f0c0109b66a8830884d7258c0a942678f5e265a132c41b082a25f2130c49f0b51095657e856c845f08bc221424d82c612aa122c3730d76165a121c3171b3908f623f835312c9063e2d48a1d031d08ce0908323061108be136850e8457058c4a64223851a14dc1f341ef862a045c0f740c5893a031210dc1fb00fd074e48c8e090fd907465228cb31592312c5f786591855068e4678b9105ca2d420ccc9ef170a078c5a7415182a209cc4f98a7901862b9a0a8c9f3101629e20a4ca71059a2afa059c4290165034e6e580ed0cba199404585bd0bda3702062c49f0f15022606680d3139d00ce0688a668027104c3bd400f81d610f2003c013000e003c0198271011203746aa8d5309ee0ab42b3834d04e20fb405e4089800e00cc00787ad002609c402580890ace0d1c0cc834d054a34d405e4089848a001c007803304e20d1c02581a3028900ce00782451b321b52007c0070026074c0a88089008a00cc6aa8d531aa213dc15685670ca201cc007806a8067001c0448151008a35446a981d30ca200cc59c82030da9022600980c50292159c0448007002603140a481d302a234142b2854510120a9c0e88205047a1efc4d4821b0b7613a44df4149818a05440e982ac818b031400381d302a207440a48222843b16bc3c74151800e09bc0a8420182a60c920fec2250f41074e0038013040207f415285650ace0a8c0ccc19905fa074a0ccc199037a354c0dd8583096e0ef400584831a3214d210cc143131507f610080070026054410e85730862086411581fd0da908ae270853484330804009800702a2087429482190daa172417e84f08433004c10085290431087627a856314bd08060038013040209bc1548725046608f410d8145043a0bf46ae8d530b76078c4d4421d90122724267815503c21a1c2dd421b97f62bd412f8bc88403001c0a887250446080417e85c88403001c1e6801303a705542784151800e004c13a82430da9050e0e9840d07f625fa096c46b0d29039e0a78324819317fc13388ff114100fe4d389ad13760fe44e040359a721dca007c487006a0ed2003c0070026) (ReplayFast.packedGroup 6 0xbbc1ac81130ece0cc41a788d9051207bc11ecdd71235088600d81a5919a2452089c01b122a0c5400d8023034a324c0948349030e044c3e9839d0272088448f8929124a0dec219891b06ca08f402f885a86f7006c1a480f301de0a8c02988d9064a190c1e241a58036245401187d306b204e44948479073a247c0c3834d1206045c0518349014a24940458331034a0d6c31c863d0cb617e40c481371236014c21981a701eb1be407a41a584fa06921acc01b122a0c56466803c834b006c46c891510b60a0c3e982ef062a0c94025864318290236204841b076101061b5816a803702340b9801b034a1f442458919034e16ac01e88550082244c50a89b9021a0d74190865108d20d841a881af05e215cc01f816b03ee13dc0a94041803624642d5803d034a1f44020808d02c60d643b0845d1202046445a83f7082a36ac4874359803606943e88919034e16ac01e86f903160cd43dc890f09722432104c3211a4d0696046804100ea02fc33c801b1232069c24c85ab0ca600f41fb83211402229c2b94123834a0dec2cb408d834e0234223801b0046061c091813904421be41ce89131222243c1a68df3030310040c081ab820205aa0c0c3c10a3e146c1c74123803637da046c01b1232015400d8447004602344868dd7069a111a046c01b088e008c3b0834d0036246424c84a10cfa17e43e889010aee2152020c907003701042d781a7024609f4046801b088e16c41ac803d0696241419086010ae60bc42b685e7017e0fdc24080690c4e19e434c84a70ca62124495847b0faa06ac48e8a15074210e2091c041034e006c22385af011a0cc42d8803d069606bc4828321023215b425d8069061613c2046c5af011a236c00d84470faa242c08a833108ca12ec141885e811b006c22385af11b600743b48289011a242c245801b088e0cc40b1839b0b620c2c01e80ab8c1a16742858360813b16bc46d40418b5e242a00dc34d013a16c401e834f0b5e008c722890511b624ac3ea81a7022e0c540208769030e08841ce86f9124e248400d83fb19ce03d2020c5b1007a16bc1448041082a10242618920813b008c6ff89b9069a0c8419284f0809b26e41b08139090605ac087804d024634cc1f98436809b043c1e88209009a036204bc16b013a025c1e8818100fe05ac04e83d1012e11bc0c080ab034e0d34241823903be16e437f8dfb08a20f6421a83df037610e2261c8c71bca249a091c123030201fa25ec10f06e1119642f831f0fa911761918290888f204c371881681870b2453580c315690ede0c3816a80c3122c0304139834e061c0b58097030202746a2813908661be469780ec8273061c0b58097030204a4237846d013a35141ce80ef1a5e0c942888d6102710e762188daa86930edc48a43378fd61ffc004420b863a21e2102c2050a61064610581908437086c0c840118022064219ac9b703210c4e51c819085e31f1c0c842a186260642116c22d03210a7e2238190853728b40c841f983f2064212cce05032108ee4b78190846336a40c841fb8b7e06420f9c56f032107c611d819083bf08c40c841b183f606420d7c2a1032105d614f819082cb14b40c840698a520642031c1291a2100264ce803d12ee018c3fd8009069a20fc036834b1b1900264e6803d00121e844bb80630ff624fc68f883f030e17ac4e3816b19ae0d3c2418891064a160c4698e2c80c70cd40c880090f4227344ce803d068225dc245818b00c624fc02b8165061a0ac441f829f02c60964448832d08ba119431786310c3a27a4313829b05e205d404580f301da0fdc0298069135a35141ce89c7039615f4174406382420c8c03182b882cb23ec24580090f4227344ce803d068225dc49f8057107e058c290889080af0e5c1a94009933a00f44bb80c1066e20fc00487fb09160d3c32b834d127e0ac42c182ad11a60adc6094009866e20fc06089cd066a267401e834112ee1c6c38e831b069223ec32b835b0c7218ec31e86230c56186c28b85f9069a24fc08b82b119b60cac178832d08ba162c2c481f303e206bc0d6848f02ca04dc00480570af606c417481df0b510d2619b834f107d0cde06089cd133a00f44bb8d1f127e1a743fd806d0696195a06bc337000d018e03180d6855308141544335933a25dc19a82050692001a25dc5df099112d613a81f6895b37541b044ab98f62cb41728bd689131ca43d8805d0fbd08961128bc5179e0b145e343078642165a008c011060d007e008801e88ff004425640b1802202c21a9c01106a50a36008828c816700440594439802210e2107c011041d115600884c481b3004406c420980220822030c01100c10c4e0088312888f00443df44038022133a148c0110521046e008811a8137004404d41238022048a1ffc0111c910f8e008885687bf0044284438780220e1a1e8c0111b0d0e5e0088d1286d700442a5432180220c821b0c01109790bd60b183de847f1b841878319063a1f5a0bbc8e713022644201899c824b00446bb84df06620494298852f0b3a08fc189819b07a60b5c42e84f307da26ac0a2811302d6226c2b0817d0d6a058c0bb85e50c5a0cb4158826906961c9414c828311cd049600884df0a6214bc2ce831305760adc092885c84270bd41b082d904250d865cc82e516a50d7e1af83e306d50d7e5868b0f05822c2217ac3971629)) (q (ReplayFast.packedGroup 6 0x29c1fb80f1914e0c842b940a7914e0fdc0518239003609ac05380f301e209ec0c58053066e1ad401f8115134225741938d1f0f5e2634241893f002210941ab40a78d6a029c0b9801b007e05e44d0895d1c5e07ec4cc83370bd60d2c49f426b914e0fdc2038279014e0a2c01f826a8517101c1fb80a30b62209213cc3f10b6209ae2d5899484c3098420f841b105d098639b84190e7909560a9818c8147028c2dc4251890612f406c4247900600fc43b423d8316212a117c22f1322102c3c0422f883e101c3be420d81ea102c03641f3938a10243d2417b82f205ec0dbc0d307fa03d20bdcd91080e261a0bcc0091b2226320b9c177024300fc36c4113848e00fc35a40f5907200fc4c840d3906600fc4c5406d8e7600fc3c0405f8756280a01fc12100be069c089803f01ea058c0b9801b066205ec06980b702f207cc2b6827d00da1f3c3de8731063227420bcc069053e13c41c482fd09f1034e0bd8121022600fc07a805f0036034c2e1830b02f206dc4dc82ff03df0fcc1b04179824200fc07a805f02c6006c198806d07361f3c04a87f881a7048401f80f501a6017c0b1801b03de01b43e787f902f21fca0f7c17b024200fc07a805f003607bc0db848307c507be090805f007e03d400d81ef090606da0fecadd15e60b3457f41ef84fa05ec090805f034e044c01f80f501a6058c00d81b7064213942ce81ef0ada0c040fb88c71ba222020f7c853111605e444241b7836e0a0c3e784a911f106de3de84a9111d05ee09080d30b6200fc02f801b066e1c5403682830289048634e811382e60d4401fc121034e120c1a580f5022609a40f78321035e0a4450a89b905e215cc432835d007e09ac0cc4121869603d402f81130036069c4a584a90fb6122c1348321035e09541f140f58b5e034e07a805f0036048400480d300da16b4145834b11f9034e090800901a62262090c12101a6006c02f806d01ea0d2c3e68163066205ec1cd89d1011611dc6c9872e82f7006c06983190f75048602f80d3003604840db84a902f603d20dbc0f5069623da090c0f501a604840bdc34b11de1f32090c48307c603d402f834b10a201d42f486610bca145c316827d02c60cc42bc83211a4e0a342b9856d0866146c197812105060944443888303122222090c33111fa098447840f581a6017c089801b0fb212a44a481ef04d1034e089812101a6122c1f1826881a705ec07a818b01a605860a5816a81eb044c090817b10c60c2c2bc805f02c60cc43b6829306b612ec1cd863b0c7a117c233808b011e140c4f4894704d21d4c35c89451286104402e820d073233e44a440d38242017c0b18113094a062c0b081a7129e1be407a83130f7225144a1842b093e251c1bf83c101a505ee0bd816182c200220bdc46909ae14141b041618242044c32a412182420c8c04981610d6603f415c818b08d2135c07e848b077a0eb47134161864638a4191809302c204841848275008a09e40bd807f06d505ee0b083230242024c2e9830904de06dc13a801b057207f416b818b042e0a7c14a416181260c8c090848b024e0c240228d510b39049e24583050576041c15c818b01260c8c24583b5074e1672049c3230242122c049411985fa09ea02fc1130232017c49b41198b5e044c49a805f8d3a044c0b9801b0662017c3f08935022a0c6c0d389790b5a00241a588e110d60a0c1ad8639017e05ec6fc86f9041225b202fc5af0226006c19887e3126e225c23e831b0696238c436811505060d6c31c863d017e17e46fc813712e2017c269896682270584093811902260bbc00d85af0fc611f40f78975092a19a40818e0b0bb217e42bc85030cfa1e6c224865306c6367c1fb83d48443120c2da4161824e04641988113034e006c2d7848b10da0c841f1846909ca05843bb82930a1e19dc11786390c7e123c4718a090bfa12840d789710796259a093c119112e044a08cc01b0662155a089c1190036044c0938d1f0ff9049e08c816300360ac419880750bca18b41964119803625e408987e1061a0464093897305de05740f7c48313720d84192860c8227069c00d8331022625e42d68009091621ac19083e30b3a15e427281610eea0a4c2878677045e18ec24788e10a2e16a40d786c082c3062c37c816b02960662089c01b1a3e05cc0f7801b05620c3417782b7022609f44a8818b02c22e220f7c2ef06a105860c5816b0baa041c0a584ca82bb16b4004411380360c3408c83310975024e0b0816702b9006e00d89150226228c00d80930d3a1f4a097c27906d9044e00d80930fa6088401e885b0916044c40a8915066224240d3869d1206046419083e3025e06bc2b68afd1a8a1d9c14984ba825f006c0898815122a024c3e9869d12060464484885b0662236414184ba8127006c48a8315034e006c497812f03de0d24481891502262054198890900ea38f42f282d504fa145c19080931236134c3cd89250af208f448f8243885a36aa11ec01b02262054198849f1b1216a43b3851b0ae9024e097801b03de0d240898815122a0cc448480750bce17e411e83210bd2198471e827d0a8a045434b87671a4e0cd4492891f03120f840498612847b006c0f789030226205408a812f048608f20f7c01b0226205448a833106962364484885b063e0a0c71e41138036044c1a689028227006c48a80230fa6) (ReplayFast.packedGroup 6 0xb3431240f9834635bc58a40f590021ecc17a886681cf082c19b4099881e2602038c18d06bd015e5cc848517110146085836b17be046a025c04b02aa001411c88a700ae02640a2807100a213c2057c36d019101c605787250a360d3409080e7050e01c2073c9a1133202d419b40af8b0e38a2038c34d02421c9400d869d00e1026602581550a5e006c12088a709060a84092859d07ce13d444f8167028a34dc07c407180e20c743f685ab0fd101c66348c3b04ba305202bc04b0036001439282390482229c1348057090604940b3810d028a08fc1a88285012e032202bc05715fa006c15b82bc80af006c66b8afd044a1f142cb8e29049e08fc6ad86488097026457e88a7048200140258057013201c40f98591015e05142c181f6815f02bc22883d4815f039c0b5407183e6164419181450f3e07dc35280af00e22bf2057c6a5036636bc57e409980ae012c12088a70a3616544218989091602bc0a2809902ce33940d981988133165424589890036026400483370f5e03d405a89a081eb0d3409040af80ae0286305859480af001445384d50b1e35742c9852f015e09a439283510142061402b8143028902be17f885d054102861a68dfa81330264255855d165e32041728bd8813315842af822f015d012e0a280050472229c28d801b06621c9405080ff00960264004899f12b6209c07a81630a4209a419187e9022a02d40988ceb132e26043e0842f03360e1c05e807e80971c941a6832504d2061433d848b00ae012c0a1c9d9019103fe090834d064a122c08e80570d2a07bc21e40a1814204840a280a1000a1c9428d801b066202644cf895b104e058c290826906461fa417f80b5132e120c37f84ac816b006c198857d093a063a04cc72507ee0c2c04c85ab12be02d4067c32306a102d6415816307ee006c3f685f30c52253424b81010f5e1f041e98d768133257404c86b4814302841a68324814319ec245811d07d502664d0849900360cc40b185f30a421fac1918268810f194c31984b0800b00140438099029615fa04cc0b5118e051400288a7048202640b38198813302d4043800506960a842c985a710b9021e05a808702ca13c2043c005016a059c0b28239114e021c1a5834f06c22bf427984f516661d0c70f827a810f006c05a88c7000a0f1c05082390482229c07e82250f8a0a8427a834b0132070c1528029010e32b41608c988133006c42383a5036a38a467281451a5e08fc0e68648800b02d40b2834b06c205ac00284f509ee08042784005816a0594463834b056e05ac1b0834f014208e412088a7003609ec0bc81c709e210e422a8e2715fa11bc1b883d301fe02640a180c9029200140674179856e13cc10f83d301c205e471382551c51087e00d821f0b1e02a2117cccd05ca2d1210fc01b056e26aa106c1f70289046608c8b1f180a0b745f6411982322d1c16d8b3a82330b641728cae81e301a427840b5816a01a4078856309e2087c078820d02d60d3c11c88a702f2046210fc21f0316087c05a80f100d20d3c12a88c506c1087e106816a82330464192421d806235ec697420d816a01a4078820d0afe043457e83fe841b158c27841fb806206cc0a58d7a819f31741668b2c800b0304067818d029e0012078c0f10169050e5468bcb17ae3004601813d80f20a9a05ac0b5028604f4050824103e6006c054816701e507ce2c88858816b050c09e80a10482006c05a88068287050c6cd821f02860ebc42c41438286120c42c414395fa2164421846b02862c8a0dbc2fd064905e6070818c8287347421f413d86960ada054c0a9180a2f941688b1e815302a464d82cd168d03ce5ab8b8d059e2eb205ac01b02ce26aa053c0a7133d02be600855f17ad02a616782e51669029e00d895b0fd224f42f589968143050c05780a1069e034a050c0a9015e029c01f80a107ee231c004841d081602d41068421105902d605a85ad138502a60a180af014202a43c940af8286029c05080f3015e107c09e88c70b5e07ca09ec40908360fdc453813d0b66268a057c0f3028602841fb88a7036e05e405080a9918e0322020c67b030a02bc0548040836f06dc46381fb0f1a101c3c441fb883210043cc41b78f2210043c340f3869e050c053803f014203cc130842107661ce2079c143014e00fc46380f282870fdc0a1868902860f1c05083f7114e05e62d9813c8287029c01f80a1028605e4208834f105905e605080a702860d3c0364143882a103410e40a78142029c0a18d67082a0a720a1c0a102f2004a053c0a10026231c1fb88a713161dec2d982648027028c00982c28147028c3c084170011028e20a84130f05004e05180a70842004c4c640a7845e0dd43c140a38012262c210822e8143229c05380a10146262c463842502ee267c00d8e2f047a256c4cb87e90bd60d2c49e40a3814e02841fb88a7007e028c4198841118e0572050c0a707ee229c1e38143007e07ec004840f01460fdc0db80a1105907ee1fb88a70b66229c1fb80a7028600fc051882d07f20e0c07a4143814e07ec0a18981081e0e0c00441fb814e0fdc0bc800907fa02844c8417987ee229c2d940a787ee229c05180a7081a05e42b981fb0a220e0c0a141fb807e16bc288883082f3103420983fb07ee05e401f882f014220ea0bcc40d08260fdc6c880a1130503ce2d78836814f))) (q (q (ReplayFast.packedGroup 6 0x1a64490892b06de0c8427840cb818e1da402580230faa19f42fc857710bd031e025806580361a8a00ec01d0036001c24d801b0fa2246404a891107f601544098187120e0cf437c8181121a10cc03285b913d6096202ac5f3120d007602a801d0316027400d8007123216841d4848b0d3a025448689010b06244442a8433035a211202ac01d0046012a00ec0550039027646c809d11a9012e2d788170096249c269891d121611ec04a8769011e108c490879d174e236c33c834b017e1804482408f9402023c1f6409588563764500808f825a083a025c01b0096248404788db012a1da4218890b084e08c204ac09508120a246a385fb0496036c495891d00a6232a047c01b0642242c21382f08097125c1fd804b011e1da400e87d50ca6242c1578678818710cc2d9404b8096192c48540b786aa001a056c21108c1028623c84b0811302b410d4083872e056c23f82f906a5020618682aa80d703044e586051ac5018e1148d0304750186095875a80671c4c2d081e8804300cc0108061018e2772019c0c30065018603082c9004101861648088809b0b8415e816700c2013403082e1057a059c5af406185c20af40b382db05822e42026c2c516a1012e05f86790bd219841dc845b141d01162d5882a800b1f0421a8458800702842cb40018002230c02580cd01e1000602580690006000427a83608003012c0788045000600040308005047209046ae8167169a2d64539813d16b901164538001048201840b38b4e8007012c19082410002000c030816716b1000e27d8061009a0114453824109f607dc001804b046613ec0308069114e15cc21c8361071a0872022c0450616012c0348061048e000c11984fb020208e44538573087211541b083f7071a0f8c57e83d100fe022c08a80f4808b000c27d8d970b39000e27d8002805f079c0fb814b0649000e04180608003000c000804509f6012c034836107fe06dc0e3401596ee0b3c5bf4003808a067c000c00100c6018402280030096131c45388c7056a01ac2fb86710101000e03180610096231c15a8045098e151411c802f002a13a427f868f0d2207fc2f88d4119aa2a9c0018ada802b000400a8060805f018c01785f70ce200040308045098e0206025854509fe13a400ac005002a06fa000c0630096018446382b5008a131c11c88a7000202da023cd2f1a6e011a000c4c70d1e1a4432385f1005e350466a806b15362a9c00084ed010102de025854509fe13a414f4083800a01341a8406b805e350455940638096018446382b5008a13ec00282390482229c0ee81cb00c630640f381f7181a2a542c8814b006201e419286a503f601ac24680c10105018e03188b3002a04a2022c0610096001412088a7016e032c069804500c6005409487cb148a076451941298062350c0c84045803604a409c82cf1912317c3cf81db008a28ea09ccc8105e6076c3cf8a61008b00c40228d4281a702dc06580050472229c00d80d302720b3c62c8c8119a6094c1c0413981a602dc0658239114e327c5608c5f188a1344014807902723352094c2c105b6327a069c0b70196018402588c70472229c00d82b501a604a41608ac1192a317c6228079005e04e62f78367193904a66328cab1592312c01780790bde07fc2cd8cb2802b013c082800b802a002c227848b0221034e05b8061000a034c17e81ba81a7012c002829f15fa06e422785828197012c27a829e816f08e445380cd01962adc05b8a9c819b0c8402540cb8096151411c88a70196307461f807918fe097427785190b96064a065c239019602de0e280b7000a0e02065c04b00d2151411c8c1100f230dc12985190b36181c1b0863709d214ea05bc24f04ae315a026c04b118e08e44538167016e15cc0268afd038d02de14f804a80c302dc0308afc80c716443cf4061819622ec02588c7114e0a7c2828063023a01843a183f307122962031c8a70096231c065829f00c6120c192819080c71414241812900c637542b98139086d032e02580b7118e001445380cb019a05aa065c0b70196034c0b540cb81960fdc08ac5af007e012c463800500360cc44088837092e04c43d5831b0ca61a14320835b05062012065c0b70096231c0028241114e032c066803f01a616bc41b811502631a741a84115807e006c0c6820906a220f41fd89ab0b1e0bf4246880481a700fc0258579118e001428d801b0662203c42080d3093e16a435f8641022a062c34e873b12c2206208ac04b007e210446380d3093e15e428d83310b521afc3208005101e006c3d4831b06b60a0c12340cd8af2146c00d8331022a209c069895b133e347c24f893d0b521a7406686b6822b04544c784971056257c1a8869d031a1fb410483450be504562bc851b06a21a740c681311036237c3ee8955022a11f41048957012a178c1dc413189320cc42d486bd0bfa1adc05f818d026201d43e4864b012a08243f341318932208c3d3847d0ca60ee4206882509a6208206ac01b06620932065c241016e006c065835e819b02fc03a87e88197229c025858f0ae5031e06680c713a5030e06580c2806729ac06a8032824b07340f28644816f02dc02588c70482229c00d80f9030e1e6c1f183210ae605fc292411b87ea10da05bc04b00d20014120801b057a0f8c05b835105fa115207fc4e101fe2ca41678b3081ff) (ReplayFast.packedGroup 6 0x6c198811d0b060614070867b011627ac10b827d01260564080810b020e02c403b82b500560f34238837d14020fdc21b808300ae031446f893310ce255c4ac81ad004e369c4aa40c58b5e0f0c4ba40579246015a041c3cd0202006c04180c500ae1dfc2d780810edd031600d80c501960ac449d89390cd604d2065c10100360cc417580cb0c3e21ec43a866d0db5031600d83310b5e0f0c447894b0562032a041c68b0f1501de0d38067000200dc1218dcc805702c4080800113d6022c1858579056a15ac21b8391077604ac1be80770056020c4bc886b07ca1dd449a88e112e603146d381ad004d020e080801b010621dc446886309360202041c10100360cc406588bd056225244a384410936369c041865d0652186c06d82ec8197285c0658a87079e2f8a049c031030a0582041c4a31b4e0f04249402b803625a4443894511a20ac45da8c23152e065c01540678062019c0a78141034e000402880370b1e0c8c2458185028a04841a8808304de09cc238801306ee04dc426838907b2138c1b04083896a085a033c051006200dc03382ad005e05aa033c16b006e00c42c78323005e052c106848b0b050146028818b02d5014601b80310646122c017808306a100c6234803709ae00c46a2858680630a4401b846909ae00c43fa8a150b0d00c60188469006e135c0498051055a09cc1a7840306c2161c279810d07ea05cc21e821e80a300dc23484d700ce01441034067840a0002028c48b08d2024c00d805102ce0b5c0e0805f824a0512028c48b02ae057c0288bb1034e06c2018c037091600c409f8469113e11340338580806300dc2e9801b06be00c409d8037089a11a202ec1c9028627c202ac1ad04d100de35982b700aa00dc245801b057a04a40a781850316017c1f181450242032402e818913020f242d58982825300dc00d80f900ab122c2cc86b3000604a40a5810b02ce03f401b81a700023564245801b07c6032402a8189034219d202ac05501e504a60a5810b020e059c0d386b30916020c0948350806f38a40c88107006d0646714848b0b2a136c1b0816b0282217201fc03f115204ba0c7c33713422574004801b0afa17ac07389410d5e0d3435a418987be210a0c0c4e30b0d05e6199816d912e18d20adc33b0e0105564ae89a1067600f2061c0c3120e0cf448c414d923216ac48a414981da2132042cb4b16ca0b3c5ba4079900a00fc43d4029818207c40ef8001175e2dec53f8b5b16e2034403c80290396091c4f085ef0bea0efc67e8aef010a038c2098ba881af30943e1854701ae2d6a068cbaf14fe2d6c18b8b708177059c6728a5b0175015602a80d113e227b40a1c2cf13f9033650581e1019904f66588ac905f632aa09cc5c5003504de21e843b07420f6209aca231bce04041b18d208133104c04c40cb941a301c06581eb17e205343cf4133826604d465082cd169104d617282cf166d04ce6058b2105a22f9a097c7e9007e1ea204fc0ed06da027c399803f0eb1017e02f83ab147a0b944f24037806e380c4c48595029a044201ec01d007903860868da08083038467f402f8afe052c020810b02ce041c2658ce90126163c0998145019204bc0174133825a15b2098c207025b069c0004041834e15fc08a81450082052c04980fd03e2059c08a858f003609bc5c7812104d20ac44af895b0b562572095c6a90775045e08b864e825305d426540578ee21dac02b80650f0a17ac3bf83250906032437f860d06c1015e3c2876b0ee2015c0c28d1f0e69015e3b5877105621e1419d80570e8e0c3c00381290c3206ac25741298c4618ac09480d50e6904a61a78a4f0eb1047e00d83310636040c173411581a606bc00380f5803a03c619f80c281b7036c60881c91455036e0f181cb1425035e0f181cb1441015e02b878481a7069c0d740cd83aa07ac4ff40cb977e301c0eb8a0c818f266c4af822b1055030e1a183388173183c2af849080d701ac244408d8682023204ec09d130a0cec4a9409d86820ccc4b340958fda1e9c3eb8d1f0fb9023619987e280d71d14518886880cb139c39540578af215f405c4055950229cc1678a76809b013402b404b88c6203c0488838804701ac302873e803b0074025801b122a008c3e8847d011a204c032867d0bf20254486805b00aa24441a683211202045c09b81330616040470d816d02fe0fd202ac04b00461f4400e8095121a016c48a80650d0a174433c865b1232126402a809d01221114202818906c60a0470a40958096023440980230fa2025408b834d1201025602589150036170c18580650cfa17e401187d108fa04d40808170811b012c01187d10186019602589151232126401187d1003a1284329890d0812134c488402380aa008c098405580962454025834f1026246400d8007003a012c24c834b120e2404190833d0c020bc405f890f0cf2047c250891109a6243200ec04b003a204c032808c803b012c046801d012a244200ec04b1232015400e890e80ab012c00d8007011a241c19e8334803b012c48a89190036001c2d2808d07f600744898d4500aa1f42061c679017e01d4483401d8036001c2d0804b122a023400e83a90546030c486408d8ec2012e025892f0096006c06b89088097012c011808d064a0d34025408d8b5e012c1a689050096008c3ea847d018e1da404680cb174e)) (q (ReplayFast.packedGroup 6 0x2c2c78001004e0034192857f036e0ab40a2834d024200441fb822d01d6009419b8009105226843a5895c804b30942aa802880230014013857f055a0c941a68121028a06dc005858f00020c2c02380df01ba0ddc008807700b90046090802500220674059817a804b00340b9804d02d50056006843f087a12f4699838901b1002e005800502ce0004013800d0afe0ab402b822d01c60052005c03f000a009c00d8325055a0be402b80eb01f10016006801b034e0004002800b042e009c2cb88470df205d42cc8031090603ac0718183006e020c109400b800a069c000800d042e002c1568027108e0d2c1a78067006d002e1838005800a170c00283210b3a001402181a70002009c37c8025006a0ad403983211c3603f408080d30a8a15e4006801b08da11cc241800b00a2365c1a8823f01760f7421c81d1097e015402c8a4714822754502802f1449016600d823f066201ac39680610e82126c45b80810dbe16bc43240559a761f0c27585150a721a8434f8cf503ea33c433984fd098201543a682b280ab29044ea836506d1014603d81be806b00940218005034e1be402882b7004e0d3401a405181a6069c37c8545004e006c2e1832100a20d340384051834e009c039859d09060914000800d003608fc03e82710c8a015402886dd070210a409e405580360fbc1af4025808600140d386f9004e015402f806f004a170c0394025834e05ac0008de501a61be4013800d00360c841a685c302fe386c11f807f03fa0944012806500b201f4028864514161b74214407d837a01ee25b84f080b30e0404887b6804b003400d81a7047e09c40fe807b004a0e040e7874904be016c524402580b21dfc08182d314de279c0128b3c80b301641a38a05059a28d2037c34d056d017e0d38043000a015437c8027006901562e180011b990146006801b04e207f412d8644800b069c0218001000a00fc02883ef00be0edc075805480bf069c0218005007e0ab2028c00502d500fe0138175069e00d60c6816a800b069c02180270036059c002817506960d3c064823f006e100c0a8810f00dd00160b38027000a33942c384b709ae05140df82be800b059c0d38043000211442c2836107ce0ab41ec803f006a0012021c00d026100be1e780ac801b00bc013800d012e07b400d82690086002419b87af020601444d085eb12b9014623e801b066205b415887571b860caa021c097001a009c017826903da006c198805111ba05b42d685b10562010c3fe4051812e0034013802f04d207b400d8331014e1ebc2d587ed12be0ac4021c32b0c5e17e4050403784d2006c09080a7022616ac01b81d3018d00be013800d005e296c17b402f834e025c1a68027001a08d400081df003600bc17c8043026603fc2ad805c8087069c04b834d0242009c006800103be163c05c8050805f069c04b834d0242009c00682350002077c00d802f057a2cfc16b85790ab6002435a8337133227e44ae402f86960262006c00d069e0d2c13a8277012e006c01384830dfe0d8415b8dfb024209a40178095062215fc37f83610906009c0d3823503be006c201889f05ae19140a281cd00861ac2017c483034e06c404b82350002077c0b3802f08a20f4444f83d9008605143e0814901da028c304400d80be00341a6820300fa19ec110400d834e0d4417b805f012e08d40ef802709061bfc2ce89b106c20bfc1f9800d0419017e0d38097046a077c00d802709061bfc1b089eb07be13d442e82030132003404d835105fe027c0b3805f05ad027e0d381df013d026e0d383df004e080c37f8361001a27ac241885d012e077c1a6817d011602ba04ccd0d040501e603c8247093216bc43387b30be6200204bc1a70002077c049c3210ad9022e1a88187012d00f601e8085829a16c40d24055808e0d4201fc027007e059c0d3800103be05d4026805501c602945d5805d8242014202ac02719ca059c6718d2f034e000401383f50b0e11ac23784d70d3604140a2812101ae0142026c10f0212026c03f838b07a100fe01f81a702e900fe01880e301d203ac00d801501fa013200ac2a903be009c00d8325036e0be404280150e4a051412d805d15bd005600a8b4c8063069c02b803102ea165c013801b007e356c15b823f0c92051402a8724807f015c2cb81750b32121c0da80310002211c013834d007e020e67280fd04d9015e1858027064a0be417f81a7000207c402b802700360d34090806700a203cc03bc01b0ab201dc2d580c7006d01de097899f016a265a033c48313120e8c50f405781be015c01381a7000207c40c3816708ae00fe00d812100a200fc17c8119013205dc6da87c080af0624023c1a7069a04841a582ad028a07c401383d707e205ec023840307be06dc1bb80e516d9011e0d383f1069a04841eb817b06960ab40a281f1004e006c023816701ca015c1ab83770b1e135c28989ab09e60c1202bc34d0242009c00d84830b2216341b98056808f05ac0778d2f0016011a02bc14507b61f0402b8303167e26ac2ac80e70d05015e06683770d0634ea028c18f133100fe0998559015100de01f87ec8063048c0f84027804e049c15b8027806e139403381a7000200dc018858f004e04542b6402b94ca2b84576831715bd009e01380cf0061009e03381a70002014401b80310b1e0c8c18585790916) (q (ReplayFast.packedGroup 6 0xc842da4003800a000c00e8007068236ca002c0090006121c241801d000a000c241801d00220cfc00340098006121c2458483003a0024003833f006a002e0c6800c80130074002c00706820ccc4ba809d06820ccc01f896a8007000c0618006800700140018231000a000c047848704320022002c00500d2122c235832109e206dc21c40058df2024a001c48708d6000c014800f0235000e190848708d6165c001856d00d2231c1b084390c9a002a001c3210b2e0c2c243848b090600742b3800300c201cc1a680330009003e2458cff003a16440154009801e120c004400f890e120c37c848b08da0074003809d001e004c6498027076d004e00c833b12b600fc4aa4009803a11ac239848b090e0024047821900260d2c1a6870b017a06345754013890e00742358473091600240478219064a08fc030844280230d3c24588c70036080c6e380208013001c04e834106660234004897512f21254165896b1bba00d44b887771a8e102440f8087069a24da007c9590676266a004c341066625d4081808c8003000400380f10079001606387ec8003008c0068101002200141858147031200040048a1f04ce1fc4009801f1342267c3f689850aba1a64643867d072a278a004c011000a051c0c4800f00110006000800f802e004410a84f3001e00540b283d8802b08542798512801f13642894001800a051c08080110002002600484830e860bfc6fd40098072005c681837902ca00941f783d707ea003a000ca1f11ba1fc40004005820200442cc81b50b2e38a42358473090e13ec002801f11ba000600085af02b90006025800100620d3c1a6817f01921c9413488b90bae17e432d867d0012005434c4009801226bc02483f5138500060258001005a21042e0816c805b00042d886b50b8225ea00fc267002626844cf87ed130a106434586990cfa27a42fc839f00b603240188019805e257a009c017000e16942d0844b0cce19bc05f82370026063430181770d161fa4413807512b5004e018834d01920b0c134868b1302045c3f44011802e01040b2800d005a007c011810106c215e44af80130032121c20183df07e60e140a9801105fe03ea00cc82b133e26840808579130a106434587af021a00f43f680190c51004e4cf89a106c200c41a7818502fa032400987250fda0fcc34589850f5e088c3a183891c19010600b83d9004611440c0401b94b6008a00bc0070f82005c01e802d008a104c0ad899e802f00b43e0801b003e267c3f6849712be005c2f9882a802f00f400f895f069a09a4158801b03a601140218859056e013400680170082061c426404d99161524646402f8fda267c4158163051d007e022801f000d00b60278006802f010c02883df0b1e00bc229802d002e136c3558022805b010c42c87c1005a01342d885ad112a2372016ccc50a92331a00bc04310b21f040038009008a1a4c3d7801706ca0b2c5ff802d198d01460218859000e0144027804480a301442aa854919950146667854d1991013e0bc803c809b0a5c2d5867e8087010c3e0404b8ffe1ff2021c03d0906121c003817902aa056c04e8267007e267a00fc15b0109006e0238267008a1f0400d8023000e040401e815b133e38342a089850806051c006401b8d3a122c42c8045000e006c083810b0186007c1a880b10cf5007e08581070112007c1c5836a80371a746d0801b06a2062c6c783ef04ee02e410383df09b6010a023c10d004501160aa8006808710fc107403f87520b8c165403b80220d82000c001016d00de0008392806b00040314033800200ca018c0010d4500be00086ac8057000413f402980020a6a013c00103f100960008226804700040b840218002092200dc00102d1005620f88ac80230e34238804f09f10036000816e8017387421b40078002001a002c039034100060008027001a0484008882712b60054002803704d204e406a8dc50041001600a800100220024096800b000a0d2c14c801b05fe02e426d859310ba0d8200dc00b18ce15246344015800200340088027025e006400d4011800200340908027003600540088019863a0512008c00d002200040908023004e00540b180050036253431487af0202139422b40118002048402286b4801b009c0028001032a006c198834d04d2006400887af004a0054011810306220ac400682e6804b11d40008005032a006c0b687ff0562040c1f4811e80230064000834d04d20d3c013801b011600940b687ff061a0ac4008861f00410096013801b002a004430f802306220ac401040238002388200ac0011be9004607b85fd0002032437f8483004e006c23e8ca90eae337c3e0810100a605ac0cd8011002a0d8200cc34d004e001400c84830dfe00ec0d44021800a065400d833105d20b9c2bc84b2803300040048269000a065400d80a702da23742d682b10ffa047c006c10308f2187c07b875680030014006826300010036190800c8023001400580c119fe0082006c56d001700140d381f0800b069c0068001042e0014013800d0016151419080d3034e000437c8325036e0bfc1a6818d01a200441ee84d3011e01cc0b583f700f21f0c61284eb0a2a14e434f8d07004a177401180191b160fac2418110804b036c5a6402395c62b7c5708a650cb2276a008c0bd00561c2c01185af009601b2005c1a7000a) (ReplayFast.packedGroup 3 0x800500060074006830b001e0c94008859500160d342b681b709ca1b0c34a8afd053e0e1401d86b103ee008c0808007013a00243d988010bc2219a008c58f07c5003e1ff800d000a163c2b6804715f9003600180aa800b0014005c0f5000d001600280030642167419186f9069a002a002c007003a003c002800c801f000c19084e50b290036004887b0676219a004c341066621b2002c01d0006045419080050b060034004800f058e0b7c0e58b8f19ae2c4a007c01d00060c8408a859d000a160c006800916b2075c01b89ec801b04540c2835080132d2c16382df16ca335c58540058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19807 : (runProg 6 (evenMask 217) (s19807,get4 s19807 0) p19807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h81 h84 h90 h96 h112 h119 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u123 123) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3262 u111 111) u119 119) u123 123) 127) u128 128)
  have u31 := (R u95 Z1572 95)
  have u110 := (R u125 (R u109 Z2316 109) 125)
  have u105 := (R u125 (R u109 Z2323 109) 125)
  have u101 := (R u125 (R u109 Z2325 109) 125)
  have u77 := (R u125 (R u109 Z2327 109) 125)
  have u61 := (R u125 Z3105 125)
  have u121 := (R u127 (R u125 (R u109 Z3143 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3145 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3147 109) 125) 127)
  have good : Claims4 f s19807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5198 u84 84) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1093 u81 81) u93 93) u117 117),Z6781,(R (R (R Z1093 u81 81) u93 93) u117 117),(R (R (R Z1093 u81 81) u93 93) u117 117)⟩,⟨Z2054,Z7474,Z2054,Z2054⟩,Z3517⟩,⟨⟨(R Z268 u14 14),(R Z5384 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1204,(R (R Z6930 u16 16) u70 70),Z1204,Z1204⟩,⟨(R u107 Z2270 107),Z7680,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3762⟩,⟨⟨Z459,(R (R Z5588 u90 90) u96 96),Z459,Z459⟩,⟨Z1394,Z7128,Z1394,Z1394⟩,(R Z2653 u60 60),(R Z4568 u96 96)⟩,⟨⟨(R u95 Z767 95),(R (R Z5756 u96 96) u112 112),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u43 Z1802 43),(R Z7333 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2971,(R (R Z4863 u96 96) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5268 u96 96),Z35,Z35⟩,⟨Z1109,Z6802,Z1109,Z1109⟩,⟨Z2076,Z7513,Z2076,Z2076⟩,Z3570⟩,⟨⟨Z333,(R (R Z5438 u90 90) u112 112),Z333,Z333⟩,⟨Z1231,(R Z6960 u70 70),Z1231,Z1231⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7728,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3821⟩,⟨⟨(R u107 Z548 107),(R (R Z5630 u90 90) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1439 u60 60),Z7198,(R Z1439 u60 60),(R Z1439 u60 60)⟩,Z2756,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z908,(R (R Z5784 u96 96) u126 126),Z908,Z908⟩,⟨Z1864,(R (R Z7367 u16 16) u119 119),Z1864,Z1864⟩,(R u64 Z3171 64),(R Z4894 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5305 u112 112) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,Z6841,Z1139,Z1139⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7574,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3619⟩,⟨⟨Z353,(R Z5479 u126 126),Z353,Z353⟩,⟨Z1309,(R Z6987 u70 70),Z1309,Z1309⟩,⟨(R u49 Z2523 49),(R Z7788 u119 119),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3881⟩,⟨⟨Z597,(R (R Z5670 u96 96) u126 126),Z597,Z597⟩,⟨Z1532,Z7255,Z1532,Z1532⟩,(R Z2812 u63 63),(R Z4785 u84 84)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z5843 u112 112),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u45 Z1892 45),(R Z7408 u119 119),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3337,(R Z4956 u96 96)⟩⟩,⟨⟨⟨Z172,(R (R Z5353 u84 84) u96 96),Z172,Z172⟩,⟨Z1167,Z6876,Z1167,Z1167⟩,⟨(R u43 Z2216 43),Z7641,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3684⟩,⟨⟨Z388,(R (R Z5537 u93 93) u112 112),Z388,Z388⟩,⟨Z1325,(R Z7054 u16 16),Z1325,Z1325⟩,(R u113 Z2555 113),(R Z4384 u96 96)⟩,⟨⟨Z617,(R Z5718 u93 93),Z617,Z617⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7307 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u64 Z2860 64),(R (R Z4828 u90 90) u96 96)⟩,⟨⟨Z1004,Z6742,Z1004,Z1004⟩,⟨Z2017,Z7435,Z2017,Z2017⟩,Z3439,(R (R Z5007 u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5217 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1097,Z6787,Z1097,Z1097⟩,⟨Z2058,(R Z7480 u119 119),Z2058,Z2058⟩,Z3536⟩,⟨⟨(R Z273 u14 14),(R (R Z5398 u84 84) u112 112),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1209,(R Z6936 u70 70),Z1209,Z1209⟩,⟨(R u107 Z2277 107),Z7692,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3769⟩,⟨⟨(R u78 Z492 78),(R (R (R Z5603 u90 90) u93 93) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1410 u123 123),(R Z7173 u16 16),(R Z1410 u123 123),(R Z1410 u123 123)⟩,(R u124 Z2662 124),(R Z4604 u112 112)⟩,⟨⟨Z808,(R Z5762 u96 96),Z808,Z808⟩,⟨(R u107 Z1827 107),(R Z7343 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u43 Z3015 43),Z4869⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5273 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,Z6812,Z1113,Z1113⟩,⟨Z2082,Z7525,Z2082,Z2082⟩,Z3582⟩,⟨⟨Z340,(R Z5452 u126 126),Z340,Z340⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z6965 u70 70),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨(R u49 Z2490 49),Z7739,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3845⟩,⟨⟨(R u107 Z557 107),(R (R Z5638 u90 90) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1483,Z7227,Z1483,Z1483⟩,Z2773,(R Z4740 u93 93)⟩,⟨⟨(R (R (R Z933 u81 81) u84 84) u90 90),(R Z5797 u112 112),(R (R (R Z933 u81 81) u84 84) u90 90),(R (R (R Z933 u81 81) u84 84) u90 90)⟩,⟨Z1876,(R Z7384 u16 16),Z1876,Z1876⟩,(R Z3183 u61 61),(R Z4932 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5325 u84 84) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1146 u70 70),(R Z6845 u119 119),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2177,Z7588,Z2177,Z2177⟩,Z3637⟩,⟨⟨Z359,(R Z5492 u126 126),Z359,Z359⟩,⟨Z1313,(R Z6996 u70 70),Z1313,Z1313⟩,⟨(R u49 Z2527 49),Z7833,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z4044 u126 126)⟩,⟨⟨Z604,(R Z5693 u112 112),Z604,Z604⟩,⟨(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),Z7288,(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126)⟩,(R u64 Z2842 64),(R Z4790 u84 84)⟩,⟨⟨Z992,(R (R Z5855 u112 112) u126 126),Z992,Z992⟩,⟨Z1955,Z7414,Z1955,Z1955⟩,Z3378,(R Z4969 u96 96)⟩⟩,⟨⟨⟨Z185,(R (R Z5364 u84 84) u93 93),Z185,Z185⟩,⟨Z1175,(R Z6892 u70 70),Z1175,Z1175⟩,⟨(R u43 Z2224 43),(R Z7649 u119 119),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3708⟩,⟨⟨Z398,(R Z5544 u96 96),Z398,Z398⟩,⟨Z1329,(R Z7059 u16 16),Z1329,Z1329⟩,Z2575,(R Z4444 u90 90)⟩,⟨⟨(R u78 (R (R Z718 u70 70) u77 77) 78),(R (R Z5727 u93 93) u112 112),(R u78 (R (R Z718 u70 70) u77 77) 78),(R u78 (R (R Z718 u70 70) u77 77) 78)⟩,⟨Z1756,(R Z7311 u16 16),Z1756,Z1756⟩,Z2885,(R (R Z4836 u90 90) u126 126)⟩,⟨⟨Z1008,Z6758,Z1008,Z1008⟩,⟨Z2022,Z7442,Z2022,Z2022⟩,Z3464,(R (R Z5016 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5233 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,Z6791,Z1101,Z1101⟩,⟨Z2062,Z7496,Z2062,Z2062⟩,Z3545⟩,⟨⟨Z310,(R (R Z5408 u84 84) u112 112),Z310,Z310⟩,⟨Z1215,(R Z6942 u70 70),Z1215,Z1215⟩,⟨(R u45 Z2310 45),Z7700,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3794⟩,⟨⟨(R Z509 u90 90),(R (R Z5610 u90 90) u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1416,(R Z7179 u16 16),Z1416,Z1416⟩,(R u124 Z2671 124),(R Z4644 u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5769 u96 96) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R Z7351 u16 16),Z1837,Z1837⟩,(R u124 Z3094 124),Z4876⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5283 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1123,Z6823,Z1123,Z1123⟩,⟨Z2091,Z7534,Z2091,Z2091⟩,Z3595⟩,⟨⟨Z344,(R Z5464 u96 96),Z344,Z344⟩,⟨Z1255,(R Z6973 u70 70),Z1255,Z1255⟩,⟨(R u49 Z2495 49),Z7759,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3861⟩,⟨⟨(R Z586 u16 16),(R (R Z5648 u90 90) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1519,Z7236,Z1519,Z1519⟩,(R (R Z2782 u117 117) u126 126),(R Z4749 u126 126)⟩,⟨⟨Z958,(R Z5812 u126 126),Z958,Z958⟩,⟨Z1882,(R (R Z7392 u16 16) u119 119),Z1882,Z1882⟩,(R u64 Z3284 64),(R (R Z4941 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5335 u84 84) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,(R Z6853 u119 119),Z1151,Z1151⟩,⟨Z2201,Z7600,Z2201,Z2201⟩,Z3654⟩,⟨⟨Z366,(R (R Z5501 u112 112) u126 126),Z366,Z366⟩,⟨Z1317,(R Z7003 u70 70),Z1317,Z1317⟩,⟨(R u49 Z2531 49),(R Z7843 u119 119),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z4216 u96 96)⟩,⟨⟨Z609,(R Z5703 u126 126),Z609,Z609⟩,⟨(R (R u95 (R Z1619 u93 93) 95) u96 96),(R Z7296 u16 16),(R (R u95 (R Z1619 u93 93) 95) u96 96),(R (R u95 (R Z1619 u93 93) 95) u96 96)⟩,(R u64 Z2848 64),(R (R Z4797 u84 84) u126 126)⟩,⟨⟨Z996,(R (R Z6715 u16 16) u70 70),Z996,Z996⟩,⟨Z1964,Z7423,Z1964,Z1964⟩,Z3399,(R (R Z4981 u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5374 u84 84) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1180,(R Z6911 u70 70),Z1180,Z1180⟩,⟨(R (R (R u107 (R Z2241 u105 105) 107) u111 111) u123 123),Z7655,(R (R (R u107 (R Z2241 u105 105) 107) u111 111) u123 123),(R (R (R u107 (R Z2241 u105 105) 107) u111 111) u123 123)⟩,Z3733⟩,⟨⟨(R Z402 u70 70),(R Z5561 u112 112),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R Z1381 u31 31),(R (R Z7065 u16 16) u119 119),(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R u49 Z2591 49),(R Z4496 u112 112)⟩,⟨⟨(R (R u78 (R (R Z722 u70 70) u77 77) 78) u110 110),(R (R Z5736 u93 93) u126 126),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u110 110),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u110 110)⟩,⟨Z1775,(R Z7316 u16 16),Z1775,Z1775⟩,(R (R Z2890 u119 119) u128 128),(R (R Z4849 u93 93) u96 96)⟩,⟨⟨Z1056,(R Z6768 u16 16),Z1056,Z1056⟩,⟨(R (R (R Z2046 u101 101) u111 111) u119 119),Z7449,(R (R (R Z2046 u101 101) u111 111) u119 119),(R (R (R Z2046 u101 101) u111 111) u119 119)⟩,Z3489,(R Z5024 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5253 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z6796,Z1105,Z1105⟩,⟨Z2066,Z7505,Z2066,Z2066⟩,Z3563⟩,⟨⟨Z329,(R Z5429 u126 126),Z329,Z329⟩,⟨Z1221,(R Z6950 u70 70),Z1221,Z1221⟩,⟨(R u45 Z2332 45),(R Z7720 u119 119),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3811⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1424,Z7190,Z1424,Z1424⟩,(R u49 Z2694 49),(R Z4688 u126 126)⟩,⟨⟨Z899,(R Z5775 u96 96),Z899,Z899⟩,⟨Z1859,(R Z7360 u16 16),Z1859,Z1859⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128),Z4885⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5293 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,Z6833,Z1130,Z1130⟩,⟨Z2098,Z7567,Z2098,Z2098⟩,Z3614⟩,⟨⟨Z348,(R (R Z5468 u96 96) u112 112),Z348,Z348⟩,⟨(R (R (R Z1304 u81 81) u90 90) u121 121),(R Z6978 u70 70),(R (R (R Z1304 u81 81) u90 90) u121 121),(R (R (R Z1304 u81 81) u90 90) u121 121)⟩,⟨(R u113 Z2509 113),Z7778,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3874⟩,⟨⟨(R Z591 u16 16),(R Z5665 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1524,Z7246,Z1524,Z1524⟩,(R Z2808 u63 63),Z4776⟩,⟨⟨Z982,(R Z5826 u126 126),Z982,Z982⟩,⟨Z1886,Z7402,Z1886,Z1886⟩,Z3322,(R Z4946 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5345 u84 84) u90 90),Z158,Z158⟩,⟨Z1158,Z6870,Z1158,Z1158⟩,⟨(R u43 Z2210 43),Z7625,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3675⟩,⟨⟨(R Z377 u16 16),(R (R Z5516 u90 90) u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1321,(R Z7007 u70 70),Z1321,Z1321⟩,(R u113 Z2551 113),(R (R Z4296 u84 84) u112 112)⟩,⟨⟨Z613,(R (R Z5711 u93 93) u96 96),Z613,Z613⟩,⟨(R u64 Z1643 64),(R Z7302 u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u64 Z2854 64),(R Z4816 u96 96)⟩,⟨⟨Z1000,(R Z6725 u70 70),Z1000,Z1000⟩,⟨(R (R (R Z1994 u70 70) u101 101) u110 110),Z7429,(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (R Z1994 u70 70) u101 101) u110 110)⟩,Z3433,(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5378 u84 84) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u95 Z1191 95),(R (R Z6922 u16 16) u70 70),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨(R u43 Z2246 43),Z7673,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3758⟩,⟨⟨Z429,(R Z5575 u126 126),Z429,Z429⟩,⟨(R u95 Z1387 95),Z7098,(R u95 Z1387 95),(R u95 Z1387 95)⟩,(R (R Z2626 u119 119) u123 123),(R (R Z4548 u93 93) u126 126)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R (R Z5745 u93 93) u112 112) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1781,(R Z7325 u16 16),Z1781,Z1781⟩,Z2946,(R Z4859 u96 96)⟩,⟨⟨Z1067,(R Z6773 u16 16),Z1067,Z1067⟩,⟨Z2050,Z7457,Z2050,Z2050⟩,Z3498,(R Z5040 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5203 u84 84) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1094 u81 81) u93 93) u117 117),Z6782,(R (R (R Z1094 u81 81) u93 93) u117 117),(R (R (R Z1094 u81 81) u93 93) u117 117)⟩,⟨Z2055,(R Z7476 u119 119),Z2055,Z2055⟩,Z3519⟩,⟨⟨(R Z269 u14 14),(R (R Z5385 u84 84) u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1206,(R Z6933 u70 70),Z1206,Z1206⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7682 u119 119),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3763⟩,⟨⟨Z475,(R (R Z5593 u90 90) u112 112),Z475,Z475⟩,⟨(R u95 Z1397 95),Z7139,(R u95 Z1397 95),(R u95 Z1397 95)⟩,(R Z2654 u60 60),(R (R Z4572 u96 96) u112 112)⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R Z5757 u96 96),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨(R u107 Z1815 107),(R Z7334 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2972 u60 60),(R Z4864 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5269 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,(R Z6803 u119 119),Z1110,Z1110⟩,⟨Z2078,Z7515,Z2078,Z2078⟩,Z3572⟩,⟨⟨Z334,(R (R Z5441 u90 90) u126 126),Z334,Z334⟩,⟨Z1237,(R Z6961 u70 70),Z1237,Z1237⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7735,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3823⟩,⟨⟨(R u107 Z551 107),(R Z5632 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1449 124),Z7200,(R u124 Z1449 124),(R u124 Z1449 124)⟩,Z2757,(R Z4716 u126 126)⟩,⟨⟨(R (R (R Z930 u81 81) u84 84) u90 90),Z5789,(R (R (R Z930 u81 81) u84 84) u90 90),(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨Z1866,(R Z7368 u16 16),Z1866,Z1866⟩,(R u64 Z3173 64),(R (R Z4896 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5308 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u70 70),Z6842,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7578,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3620⟩,⟨⟨Z354,Z5484,Z354,Z354⟩,⟨Z1310,(R Z6990 u70 70),Z1310,Z1310⟩,⟨(R u49 Z2524 49),(R Z7791 u119 119),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z4012 u96 96)⟩,⟨⟨Z599,(R Z5675 u112 112),Z599,Z599⟩,⟨Z1537,Z7263,Z1537,Z1537⟩,(R Z2813 u63 63),(R Z4787 u84 84)⟩,⟨⟨(R Z988 u81 81),(R (R Z5845 u112 112) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u45 Z1904 45),Z7411,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z3339,Z4957⟩⟩,⟨⟨⟨Z178,(R (R Z5358 u84 84) u112 112),Z178,Z178⟩,⟨(R Z1169 u31 31),Z6879,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u43 Z2218 43),Z7646,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3686⟩,⟨⟨Z389,(R (R Z5540 u93 93) u126 126),Z389,Z389⟩,⟨Z1326,(R Z7055 u16 16),Z1326,Z1326⟩,(R u113 Z2556 113),(R Z4404 u112 112)⟩,⟨⟨(R u45 Z634 45),(R (R Z5720 u93 93) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,(R Z7308 u16 16),Z1731,Z1731⟩,Z2878,(R Z4830 u90 90)⟩,⟨⟨Z1005,Z6749,Z1005,Z1005⟩,⟨Z2018,Z7437,Z2018,Z2018⟩,Z3460,(R (R Z5010 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5220 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1098,Z6788,Z1098,Z1098⟩,⟨Z2059,Z7484,Z2059,Z2059⟩,Z3538⟩,⟨⟨Z300,(R (R Z5401 u84 84) u126 126),Z300,Z300⟩,⟨Z1210,(R Z6937 u70 70),Z1210,Z1210⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7693,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3773⟩,⟨⟨(R u78 Z496 78),(R (R (R Z5606 u90 90) u93 93) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1413,(R Z7174 u16 16),Z1413,Z1413⟩,(R u124 Z2665 124),Z4608⟩,⟨⟨(R u78 Z814 78),(R (R Z5763 u96 96) u112 112),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u107 Z1828 107),(R Z7344 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u43 Z3019 43),Z4870⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5275 u96 96) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z6813,Z1114,Z1114⟩,⟨Z2085,Z7526,Z2085,Z2085⟩,Z3589⟩,⟨⟨Z341,(R (R Z5454 u93 93) u96 96),Z341,Z341⟩,⟨(R Z1251 u96 96),(R Z6967 u70 70),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R u49 Z2491 49),Z7749,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3847⟩,⟨⟨(R u107 Z558 107),(R (R Z5641 u90 90) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1488 u31 31) u61 61),Z7228,(R (R Z1488 u31 31) u61 61),(R (R Z1488 u31 31) u61 61)⟩,Z2776,(R Z4741 u96 96)⟩,⟨⟨Z936,Z5798,Z936,Z936⟩,⟨Z1877,(R (R Z7385 u16 16) u119 119),Z1877,Z1877⟩,(R u64 Z3278 64),(R Z4935 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5327 u84 84) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u70 70),Z6850,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2178,Z7592,Z2178,Z2178⟩,Z3639⟩,⟨⟨Z360,(R Z5494 u112 112),Z360,Z360⟩,⟨Z1314,(R Z6997 u70 70),Z1314,Z1314⟩,⟨(R u49 Z2528 49),(R Z7834 u119 119),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z4084 u96 96)⟩,⟨⟨Z605,(R Z5696 u126 126),Z605,Z605⟩,⟨(R u127 (R u95 Z1616 95) 127),(R Z7293 u16 16),(R u127 (R u95 Z1616 95) 127),(R u127 (R u95 Z1616 95) 127)⟩,Z2844,(R Z4791 u84 84)⟩,⟨⟨Z993,(R Z5858 u126 126),Z993,Z993⟩,⟨Z1956,Z7417,Z1956,Z1956⟩,Z3380,Z4970⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5368 u84 84) u93 93) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u95 Z1176 95),(R Z6895 u70 70),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨(R u107 Z2228 107),Z7650,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3712⟩,⟨⟨Z399,(R (R Z5546 u96 96) u112 112),Z399,Z399⟩,⟨Z1330,(R Z7062 u16 16),Z1330,Z1330⟩,(R u49 Z2576 49),(R (R Z4452 u90 90) u112 112)⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u110 110),(R (R Z5730 u93 93) u126 126),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u110 110),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u110 110)⟩,⟨Z1768,(R Z7313 u16 16),Z1768,Z1768⟩,(R (R Z2887 u119 119) u128 128),(R Z4839 u96 96)⟩,⟨⟨Z1009,Z6762,Z1009,Z1009⟩,⟨Z2029,Z7444,Z2029,Z2029⟩,Z3465,(R Z5017 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5237 u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,Z6793,Z1102,Z1102⟩,⟨Z2063,Z7501,Z2063,Z2063⟩,Z3546⟩,⟨⟨Z315,(R (R (R Z5410 u84 84) u112 112) u126 126),Z315,Z315⟩,⟨Z1218,(R Z6944 u70 70),Z1218,Z1218⟩,⟨(R (R u45 Z2312 45) u61 61),Z7703,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3795⟩,⟨⟨Z512,(R (R Z5611 u90 90) u96 96),Z512,Z512⟩,⟨Z1418,(R Z7183 u16 16),Z1418,Z1418⟩,(R Z2677 u84 84),(R Z4656 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5770 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1849,(R Z7353 u16 16),Z1849,Z1849⟩,(R u124 Z3098 124),(R Z4878 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5287 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,Z6824,Z1125,Z1125⟩,⟨Z2094,(R Z7536 u119 119),Z2094,Z2094⟩,Z3598⟩,⟨⟨Z345,(R Z5465 u96 96),Z345,Z345⟩,⟨Z1279,(R Z6975 u70 70),Z1279,Z1279⟩,⟨(R u49 Z2503 49),(R Z7760 u119 119),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3866⟩,⟨⟨(R Z587 u16 16),(R (R Z5653 u93 93) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1520,Z7238,Z1520,Z1520⟩,(R Z2783 u117 117),Z4770⟩,⟨⟨Z959,(R Z5818 u112 112),Z959,Z959⟩,⟨Z1883,Z7399,Z1883,Z1883⟩,Z3317,(R (R Z4942 u84 84) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5338 u84 84) u126 126),Z141,Z141⟩,⟨Z1152,Z6854,Z1152,Z1152⟩,⟨(R (R Z2202 u105 105) u110 110),Z7601,(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,Z3656⟩,⟨⟨Z369,(R Z5504 u126 126),Z369,Z369⟩,⟨Z1318,(R Z7004 u70 70),Z1318,Z1318⟩,⟨(R u49 Z2532 49),(R Z7846 u119 119),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4236 u112 112)⟩,⟨⟨Z610,(R (R Z5708 u93 93) u96 96),Z610,Z610⟩,⟨Z1636,(R Z7297 u16 16),Z1636,Z1636⟩,(R u64 Z2849 64),(R Z4803 u96 96)⟩,⟨⟨Z997,(R Z6719 u70 70),Z997,Z997⟩,⟨Z1981,Z7424,Z1981,Z1981⟩,Z3403,(R (R Z4986 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5375 u84 84) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u95 Z1182 95),(R (R Z6917 u16 16) u70 70),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2242,Z7656,Z2242,Z2242⟩,Z3735⟩,⟨⟨(R Z403 u70 70),(R Z5567 u112 112),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R Z1382 u31 31),Z7072,(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u113 Z2604 113),(R Z4508 u126 126)⟩,⟨⟨Z724,(R (R Z5738 u93 93) u112 112),Z724,Z724⟩,⟨Z1778,(R (R Z7317 u16 16) u119 119),Z1778,Z1778⟩,(R (R Z2891 u119 119) u128 128),(R Z4850 u93 93)⟩,⟨⟨Z1057,(R Z6769 u16 16),Z1057,Z1057⟩,⟨(R (R Z2047 u111 111) u119 119),Z7451,(R (R Z2047 u111 111) u119 119),(R (R Z2047 u111 111) u119 119)⟩,Z3491,(R Z5027 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5258 u93 93) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,Z6797,Z1106,Z1106⟩,⟨Z2067,Z7506,Z2067,Z2067⟩,Z3564⟩,⟨⟨Z330,(R (R Z5432 u90 90) u93 93),Z330,Z330⟩,⟨Z1222,(R Z6952 u70 70),Z1222,Z1222⟩,⟨(R u45 Z2334 45),Z7721,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3813⟩,⟨⟨(R u107 Z542 107),(R (R Z5620 u90 90) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1425,Z7191,Z1425,Z1425⟩,Z2734,(R Z4693 u112 112)⟩,⟨⟨Z904,(R (R Z5777 u96 96) u126 126),Z904,Z904⟩,⟨Z1861,(R Z7364 u16 16),Z1861,Z1861⟩,(R u124 (R Z3102 u123 123) 124),(R Z4887 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5294,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1132,Z6834,Z1132,Z1132⟩,⟨(R Z2099 u112 112),Z7568,(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z3615⟩,⟨⟨Z349,(R Z5469 u96 96),Z349,Z349⟩,⟨(R (R (R (R Z1305 u81 81) u90 90) u93 93) u121 121),(R Z6980 u70 70),(R (R (R (R Z1305 u81 81) u90 90) u93 93) u121 121),(R (R (R (R Z1305 u81 81) u90 90) u93 93) u121 121)⟩,⟨(R u113 Z2513 113),Z7782,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3875⟩,⟨⟨Z593,(R Z5666 u96 96),Z593,Z593⟩,⟨Z1526,Z7251,Z1526,Z1526⟩,(R Z2809 u63 63),(R Z4779 u112 112)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z5828 u112 112),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1887,Z7405,Z1887,Z1887⟩,Z3326,(R (R Z4947 u84 84) u112 112)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5347 u84 84) u90 90) u112 112),Z159,Z159⟩,⟨Z1160,(R Z6871 u119 119),Z1160,Z1160⟩,⟨(R u43 Z2212 43),Z7633,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3680⟩,⟨⟨(R Z378 u16 16),(R (R Z5519 u90 90) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1322,(R (R Z7019 u70 70) u119 119),Z1322,Z1322⟩,(R u113 Z2552 113),(R Z4332 u96 96)⟩,⟨⟨Z614,(R (R (R Z5712 u93 93) u96 96) u112 112),Z614,Z614⟩,⟨(R (R Z1646 u16 16) u31 31),(R Z7303 u16 16),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,(R u64 Z2855 64),Z4817⟩,⟨⟨Z1001,(R Z6732 u16 16),Z1001,Z1001⟩,⟨(R (R Z1995 u70 70) u110 110),Z7430,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,Z3434,(R Z5000 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5380 u84 84) u96 96) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1197 u119 119),(R (R Z6923 u16 16) u70 70),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u43 Z2247 43),Z7676,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3759⟩,⟨⟨(R u65 Z434 65),(R Z5577 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z7109,Z1388,Z1388⟩,Z2628,(R Z4556 u96 96)⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z5748 u93 93) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1782,(R Z7328 u16 16),Z1782,Z1782⟩,Z2964,(R Z4860 u96 96)⟩,⟨⟨Z1071,(R Z6774 u16 16),Z1071,Z1071⟩,⟨Z2051,(R Z7458 u119 119),Z2051,Z2051⟩,Z3500,(R Z5047 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5206 u84 84) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,Z6783,Z1095,Z1095⟩,⟨Z2056,Z7477,Z2056,Z2056⟩,Z3521⟩,⟨⟨Z270,(R (R Z5388 u84 84) u126 126),Z270,Z270⟩,⟨Z1207,(R Z6934 u70 70),Z1207,Z1207⟩,⟨(R u107 Z2272 107),Z7688,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3764⟩,⟨⟨(R Z484 u14 14),(R (R Z5596 u90 90) u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u95 Z1398 95),Z7140,(R u95 Z1398 95),(R u95 Z1398 95)⟩,(R u124 Z2659 124),(R Z4576 u96 96)⟩,⟨⟨(R u78 Z804 78),(R (R Z5759 u96 96) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u107 Z1818 107),(R Z7338 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2986 124),(R (R Z4866 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5270 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1111,Z6808,Z1111,Z1111⟩,⟨Z2079,Z7517,Z2079,Z2079⟩,Z3574⟩,⟨⟨Z335,(R Z5444 u96 96),Z335,Z335⟩,⟨Z1243,(R Z6962 u70 70),Z1243,Z1243⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7736,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3825⟩,⟨⟨(R u107 Z554 107),(R (R Z5633 u90 90) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),Z7205,(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,Z2759,(R Z4735 u84 84)⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u90 90),(R Z5791 u112 112),(R (R (R Z931 u81 81) u84 84) u90 90),(R (R (R Z931 u81 81) u84 84) u90 90)⟩,⟨Z1869,(R Z7377 u16 16),Z1869,Z1869⟩,(R u64 Z3174 64),(R Z4899 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5317 u84 84) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1144 u70 70),Z6843,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2175,Z7583,Z2175,Z2175⟩,Z3632⟩,⟨⟨Z356,(R Z5486 u126 126),Z356,Z356⟩,⟨Z1311,(R Z6994 u70 70),Z1311,Z1311⟩,⟨(R u49 Z2525 49),Z7819,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4032 u112 112)⟩,⟨⟨Z602,(R Z5682 u112 112),Z602,Z602⟩,⟨(R Z1540 u14 14),Z7278,(R Z1540 u14 14),(R Z1540 u14 14)⟩,Z2840,(R (R Z4788 u84 84) u93 93)⟩,⟨⟨Z990,(R Z5848 u126 126),Z990,Z990⟩,⟨(R u45 Z1905 45),Z7412,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z3372,(R Z4961 u112 112)⟩⟩,⟨⟨⟨Z180,(R (R Z5361 u84 84) u126 126),Z180,Z180⟩,⟨(R Z1172 u31 31),(R (R Z6885 u16 16) u70 70),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u43 Z2222 43),Z7647,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3688⟩,⟨⟨Z396,(R Z5542 u96 96),Z396,Z396⟩,⟨Z1327,(R Z7056 u16 16),Z1327,Z1327⟩,(R u113 Z2557 113),(R Z4416 u126 126)⟩,⟨⟨(R u45 Z637 45),(R Z5721 u93 93),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1742,(R Z7309 u16 16),Z1742,Z1742⟩,Z2879,(R Z4831 u90 90)⟩,⟨⟨Z1006,Z6753,Z1006,Z1006⟩,⟨Z2020,Z7438,Z2020,Z2020⟩,Z3462,(R Z5012 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5225 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,Z6789,Z1099,Z1099⟩,⟨Z2060,Z7489,Z2060,Z2060⟩,Z3539⟩,⟨⟨Z308,(R (R Z5403 u84 84) u112 112),Z308,Z308⟩,⟨Z1211,(R Z6940 u70 70),Z1211,Z1211⟩,⟨(R u45 Z2299 45),(R Z7694 u119 119),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3774⟩,⟨⟨(R u78 Z498 78),(R (R Z5608 u90 90) u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1414,(R Z7177 u16 16),Z1414,Z1414⟩,Z2666,(R Z4616 u126 126)⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z5764 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R u107 Z1830 107),(R Z7347 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u124 Z3092 124),Z4872⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5280 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,Z6819,Z1115,Z1115⟩,⟨Z2087,Z7529,Z2087,Z2087⟩,Z3591⟩,⟨⟨Z342,(R (R Z5459 u93 93) u112 112),Z342,Z342⟩,⟨(R (R Z1252 u84 84) u96 96),(R Z6971 u70 70),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨(R u49 Z2492 49),(R Z7756 u119 119),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3848⟩,⟨⟨Z559,(R (R Z5643 u90 90) u112 112),Z559,Z559⟩,⟨(R (R Z1489 u31 31) u61 61),Z7232,(R (R Z1489 u31 31) u61 61),(R (R Z1489 u31 31) u61 61)⟩,Z2779,Z4745⟩,⟨⟨Z941,(R Z5807 u112 112),Z941,Z941⟩,⟨Z1879,(R Z7386 u16 16),Z1879,Z1879⟩,(R u64 Z3279 64),(R Z4938 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5330 u84 84) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z6851,Z1148,Z1148⟩,⟨Z2195,Z7595,Z2195,Z2195⟩,Z3641⟩,⟨⟨Z363,(R Z5497 u126 126),Z363,Z363⟩,⟨Z1315,(R Z6999 u70 70),Z1315,Z1315⟩,⟨(R u49 Z2529 49),Z7835,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z4104 u112 112)⟩,⟨⟨Z607,(R Z5698 u112 112),Z607,Z607⟩,⟨(R u127 (R u95 Z1617 95) 127),(R Z7294 u16 16),(R u127 (R u95 Z1617 95) 127),(R u127 (R u95 Z1617 95) 127)⟩,(R u64 Z2845 64),(R Z4793 u84 84)⟩,⟨⟨Z994,(R (R Z5864 u112 112) u126 126),Z994,Z994⟩,⟨Z1959,Z7419,Z1959,Z1959⟩,Z3392,(R Z4974 u112 112)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5371 u84 84) u93 93) u126 126),Z189,Z189⟩,⟨Z1177,(R Z6902 u70 70),Z1177,Z1177⟩,⟨(R u107 Z2230 107),Z7653,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3713⟩,⟨⟨(R Z400 u70 70),(R Z5547 u96 96),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1333,(R Z7063 u16 16),Z1333,Z1333⟩,(R u49 Z2579 49),(R (R Z4464 u90 90) u126 126)⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u110 110),(R (R Z5733 u93 93) u112 112),(R (R u78 (R Z720 u77 77) 78) u110 110),(R (R u78 (R Z720 u77 77) 78) u110 110)⟩,⟨Z1772,(R Z7314 u16 16),Z1772,Z1772⟩,(R (R Z2888 u119 119) u128 128),(R Z4844 u112 112)⟩,⟨⟨Z1042,(R Z6764 u16 16),Z1042,Z1042⟩,⟨(R (R (R Z2043 u101 101) u111 111) u119 119),Z7447,(R (R (R Z2043 u101 101) u111 111) u119 119),(R (R (R Z2043 u101 101) u111 111) u119 119)⟩,Z3467,(R (R Z5019 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5242 u90 90) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z6794,Z1103,Z1103⟩,⟨Z2064,Z7502,Z2064,Z2064⟩,Z3547⟩,⟨⟨Z320,(R (R Z5413 u84 84) u126 126),Z320,Z320⟩,⟨Z1219,(R Z6947 u70 70),Z1219,Z1219⟩,⟨(R u45 Z2330 45),Z7713,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3800⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5612 u90 90) u96 96) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1419,(R Z7186 u16 16),Z1419,Z1419⟩,(R u49 Z2682 49),(R Z4668 u126 126)⟩,⟨⟨Z883,(R (R Z5772 u96 96) u126 126),Z883,Z883⟩,⟨Z1853,(R Z7356 u16 16),Z1853,Z1853⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128),Z4879⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5288,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1126,Z6829,Z1126,Z1126⟩,⟨(R Z2096 u112 112),Z7552,(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z3601⟩,⟨⟨Z346,(R Z5466 u96 96),Z346,Z346⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R Z6976 u70 70),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨(R u49 Z2505 49),Z7761,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3868⟩,⟨⟨(R Z588 u16 16),(R (R Z5658 u93 93) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1521,Z7242,Z1521,Z1521⟩,(R (R Z2785 u117 117) u126 126),(R Z4774 u96 96)⟩,⟨⟨Z962,Z5819,Z962,Z962⟩,⟨Z1884,Z7400,Z1884,Z1884⟩,Z3318,(R Z4944 u84 84)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5342 u84 84) u90 90) u96 96),Z146,Z146⟩,⟨Z1154,Z6863,Z1154,Z1154⟩,⟨(R (R Z2203 u105 105) u110 110),(R Z7602 u119 119),(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,Z3660⟩,⟨⟨Z372,(R (R Z5511 u90 90) u96 96),Z372,Z372⟩,⟨Z1319,(R Z7005 u70 70),Z1319,Z1319⟩,(R u113 Z2549 113),(R Z4248 u126 126)⟩,⟨⟨Z611,(R (R Z5709 u93 93) u96 96),Z611,Z611⟩,⟨(R u64 Z1638 64),(R Z7298 u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u64 Z2851 64),(R Z4808 u112 112)⟩,⟨⟨Z998,(R Z6721 u70 70),Z998,Z998⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),Z7425,(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,Z3418,(R (R Z4989 u90 90) u126 126)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z5376 u84 84) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u95 Z1185 95),(R (R Z6920 u16 16) u70 70),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨(R u43 Z2243 43),(R Z7657 u119 119),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3738⟩,⟨⟨(R Z405 u70 70),(R Z5570 u126 126),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R Z1383 u31 31),Z7073,(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u113 Z2605 113),(R (R Z4516 u93 93) u96 96)⟩,⟨⟨(R Z746 u16 16),(R (R Z5741 u93 93) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,(R Z7318 u16 16),Z1779,Z1779⟩,(R Z2892 u128 128),(R (R Z4854 u93 93) u112 112)⟩,⟨⟨Z1063,(R Z6770 u16 16),Z1063,Z1063⟩,⟨(R (R (R Z2048 u101 101) u111 111) u119 119),Z7455,(R (R (R Z2048 u101 101) u111 111) u119 119),(R (R (R Z2048 u101 101) u111 111) u119 119)⟩,Z3495,Z5032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5263 u93 93) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z6800,Z1107,Z1107⟩,⟨Z2068,Z7507,Z2068,Z2068⟩,Z3566⟩,⟨⟨Z331,(R (R Z5433 u90 90) u96 96),Z331,Z331⟩,⟨Z1224,(R Z6954 u70 70),Z1224,Z1224⟩,⟨(R u45 Z2335 45),(R Z7724 u119 119),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3816⟩,⟨⟨(R u107 Z545 107),(R (R Z5623 u90 90) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1427,Z7192,Z1427,Z1427⟩,Z2748,(R Z4695 u112 112)⟩,⟨⟨Z905,(R (R Z5779 u96 96) u112 112),Z905,Z905⟩,⟨Z1862,(R Z7365 u16 16),Z1862,Z1862⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z4889 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5296 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,Z6837,Z1134,Z1134⟩,⟨(R Z2100 u112 112),Z7569,(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z3616⟩,⟨⟨Z350,(R (R Z5471 u96 96) u126 126),Z350,Z350⟩,⟨(R (R (R Z1306 u81 81) u93 93) u121 121),(R Z6982 u70 70),(R (R (R Z1306 u81 81) u93 93) u121 121),(R (R (R Z1306 u81 81) u93 93) u121 121)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z7783,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,Z3878⟩,⟨⟨Z594,(R (R Z5667 u96 96) u112 112),Z594,Z594⟩,⟨Z1528,Z7252,Z1528,Z1528⟩,Z2810,Z4780⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5830 u112 112) u126 126),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1888,Z7406,Z1888,Z1888⟩,Z3327,(R (R Z4950 u84 84) u126 126)⟩⟩,⟨⟨⟨Z160,(R (R Z5348 u84 84) u90 90),Z160,Z160⟩,⟨Z1161,Z6872,Z1161,Z1161⟩,⟨(R u43 Z2213 43),Z7637,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3682⟩,⟨⟨Z385,(R Z5522 u96 96),Z385,Z385⟩,⟨Z1323,Z7043,Z1323,Z1323⟩,(R u113 Z2553 113),(R Z4352 u112 112)⟩,⟨⟨Z615,(R (R Z5713 u93 93) u96 96),Z615,Z615⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7304 u16 16) u119 119),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u64 Z2857 64),(R Z4821 u112 112)⟩,⟨⟨Z1002,Z6736,Z1002,Z1002⟩,⟨Z1996,Z7432,Z1996,Z1996⟩,Z3436,(R (R Z5002 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5382 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R (R Z6926 u16 16) u70 70),Z1201,Z1201⟩,⟨(R u43 Z2249 43),Z7678,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3760⟩,⟨⟨(R u65 Z440 65),(R (R Z5579 u112 112) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u95 Z1391 95),Z7112,(R u95 Z1391 95),(R u95 Z1391 95)⟩,(R Z2649 u60 60),(R Z4560 u96 96)⟩,⟨⟨(R u95 Z756 95),(R Z5753 u96 96),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨Z1784,(R (R Z7329 u16 16) u119 119),Z1784,Z1784⟩,Z2965,(R Z4861 u96 96)⟩,⟨⟨(R (R (R Z1090 u81 81) u93 93) u117 117),(R Z6777 u16 16),(R (R (R Z1090 u81 81) u93 93) u117 117),(R (R (R Z1090 u81 81) u93 93) u117 117)⟩,⟨Z2052,Z7459,Z2052,Z2052⟩,Z3501,(R (R Z5049 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5212 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,Z6784,Z1096,Z1096⟩,⟨Z2057,Z7479,Z2057,Z2057⟩,Z3525⟩,⟨⟨(R Z272 u14 14),(R (R Z5392 u84 84) u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1208,(R Z6935 u70 70),Z1208,Z1208⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7691,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3765⟩,⟨⟨(R u78 Z486 78),(R (R (R Z5598 u90 90) u93 93) u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u95 Z1403 95),(R Z7142 u119 119),(R u95 Z1403 95),(R u95 Z1403 95)⟩,Z2660,(R (R Z4584 u96 96) u126 126)⟩,⟨⟨(R u78 Z805 78),(R Z5761 u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u107 Z1819 107),(R (R Z7340 u16 16) u119 119),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R (R Z2997 u90 90) u121 121) u126 126),Z4868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5272 u96 96) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,Z6809,Z1112,Z1112⟩,⟨Z2081,Z7522,Z2081,Z2081⟩,Z3575⟩,⟨⟨Z336,(R Z5449 u112 112),Z336,Z336⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z6964 u70 70),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R Z2457 u16 16),(R Z7738 u119 119),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3830⟩,⟨⟨(R u107 Z556 107),(R (R Z5636 u90 90) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1471,Z7217,Z1471,Z1471⟩,Z2772,Z4737⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5792,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1873,(R Z7383 u16 16),Z1873,Z1873⟩,Z3176,(R Z4927 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5322 u84 84) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1145 u70 70),Z6844,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2176,Z7586,Z2176,Z2176⟩,Z3635⟩,⟨⟨Z357,(R Z5489 u112 112),Z357,Z357⟩,⟨Z1312,(R Z6995 u70 70),Z1312,Z1312⟩,⟨(R u49 Z2526 49),(R Z7820 u119 119),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4036⟩,⟨⟨Z603,(R Z5688 u112 112),Z603,Z603⟩,⟨(R Z1545 u14 14),Z7281,(R Z1545 u14 14),(R Z1545 u14 14)⟩,Z2841,(R (R Z4789 u84 84) u96 96)⟩,⟨⟨Z991,(R Z5853 u112 112),Z991,Z991⟩,⟨Z1943,Z7413,Z1943,Z1943⟩,Z3375,(R Z4964 u126 126)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5363 u84 84) u93 93) u96 96),Z182,Z182⟩,⟨(R Z1173 u31 31),(R Z6889 u70 70),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u43 Z2223 43),Z7648,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3707⟩,⟨⟨Z397,(R Z5543 u96 96),Z397,Z397⟩,⟨Z1328,(R Z7058 u16 16),Z1328,Z1328⟩,(R u113 Z2558 113),(R (R Z4432 u90 90) u96 96)⟩,⟨⟨(R u78 Z709 78),(R (R Z5723 u93 93) u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1754,(R Z7310 u16 16),Z1754,Z1754⟩,Z2882,(R (R Z4833 u90 90) u112 112)⟩,⟨⟨Z1007,Z6754,Z1007,Z1007⟩,⟨Z2021,Z7440,Z2021,Z2021⟩,Z3463,(R Z5014 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5230 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,(R Z6790 u119 119),Z1100,Z1100⟩,⟨Z2061,Z7492,Z2061,Z2061⟩,Z3542⟩,⟨⟨Z309,(R (R Z5406 u84 84) u126 126),Z309,Z309⟩,⟨Z1212,(R Z6941 u70 70),Z1212,Z1212⟩,⟨(R u45 Z2301 45),Z7695,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3793⟩,⟨⟨(R u78 Z503 78),(R (R Z5609 u90 90) u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1415,(R Z7178 u16 16),Z1415,Z1415⟩,(R u124 Z2668 124),(R Z4632 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5766 u96 96) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R Z7348 u16 16),Z1833,Z1833⟩,(R u124 Z3093 124),(R Z4874 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5281,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1122,Z6820,Z1122,Z1122⟩,⟨Z2088,Z7533,Z2088,Z2088⟩,Z3593⟩,⟨⟨Z343,(R (R Z5462 u93 93) u126 126),Z343,Z343⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z6972 u70 70),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u49 Z2494 49),Z7757,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3854⟩,⟨⟨Z565,(R (R (R Z5645 u90 90) u112 112) u126 126),Z565,Z565⟩,⟨(R (R Z1490 u31 31) u61 61),Z7233,(R (R Z1490 u31 31) u61 61),(R (R Z1490 u31 31) u61 61)⟩,(R (R Z2781 u117 117) u126 126),(R Z4746 u112 112)⟩,⟨⟨Z953,(R (R Z5809 u112 112) u126 126),Z953,Z953⟩,⟨Z1880,(R Z7388 u16 16),Z1880,Z1880⟩,(R u64 Z3280 64),(R Z4940 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5331 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1149,Z6852,Z1149,Z1149⟩,⟨Z2197,Z7599,Z2197,Z2197⟩,Z3653⟩,⟨⟨Z365,(R Z5499 u112 112),Z365,Z365⟩,⟨Z1316,(R Z7002 u70 70),Z1316,Z1316⟩,⟨(R u49 Z2530 49),(R Z7837 u119 119),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z4116 u126 126)⟩,⟨⟨Z608,(R (R Z5700 u112 112) u126 126),Z608,Z608⟩,⟨(R u127 (R u95 Z1618 95) 127),(R Z7295 u16 16),(R u127 (R u95 Z1618 95) 127),(R u127 (R u95 Z1618 95) 127)⟩,Z2847,(R (R Z4794 u84 84) u112 112)⟩,⟨⟨Z995,(R Z6713 u70 70),Z995,Z995⟩,⟨Z1962,Z7421,Z1962,Z1962⟩,Z3395,(R Z4977 u126 126)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5373 u84 84) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u95 Z1179 95),(R Z6907 u70 70),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨(R u107 Z2239 107),Z7654,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3715⟩,⟨⟨(R Z401 u70 70),(R (R Z5549 u96 96) u126 126),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1360,(R Z7064 u16 16),Z1360,Z1360⟩,(R u49 Z2588 49),(R Z4476 u96 96)⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u110 110),(R Z5734 u93 93),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u110 110),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u110 110)⟩,⟨Z1774,(R Z7315 u16 16),Z1774,Z1774⟩,(R Z2889 u119 119),(R Z4847 u126 126)⟩,⟨⟨Z1044,(R Z6767 u16 16),Z1044,Z1044⟩,⟨(R (R Z2044 u101 101) u111 111),Z7448,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,Z3488,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5245 u90 90) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,Z6795,Z1104,Z1104⟩,⟨Z2065,Z7503,Z2065,Z2065⟩,Z3557⟩,⟨⟨Z328,(R Z5426 u112 112),Z328,Z328⟩,⟨Z1220,(R Z6948 u70 70),Z1220,Z1220⟩,⟨(R u45 Z2331 45),Z7719,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3810⟩,⟨⟨(R u43 Z522 43),(R (R Z5613 u90 90) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1421,Z7189,Z1421,Z1421⟩,(R u49 Z2688 49),(R Z4676 u112 112)⟩,⟨⟨Z898,(R (R Z5774 u96 96) u112 112),Z898,Z898⟩,⟨Z1858,(R Z7357 u16 16),Z1858,Z1858⟩,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R Z4884 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5290 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z6830,Z1128,Z1128⟩,⟨(R Z2097 u112 112),(R Z7558 u119 119),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z3613⟩,⟨⟨Z347,(R Z5467 u96 96),Z347,Z347⟩,⟨(R (R (R (R Z1302 u81 81) u90 90) u93 93) u121 121),(R Z6977 u70 70),(R (R (R (R Z1302 u81 81) u90 90) u93 93) u121 121),(R (R (R (R Z1302 u81 81) u90 90) u93 93) u121 121)⟩,⟨(R u113 Z2506 113),Z7776,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3873⟩,⟨⟨(R Z590 u16 16),(R (R Z5661 u93 93) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1523,Z7244,Z1523,Z1523⟩,Z2797,Z4775⟩,⟨⟨Z980,(R Z5823 u112 112),Z980,Z980⟩,⟨Z1885,Z7401,Z1885,Z1885⟩,Z3320,(R Z4945 u84 84)⟩⟩,⟨⟨⟨Z152,(R (R Z5344 u84 84) u90 90),Z152,Z152⟩,⟨Z1155,Z6869,Z1155,Z1155⟩,⟨(R (R Z2204 u105 105) u110 110),(R Z7624 u119 119),(R (R Z2204 u105 105) u110 110),(R (R Z2204 u105 105) u110 110)⟩,Z3671⟩,⟨⟨(R Z375 u16 16),(R Z5513 u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1320,(R (R Z7006 u70 70) u119 119),Z1320,Z1320⟩,(R u113 Z2550 113),(R (R Z4276 u84 84) u96 96)⟩,⟨⟨Z612,(R (R Z5710 u93 93) u96 96),Z612,Z612⟩,⟨(R u64 Z1640 64),(R Z7301 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,Z2853,(R Z4811 u126 126)⟩,⟨⟨Z999,(R Z6722 u70 70),Z999,Z999⟩,⟨(R (R (R Z1993 u70 70) u101 101) u110 110),Z7428,(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (R Z1993 u70 70) u101 101) u110 110)⟩,Z3432,(R Z4992 u96 96)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5377 u84 84) u96 96) u112 112),Z194,Z194⟩,⟨(R u95 Z1188 95),(R (R Z6921 u16 16) u70 70),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨(R u43 Z2244 43),Z7658,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3756⟩,⟨⟨(R u1 Z414 1),(R Z5572 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1385 u31 31),Z7086,(R Z1385 u31 31),(R Z1385 u31 31)⟩,(R u113 Z2617 113),(R (R Z4536 u93 93) u112 112)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z5743 u93 93) u112 112),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1780,(R Z7321 u16 16),Z1780,Z1780⟩,(R u49 Z2902 49),(R (R Z4857 u93 93) u126 126)⟩,⟨⟨Z1065,(R Z6772 u16 16),Z1065,Z1065⟩,⟨Z2049,Z7456,Z2049,Z2049⟩,Z3496,(R Z5037 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5266 u93 93) u126 126),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1108,Z6801,Z1108,Z1108⟩,⟨Z2069,Z7512,Z2069,Z2069⟩,Z3569⟩,⟨⟨Z332,(R Z5435 u90 90),Z332,Z332⟩,⟨Z1230,(R Z6959 u70 70),Z1230,Z1230⟩,⟨(R u45 Z2337 45),Z7725,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3820⟩,⟨⟨(R u107 Z547 107),(R (R Z5627 u90 90) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1430,Z7196,Z1430,Z1430⟩,Z2754,(R Z4696 u112 112)⟩,⟨⟨Z906,(R (R (R Z5781 u96 96) u112 112) u126 126),Z906,Z906⟩,⟨Z1863,(R Z7366 u16 16),Z1863,Z1863⟩,(R u64 Z3169 64),(R Z4892 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5303 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,Z6839,Z1136,Z1136⟩,⟨(R Z2101 u112 112),Z7573,(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z3618⟩,⟨⟨Z351,(R Z5476 u112 112),Z351,Z351⟩,⟨Z1308,(R Z6986 u70 70),Z1308,Z1308⟩,⟨Z2522,(R Z7784 u119 119),Z2522,Z2522⟩,Z3879⟩,⟨⟨Z596,(R Z5668 u96 96),Z596,Z596⟩,⟨Z1530,Z7253,Z1530,Z1530⟩,(R Z2811 u63 63),(R Z4782 u126 126)⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z5833 u126 126),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1889,Z7407,Z1889,Z1889⟩,Z3328,Z4954⟩⟩,⟨⟨⟨Z161,(R (R (R Z5350 u84 84) u90 90) u126 126),Z161,Z161⟩,⟨Z1164,(R Z6875 u119 119),Z1164,Z1164⟩,⟨(R u43 Z2214 43),Z7638,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3683⟩,⟨⟨Z387,(R (R Z5532 u93 93) u96 96),Z387,Z387⟩,⟨Z1324,(R Z7053 u16 16),Z1324,Z1324⟩,(R u113 Z2554 113),(R Z4364 u126 126)⟩,⟨⟨Z616,(R (R (R Z5715 u93 93) u96 96) u126 126),Z616,Z616⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7305 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u64 Z2858 64),(R Z4824 u126 126)⟩,⟨⟨Z1003,Z6739,Z1003,Z1003⟩,⟨Z2006,Z7434,Z2006,Z2006⟩,Z3437,(R Z5003 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u77 77) u101 101),(R Z5383 u84 84),(R (R (R Z244 u70 70) u77 77) u101 101),(R (R (R Z244 u70 70) u77 77) u101 101)⟩,⟨Z1203,(R (R Z6928 u16 16) u70 70),Z1203,Z1203⟩,⟨(R u43 Z2251 43),(R Z7679 u119 119),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3761⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z5582 u126 126),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R u95 Z1392 95),Z7118,(R u95 Z1392 95),(R u95 Z1392 95)⟩,(R Z2650 u60 60),(R Z4564 u96 96)⟩,⟨⟨(R u95 Z758 95),(R Z5754 u96 96),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u43 Z1789 43),(R Z7330 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2968 u60 60),(R Z4862 u96 96)⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6779,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z2053,Z7468,Z2053,Z2053⟩,Z3506,(R Z5052 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19807 ok19807)
