import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s35070 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 9664200720) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 8855364991469339918380) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 7674728321559367811092) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449436199) (lf 109961766567966) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092566125297806) (lf 9372081013107238862932) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389533805) (lf 7010528450110397169700) (lf 8389533805) (lf 8389533805))) (node (node (lf 1225023080250834952) (lf 3219847) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322458773) (lf 139651399532616) (lf 134702322458773) (lf 134702322458773)) (node (lf 679959) (lf 16376291444) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 127555295051826) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944730714125) (lf 100066497314844) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592311) (lf 954873077803057180) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 936852085981970444) (lf 761941) (lf 761941)) (lf 1121531563521802424))) (node (node (node (lf 1089541) (lf 3522845) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 1134986279256293392) (lf 15637749927) (lf 15637749927)) (node (lf 128107668906181) (lf 8265096207105371308084) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1044926383753330726) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107536552) (lf 131952670539816) (lf 16107536552) (lf 16107536552)) (node (lf 5436416017) (lf 116009215361044) (lf 5436416017) (lf 5436416017)) (node (lf 1135037413930598572) (lf 12617809956) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10805715081) (lf 13087408144) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 136355548954736) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 90169080578056) (lf 2023623) (lf 2023623)) (node (lf 139104933028083) (lf 936856487249707076) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 105014166282383) (lf 86865915412510) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228309023) (lf 1080987063388209180) (lf 4228309023) (lf 4228309023)) (node (lf 2089183) (lf 81373390077966) (lf 2089183) (lf 2089183)) (lf 17114816747))) (node (node (node (lf 11074183301) (lf 3506477) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 7379517363785671557136) (lf 94569476931722) (lf 94569476931722)) (node (lf 7181295691) (lf 954876376337989696) (lf 7181295691) (lf 7181295691)) (node (lf 108807751488355205353373736) (lf 103366442352696) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 774698310208405636) (lf 3490145) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089971177395601554) (lf 12080119860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178546321) (lf 134155385176180) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485263) (lf 1044938478783889446) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 1134993975837704220) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 7674728314962298044424) (lf 16711885001) (lf 16711885001)) (node (lf 9298276040563618513076) (lf 114361960628286) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 352291) (lf 123156241842240) (lf 352291) (lf 352291)) (node (lf 565315) (lf 8264952079822667284510) (lf 565315) (lf 565315)) (node (lf 942183) (lf 114358739402766) (lf 942183) (lf 942183)) (lf 1139548160517701820))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 12080021532) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 1135039055815114816) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 1044949473497514064) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740181) (lf 138550679928886) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 14161477688) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662138960) (lf 8707718980185845383210) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2080563207) (lf 15033172035) (lf 2080563207) (lf 2080563207)) (node (lf 101717040857256) (lf 900819985864507420) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810587) (lf 1062937482385784844) (lf 1810587) (lf 1810587)) (lf 17114783927)) (node (node (lf 8412490009117514285188) (lf 1117009268907638868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 9298113863140357341214) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 91269397528596) (lf 1876069) (lf 1876069)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 123154966773776) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527523827993837576) (lf 9371954890327439704108) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 747687708834709540) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3440973) (lf 1006739467) (lf 1006739467)) (node (lf 4228177935) (lf 131951999451166) (lf 4228177935) (lf 4228177935)) (node (lf 5436465225) (lf 116011094310920) (lf 5436465225) (lf 5436465225)) (node (lf 110016824881924623630630956) (lf 97867541135396) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 88520417992841) (lf 3441021) (lf 88520417992841) (lf 88520417992841)) (node (lf 9002839869819446395028) (lf 136353267253326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 974871) (lf 6124958618387998687240) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 1071960077756121144) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1279072873654468620) (lf 109962102112284) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4362592311) (lf 1135017065582231580) (lf 4362592311) (lf 4362592311)) (node (lf 761885) (lf 7231979437793722482700) (lf 761885) (lf 761885)) (lf 2056315))) (node (node (node (lf 4630585349) (lf 3473695) (lf 4630585349) (lf 4630585349)) (node (lf 15637749925) (lf 7379409277394614468624) (lf 15637749925) (lf 15637749925)) (node (lf 119311039013001) (lf 1008906378532094006) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 828755800662409258) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559941) (lf 3359063) (lf 15944059559941) (lf 15944059559941)) (node (lf 131952939434128) (lf 98967589650476) (lf 131952939434128) (lf 131952939434128)) (node (lf 62128917192777) (lf 103364025901076) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 114360215797796) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 1335324) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 139654620758136) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 8560036922513145774088) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 1044949475376562256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140627843104910) (lf 1008895937332641822) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551833759) (lf 1144046255204073500) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 846767998940528654) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065756252))) (node (node (node (lf 1105927) (lf 3162419) (lf 1105927) (lf 1105927)) (node (lf 128654337392778) (lf 1008885487811166224) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436432397) (lf 1135020364117164096) (lf 5436432397) (lf 5436432397)) (node (lf 136904835915945) (lf 1062950677867495480) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 123157382692916) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080978823360086160) (lf 747687703667327012) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1080995317913796814) (lf 8781587019075087368230) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182981059645083369476) (lf 548928) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558569) (lf 954855485616750620) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 127552476479496) (lf 761883) (lf 761883)) (node (lf 9298276040562678857908) (lf 114362363281476) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1400995) (lf 927851487487967304) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 9371765731446508404766) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 765699907515662356) (lf 1990885) (lf 1990885)) (lf 14093884496544902529118))) (node (node (node (lf 9740061023700435124228) (lf 3375425) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12684992677) (lf 13825064988) (lf 12684992677) (lf 12684992677)) (node (lf 100949364644900102929465358) (lf 8265096218100487585864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 1062977066146562152) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 3482023) (lf 113810124955783) (lf 113810124955783)) (node (lf 99517816152213) (lf 14227767360) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 127557510332520) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194349) (lf 127554758180906) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159251) (lf 16107724912) (lf 12282159251) (lf 12282159251)) (node (lf 136351858458792) (lf 1116992771199516700) (lf 136351858458792) (lf 136351858458792)) (node (lf 1826971) (lf 90169349013516) (lf 1826971) (lf 1826971)) (lf 13872496543863466164312)) (node (node (lf 3691323431) (lf 1117015865977405536) (lf 3691323431) (lf 3691323431)) (node (lf 4899528711) (lf 9372062969021915398174) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 9002812830075578630164) (lf 7047258149) (lf 7047258149)) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 139647641436176) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 9150404814656219037748) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 103365100175396) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (node (lf 1360121175145234446) (lf 94569274638376) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 53331750412361) (lf 116011094343692) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091621) (lf 101166076067876) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114909770817679) (lf 3359103) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638307680295) (lf 131955623329876) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 765699906710355976) (lf 1777863) (lf 1777863)) (node (lf 68727597867061) (lf 7674701319752812838968) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960965571011592206) (lf 123156241842204) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 1117005965339246620) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 8560226075896518934540) (lf 16980353237) (lf 16980353237)) (lf 1024123))) (node (node (node (lf 4630683653) (lf 3195173) (lf 4630683653) (lf 4630683653)) (node (lf 12416524425) (lf 8855211853688846254096) (lf 12416524425) (lf 12416524425)) (node (lf 7969930299079227113608) (lf 9372062982216054931510) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 1062942981286101034) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740957888517) (lf 3473755) (lf 24740957888517) (lf 24740957888517)) (node (lf 7717969971) (lf 113261241024556) (lf 7717969971) (lf 7717969971)) (node (lf 123709085573321) (lf 122606553661476) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927759) (lf 846770199574429734) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 11275624488) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 819741997224149020) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 101164197019656) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205973) (lf 1071984267280367720) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10805821584) (lf 900827140072210486) (lf 10805821584) (lf 10805821584)) (node (lf 17047216286) (lf 756691603112132638) (lf 17047216286) (lf 17047216286)) (node (lf 123709890896033) (lf 6789203537927871021070) (lf 123709890896033) (lf 123709890896033)) (lf 139105067245805))) (node (node (node (lf 9597689991) (lf 3424565) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 7600959357463881646096) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436383245) (lf 1117009263874179136) (lf 5436383245) (lf 5436383245)) (node (lf 136905372803273) (lf 129754989854828) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43432789811215) (lf 3309929) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638464533) (lf 139650057355316) (lf 31339638464533) (lf 31339638464533)) (node (lf 680003) (lf 855775194236043302) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 846774597889441834) (lf 1974385) (lf 1974385))) (node (node (lf 116558232961156) (lf 13825761358) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023605) (lf 1080958476085461020) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007691) (lf 81373255860236) (lf 1007691) (lf 1007691)) (node (lf 8523800631) (lf 8781695128555888640080) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274378863047984037892) (lf 1117002671837872200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 1008893184392560670) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990887) (lf 1062937482922655764) (lf 1990887) (lf 1990887)) (lf 115457101795695841518534718))) (node (node (node (lf 110510650499207) (lf 3506497) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906349229) (lf 16643981340) (lf 15906349229) (lf 15906349229)) (node (lf 131405666967751) (lf 9371900865823608832078) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282987) (lf 15973220462) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394321764486) (lf 3252619) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103916265447573) (lf 16912449600) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 1540191) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177961) (lf 8560118010396182773810) (lf 16175177961) (lf 16175177961))) (node (node (lf 819742003734659206) (lf 16912769148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414197357364789274) (lf 113254932676636) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1663131) (lf 7010528436916257636364) (lf 1663131) (lf 1663131)) (lf 13872496542763149099064)) (node (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 1080956277062369320) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 8560117993903508357140) (lf 7852564549) (lf 7852564549)) (lf 3178761)))) (node (node (node (node (lf 1597579) (lf 3391773) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 79169132396560) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 1008905279020466228) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 765703206855852070) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3490127) (lf 11476787339) (lf 11476787339)) (node (lf 16174653609) (lf 109962437656616) (lf 16174653609) (lf 16174653609)) (node (lf 53331750412305) (lf 1098994316951322636) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416036) (lf 1044938478649671716) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697043081) (lf 3473791) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 131956428636256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635)) (node (lf 68727329300533) (lf 129754720993336) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 86441664369572064459407374) (lf 756694358199435294) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 1080980466318344220) (lf 8523341879) (lf 8523341879)) (node (lf 1040479) (lf 134149814779916) (lf 1040479) (lf 1040479)) (lf 17114833147))) (node (node (node (lf 13221568645) (lf 3326245) (lf 13221568645) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 810727102059282448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443753096) (lf 1080973869248479296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820840) (lf 103366039699506) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 95117487743115) (lf 3375457) (lf 95117487743115) (lf 95117487743115)) (node (lf 819754100241744018) (lf 136350985551916) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709085573265) (lf 14161510560) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192090831) (lf 846777896155938854) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 954849988058529820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 1071960074534895624) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461493) (lf 16376103028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 123156108132496) (lf 1144021519950659638) (lf 123156108132496) (lf 123156108132496)) (node (lf 175926223028280) (lf 8264916051025648255006) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714764448) (lf 1044938477173276686) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139104127525053))) (node (node (node (lf 11208351879) (lf 3424567) (lf 11208351879) (lf 11208351879)) (node (lf 11611234469) (lf 8855446040869469945872) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094292082700) (lf 1117015860944044096) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 9150666052579048063176) (lf 12751994942) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301854223) (lf 3342701) (lf 5301854223) (lf 5301854223)) (node (lf 11363446580124630417428) (lf 116560447045686) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728659) (lf 950367285460631602) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 936852087995236394) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 116560313360516) (lf 14227767363) (lf 116560313360516) (lf 116560313360516)) (node (lf 101717107974313) (lf 900818886352863260) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827037) (lf 103364831576076) (lf 1827037) (lf 1827037)) (node (lf 16712130743) (lf 129757942218856) (lf 16712130743) (lf 16712130743))) (node (node (lf 99517145063557) (lf 1008919579315667022) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276696404162) (lf 1144001175226941470) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925315) (lf 846766899831537684) (lf 1925315) (lf 1925315)) (lf 1148555360443678942))) (node (node (node (lf 110512261111941) (lf 3195205) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717199) (lf 9298167936022699835476) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 7674593222366639472676) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 3449251) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 123158724870216) (lf 134702591025301) (lf 134702591025301)) (node (lf 974937) (lf 14161576004) (lf 974937) (lf 974937)) (node (lf 1990771) (lf 855787295239290930) (lf 1990771) (lf 1990771))) (node (node (lf 253979) (lf 17046986878) (lf 253979) (lf 253979)) (node (lf 12685050028) (lf 136347495432220) (lf 12685050028) (lf 12685050028)) (node (lf 6510321749) (lf 6789203536828359393292) (lf 6510321749) (lf 6510321749)) (lf 136905641107641)) (node (node (lf 1035927981128999074) (lf 92368640737296) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8486430125394151096454) (lf 9150404810258172526636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 936852086518841364) (lf 16443580645) (lf 16443580645)) (lf 3326217))))) (node (node (node (node (node (lf 1106053) (lf 3162383) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 109960827043856) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 9150512896649229615148) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 114359142055956) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812293645844612) (lf 3457353) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228210703) (lf 113260301500446) (lf 4228210703) (lf 4228210703)) (node (lf 8781650092566125265038) (lf 9298240000213807661152) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930605) (lf 6789203550022498926628) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79724190736521) (lf 3375485) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 116562057658446) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778263) (lf 720652915320127496) (lf 778263) (lf 778263)) (node (lf 9224480056519836713138) (lf 134152364916786) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1279038238836817932) (lf 107214597963804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 532543) (lf 1008916274136809500) (lf 532543) (lf 532543)) (node (lf 8389369941) (lf 1062952875548573708) (lf 8389369941) (lf 8389369941)) (lf 9187586568371679461560))) (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 1143993478645252112) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 9371954894725486215220) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 1062940782262845478) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 131952939434128) (lf 136350717116456) (lf 131952939434128) (lf 131952939434128)) (node (lf 7584096337) (lf 950350790772703252) (lf 7584096337) (lf 7584096337)) (node (lf 1135039063399366828) (lf 8707718976887310499876) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14026940553) (lf 79169333723152) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 138554572243056) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 6567788562548890320904) (lf 1630359) (lf 1630359)) (node (lf 136905641320661) (lf 1044942878306795588) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 105014032031887) (lf 900827138461597726) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341879) (lf 1135030259721961500) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 103364831592462) (lf 1826975) (lf 1826975)) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3522861) (lf 13221666949) (lf 13221666949)) (node (lf 128654404575394) (lf 7600878292670588829712) (lf 128654404575394) (lf 128654404575394)) (node (lf 15772278987) (lf 1008919572671742016) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 855785095008075832) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 94567664820362) (lf 3514795) (lf 94567664820362) (lf 94567664820362)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 1310803) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452495) (lf 1071960076548161574) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190509573) (lf 13087719478) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558581) (lf 92363272028188) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117015867454554312) (lf 107761266884616) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9298276040563618382004) (lf 127556100358206) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 417827) (lf 136347495456832) (lf 417827) (lf 417827)) (node (lf 581699) (lf 819741997895434270) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 129751902421006) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9335178535360133824700))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 12214255644) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 1135043453861691456) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052578913616040) (lf 1062963872007028816) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113809185431687) (lf 3375473) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702591025331) (lf 139650191573046) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 14966784056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792527921232) (lf 7674728333653995716650) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3691241495) (lf 15033983072) (lf 3691241495) (lf 3691241495)) (node (lf 1116994424628740264) (lf 927841584031383580) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1827027) (lf 10738565132) (lf 1827027) (lf 1827027)) (lf 16577781943)) (node (node (lf 8412526037914533249156) (lf 1135023667417153620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 9371900839435329765406) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 93468420816916) (lf 7315726437) (lf 7315726437)) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 131951059927056) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877768) (lf 9372026947921477763116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9003074085041038983332) (lf 765702107344224292) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885787659) (lf 3457357) (lf 2885787659) (lf 2885787659)) (node (lf 7449600039) (lf 136350046027806) (lf 7449600039) (lf 7449600039)) (node (lf 6510223439) (lf 950340894631034892) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091627) (lf 846777896021721124) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956873) (lf 3473789) (lf 9731956873) (lf 9731956873)) (node (lf 9002857885867424645268) (lf 138552290541646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038938879508502) (lf 846754804398145544) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159669) (lf 1098981675520393272) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10478164980977407000588) (lf 109964249595932) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356211743) (lf 954876376337989660) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369885) (lf 8707718963693170966540) (lf 8389369885) (lf 8389369885)) (lf 8523849851))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 8855148803294062952464) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 1116992771199598646) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642343) (lf 103365502828586) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 24740957921293) (lf 3424599) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 950367283447365652) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 127554355527716) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1543675923) (lf 1597468) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 139654889193596) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 91268592222216) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028069) (lf 1062963873886077008) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191210140627843072142) (lf 810742501865848876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819284126) (lf 1135043453861691420) (lf 12819284126) (lf 12819284126)) (node (lf 1585320401457348696) (lf 91268994875406) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436586065690716))) (node (node (node (lf 1006706695) (lf 3309875) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 1080943082922835984) (lf 1417261) (lf 1417261)) (node (lf 5033730061) (lf 1144027563506122816) (lf 5033730061) (lf 5033730061)) (node (lf 136905372803301) (lf 12349341752) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140973579) (lf 3342691) (lf 1140973579) (lf 1140973579)) (node (lf 29140480991253) (lf 131953475846196) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069898670224) (lf 116011094540324) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1144046262788374734) (lf 127554489745446) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117110136283283) (lf 1597504) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023607) (lf 1080956277062172700) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 129751499767816) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 127556503011396) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 954873085252239432) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 900806791725056030) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 801728704534691860) (lf 1876163) (lf 1876163)) (lf 14093884496544902398014))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611185293) (lf 14227767324) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929432590) (lf 8855392028460266979400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 15570567272) (lf 16846266603) (lf 16846266603))) (node (node (lf 711647915559436422) (lf 3506545) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573477) (lf 15033172032) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 134154580099188) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 129753781469226) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546503) (lf 16644333688) (lf 10671546503) (lf 10671546503)) (node (lf 4228276267) (lf 1135007169977434140) (lf 4228276267) (lf 4228276267)) (node (lf 1728715) (lf 846767998806310924) (lf 1728715) (lf 1728715)) (lf 13872496543863466164280)) (node (node (lf 30239321546759) (lf 1135030262339436640) (lf 30239321546759) (lf 30239321546759)) (node (lf 5302181895) (lf 900812289283194920) (lf 5302181895) (lf 5302181895)) (node (lf 7852630117) (lf 97866467393556) (lf 7852630117) (lf 7852630117)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 711647907975233552) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 900818886352961588) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 936838893184614436) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403029131) (lf 3408207) (lf 10403029131) (lf 10403029131)) (node (lf 1360147564766511142) (lf 98967321215016) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 62127843434569) (lf 122608164110348) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823917) (lf 855787294299766820) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 93694038668630720082395158) (lf 136353669906516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023641) (lf 103364831543304) (lf 2023641) (lf 2023641)) (node (lf 66528306045013) (lf 104465953177656) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10551960982613777399830) (lf 131954482479132) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 1135020364117164060) (lf 69823350956063) (lf 69823350956063)) (node (lf 138553499295956) (lf 114358605185036) (lf 138553499295956) (lf 138553499295956)) (lf 1040507))) (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (node (lf 15637881001) (lf 9150359758868735950864) (lf 15637881001) (lf 15637881001)) (node (lf 8560226109437932765320) (lf 927851479636181056) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 1098971778305130538) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1946263557) (lf 3490139) (lf 1946263557) (lf 1946263557)) (node (lf 92487031301390908245950482) (lf 116559775957036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595529) (lf 116010423418930) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735119) (lf 7010528451209908797478) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 13087604776) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 86865713807388) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967257) (lf 882808890184990728) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205941) (lf 15570796648) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 123156108132496) (lf 954870335600754742) (lf 123156108132496) (lf 123156108132496)) (node (lf 139650796011678) (lf 9297915704756752678942) (lf 139650796011678) (lf 139650796011678)) (node (lf 123709622460577) (lf 846774596010393614) (lf 123709622460577) (lf 123709622460577)) (lf 139105067245757))) (node (node (node (lf 10134560903) (lf 3522869) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 8855337954478412857360) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315529741) (lf 1135023662652096576) (lf 7315529741) (lf 7315529741)) (node (lf 136905372803241) (lf 130854501482606) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301739535) (lf 3342697) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864357) (lf 12214337590) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745107) (lf 14161362986) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 101166478721066) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116560313360530) (lf 13826023502) (lf 116560313360530) (lf 116560313360530)) (node (lf 66524279119913) (lf 1144008871808172060) (lf 66524279119913) (lf 66524279119913)) (node (lf 614427) (lf 747685508469276684) (lf 614427) (lf 614427)) (node (lf 16712130803) (lf 127557308317776) (lf 16712130803) (lf 16712130803))) (node (node (lf 88255274414891845003001860) (lf 1135017070347386952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1080950779504230430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 10738630676) (lf 1892547) (lf 1892547)) (lf 140204578889967))) (node (node (node (lf 110512261111943) (lf 3522881) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906218125) (lf 16912449564) (lf 15906218125) (lf 15906218125)) (node (lf 131405666967695) (lf 8855446074954330406990) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 16375873652) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 134702859493557) (lf 17046683712) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002017000365523092) (lf 1827004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177937) (lf 8781478939281100046386) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (node (lf 1414197357364723738) (lf 116553870213148) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 2056347) (lf 7231889365801174908940) (lf 2056347) (lf 2056347)) (lf 136905775554793)) (node (node (lf 127004935774343) (lf 1135043458626453624) (lf 127004935774343) (lf 127004935774343)) (node (lf 13490512007) (lf 1116985074618204200) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 9002839851673342902292) (lf 7852564517) (lf 7852564517)) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3440925) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 900799095143366672) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013061) (lf 1080962874132135988) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 828753601639153702) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3539279) (lf 13624270987) (lf 13624270987)) (node (lf 16174653585) (lf 113260972589096) (lf 16174653585) (lf 16174653585)) (node (lf 62127843434513) (lf 14161117196) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167084) (lf 1062952877159186468) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 136354475212896) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 6789140484234552836104) (lf 1728663) (lf 1728663)) (node (lf 68727329169461) (lf 134152767569976) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88521357615247) (lf 774708756708950046) (lf 88521357615247) (lf 88521357615247)) (node (lf 516127) (lf 1117009263874179100) (lf 516127) (lf 516127)) (node (lf 778271) (lf 720657313769357326) (lf 778271) (lf 778271)) (lf 16980599027))) (node (node (node (lf 10000375941) (lf 3162407) (lf 10000375941) (lf 10000375941)) (node (lf 368683) (lf 7379508356586416799760) (lf 368683) (lf 368683)) (node (lf 1663051) (lf 1117002666804314176) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 936846589766008882) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95117487743109) (lf 3408225) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089971177462849698) (lf 138550008840236) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 132505178595473) (lf 116012436684880) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 8560118003799113007142) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1008893184392282140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 12617580552) (lf 16711885013) (lf 16711885013)) (node (lf 139104664330421) (lf 8560172060188781084734) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15033704592) (lf 109962102112320) (lf 15033704592) (lf 15033704592)) (node (lf 21475369022) (lf 8855211861385427648542) (lf 21475369022) (lf 21475369022)) (node (lf 1013431976714698912) (lf 1071960074937548814) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1139548161054703836))) (node (node (node (lf 13355835527) (lf 3506487) (lf 13355835527) (lf 13355835527)) (node (lf 12684992683) (lf 10603446300) (lf 12684992683) (lf 12684992683)) (node (lf 12249124497688330010636) (lf 1135030259721961536) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 9150666052579048063144) (lf 936856485370658884) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81605370651179753903570950) (lf 3162479) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11363716797751741530132) (lf 123157516910646) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1744981) (lf 1062965522482430002) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171752) (lf 1062952877561839658) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 927840484519739420) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810643) (lf 882793497290637324) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 130857453863016) (lf 17114783987) (lf 17114783987))) (node (node (lf 99517413499013) (lf 1008922875703066708) (lf 99517413499013) (lf 99517413499013)) (node (lf 954873085387358340) (lf 8855337962174994251806) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925283) (lf 9002749779680795328532) (lf 1925283) (lf 1925283)) (lf 1148555360443547838))) (node (node (node (lf 110512261177481) (lf 3260741) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707709974640019669132) (lf 98966650126366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532684431) (lf 9371954912317672259668) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 8560036937906308562980) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3506553) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 131954818023496) (lf 103915996881045) (lf 103915996881045)) (node (lf 729111) (lf 13959323728) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 1071960077353467954) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579283) (lf 17046683715) (lf 10671579283) (lf 10671579283)) (node (lf 16912982196) (lf 138546787123228) (lf 16912982196) (lf 16912982196)) (node (lf 794717) (lf 97865930522636) (lf 794717) (lf 794717)) (lf 136904835801273)) (node (node (lf 1035920284480454790) (lf 94567664025616) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 8265042159511796252716) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1098981673104474132) (lf 15638241477) (lf 15638241477)) (lf 3178765))))) (node (node (node (node (node (lf 1138821) (lf 3375377) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 113259361976336) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 8265096202707324796972) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 127553281785876) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812294115631238) (lf 3375437) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7449600043) (lf 116558836432926) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092016033906830) (lf 9372081019704308629600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194605) (lf 846774597486788644) (lf 7584194605) (lf 7584194605))) (node (node (lf 88520417992845) (lf 3391869) (lf 88520417992845) (lf 88520417992845)) (node (lf 9002857885867424759972) (lf 123159127523406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 974919) (lf 7674476113383164837896) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 855787295641944120) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 10939269148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 1080973869248479260) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 1071960074803331084) (lf 6241820701) (lf 6241820701)) (lf 1121531562716496056))) (node (node (node (lf 1409359877) (lf 3408159) (lf 1409359877) (lf 1409359877)) (node (lf 12416524453) (lf 6641539514444890226704) (lf 12416524453) (lf 12416524453)) (node (lf 128106595131529) (lf 900819985864589366) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 11141382182) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888523) (lf 3490133) (lf 24740957888523) (lf 24740957888523)) (node (lf 16107536528) (lf 138549740404776) (lf 16107536528) (lf 16107536528)) (node (lf 6510223377) (lf 950357387842568212) (lf 6510223377) (lf 6510223377)) (node (lf 1957999) (lf 104464611000356) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 107212047613968) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 139654083887216) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 6789149491433807593480) (lf 2023575) (lf 2023575)) (node (lf 136905641320629) (lf 1062957276816310340) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8191075032088930599054) (lf 927831144039825438) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672799) (lf 1117024657037197340) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 10738581518) (lf 1843297) (lf 1843297)) (lf 14020088513050675347548))) (node (node (node (lf 13221798021) (lf 3359023) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 900799095143661584) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 1080977167783411776) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 936849888300892216) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 94567463469188) (lf 3539297) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638579237) (lf 113261777895476) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898670280) (lf 1728672) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017742) (lf 12617826342) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801187861) (lf 524323) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 900812289282998300) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 8560226073697495678984) (lf 761931) (lf 761931)) (node (lf 9150688575524852891828) (lf 8560226106682844512324) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1351843) (lf 138549404860480) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 7822239229252087496734) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 130851414065166) (lf 1892581) (lf 1892581)) (lf 1139544861982818492))) (node (node (node (lf 40134925950983) (lf 3522875) (lf 40134925950983) (lf 40134925950983)) (node (lf 130303739125925) (lf 524316) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 1144052852273938496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 1098992669026058320) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124972175) (lf 3441009) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996995749) (lf 13422362688) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726246480931749908) (lf 116011631607876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 8707800044979138199594) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691175943) (lf 16107044899) (lf 3691175943) (lf 3691175943)) (node (lf 136351858475188) (lf 954863182198259740) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827019) (lf 846766899294666764) (lf 1827019) (lf 1827019)) (lf 2039929)) (node (node (lf 8412526040113556504708) (lf 1144030866671910996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302198343) (lf 8855446048566051340318) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 6789203541226405904404) (lf 7852597349) (lf 7852597349)) (lf 3195139)))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 136349106503696) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 9372062976718496792620) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 801730904363253796) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3490125) (lf 2885804043) (lf 2885804043)) (node (lf 7449403407) (lf 138549069316126) (lf 7449403407) (lf 7449403407)) (node (lf 7583965263) (lf 950357387305697292) (lf 7583965263) (lf 7583965263)) (node (lf 132507057873069) (lf 8560118002699601379364) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114908697059465) (lf 3506557) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 139651802185806) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 6124985639985762959368) (lf 1777875) (lf 1777875)) (node (lf 68727597867109) (lf 12617973816) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1279072873654419468) (lf 116559171977244) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 69823350956087) (lf 1008919572671741980) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 104463000387596) (lf 15101305045) (lf 15101305045)) (lf 8389615731))) (node (node (node (lf 2483134469) (lf 3522847) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 756683906530738192) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 9298113876334496874550) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500755017) (lf 882798996190953514) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1946296333) (lf 3359067) (lf 1946296333) (lf 1946296333)) (node (lf 3691421747) (lf 11543248940) (lf 3691421747) (lf 3691421747)) (node (lf 62127843385361) (lf 1062965520469164052) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523751535) (lf 129753378816036) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422724115) (lf 10940039198) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322675) (lf 756691601501437980) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 8560090965708674318344) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028053) (lf 1071971073140834384) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8191210140077751713934) (lf 878300894926897196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17047216310) (lf 1144050653250650140) (lf 17047216310) (lf 17047216310)) (node (lf 1585320401457348688) (lf 846770197963816974) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675347548))) (node (node (node (lf 2617319431) (lf 3375413) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 1116971880478670864) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315480589) (lf 1008922871206674496) (lf 7315480589) (lf 7315480589)) (node (lf 136904835899593) (lf 104466222415934) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140973575) (lf 3178857) (lf 1140973575) (lf 1140973575)) (node (lf 64324987412517) (lf 136351522422836) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080987069898621072) (lf 122608164306980) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1144046262788341966) (lf 129753513033766) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117110136283269) (lf 13423108168) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136297) (lf 819749693805658140) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007699) (lf 846754804666581004) (lf 1007699) (lf 1007699)) (node (lf 8523817079) (lf 129755526299716) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351717) (lf 1008916280780783688) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 927828389891932190) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 828750302298963988) (lf 1876131) (lf 1876131)) (lf 14093884496544365527102))) (node (node (node (lf 9740205152082650513412) (lf 3440961) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906218149) (lf 15033171996) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644899552838074382) (lf 8265096221399022469198) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726091) (lf 1099008062188847212) (lf 15906726091) (lf 15906726091))) (node (node (lf 927820697673220230) (lf 3539313) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702322573461) (lf 16107044928) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 1540179) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194345) (lf 130853293113386) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282224791) (lf 16644595832) (lf 12282224791) (lf 12282224791)) (node (lf 1414164371210584090) (lf 1144014369366392860) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 2056403) (lf 91268860657676) (lf 2056403) (lf 2056403)) (lf 13872496543863466033208)) (node (node (lf 3691307015) (lf 1135030264486920288) (lf 3691307015) (lf 3691307015)) (node (lf 6912794631) (lf 927833887450071080) (lf 6912794631) (lf 6912794631)) (node (lf 7315693637) (lf 846777894947979284) (lf 7315693637) (lf 7315693637)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 756683904920027152) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 927840484519837748) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1044925284241702948) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3440975) (lf 11476770955) (lf 11476770955)) (node (lf 1360147564766511118) (lf 100066832859176) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 44535523123217) (lf 950367282910494732) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091565) (lf 882808892064038948) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417976457) (lf 3408255) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855654) (lf 138552693194836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777815) (lf 1062937482117349384) (lf 1777815) (lf 1777815)) (node (lf 66528306044981) (lf 107764488110136) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10551960982613777399822) (lf 138551552344092) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516151) (lf 1144027563506122780) (lf 516151) (lf 516151)) (node (lf 794719) (lf 127552744914956) (lf 794719) (lf 794719)) (lf 1007731))) (node (node (node (lf 10000343173) (lf 3260709) (lf 10000343173) (lf 10000343173)) (node (lf 15637749897) (lf 9371720687753653223440) (lf 15637749897) (lf 15637749897)) (node (lf 8560262138234951729288) (lf 954873077803057216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 11409817642) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3020136461) (lf 3539291) (lf 3020136461) (lf 3020136461)) (node (lf 100617462112403) (lf 123156845821996) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858284177) (lf 122607493185586) (lf 114912858284177) (lf 114912858284177)) (node (lf 110621361578709332567834702) (lf 93469628776486) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12013723795) (lf 11544059948) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 900806791724777500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 936852085713534984) (lf 8120901705) (lf 8120901705)) (node (lf 136905641074869) (lf 15839232108) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15033704606) (lf 1135007172595253302) (lf 15033704606) (lf 15033704606)) (node (lf 175926223028280) (lf 7379472335485979164702) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714764496) (lf 846777894545326094) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 139104664527037))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 1351104630041640972) (lf 8265069165716397735952) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7315431437) (lf 1144030862041055296) (lf 7315431437) (lf 7315431437)) (node (lf 132506789159081) (lf 134153036365940) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2080497675) (lf 3195245) (lf 2080497675) (lf 2080497675)) (node (lf 64325255864341) (lf 109963377180726) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728707) (lf 828760193541537842) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 855787294702420010) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 14227767331) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023593) (lf 819754091852234780) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 765699906978791436) (lf 1007643) (lf 1007643)) (node (lf 17114800375) (lf 129756331606096) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274414894044026257412) (lf 1144024269602144328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 1116979577060065310) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 6567779561946705330196) (lf 1892515) (lf 1892515)) (lf 140204578824383))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460010125) (lf 17046683676) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717255) (lf 9372062995410194464846) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 6789149506826970382372) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3408249) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 113263120072776) (lf 101716973625493) (lf 101716973625493)) (node (lf 729171) (lf 14966833214) (lf 729171) (lf 729171)) (node (lf 16175145169) (lf 9002839868166017318962) (lf 16175145169) (lf 16175145169))) (node (node (lf 2080612379) (lf 16913031292) (lf 2080612379) (lf 2080612379)) (node (lf 11585104751532353863706) (lf 123151745286172) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 9224371956932425629850) (lf 7674611223571009454092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905775456441)) (node (node (lf 127005875298439) (lf 9663905808) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503843527) (lf 1134999473396121640) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 101165002326036) (lf 6778560549) (lf 6778560549)) (lf 3227913)))) (node (node (node (node (lf 1597587) (lf 3473693) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 927820693310242832) (lf 12416524455) (lf 12416524455)) (node (lf 128107132035269) (lf 1116991671687970868) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 103365234393126) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476885643) (lf 3375445) (lf 11476885643) (lf 11476885643)) (node (lf 16174620817) (lf 116559507521576) (lf 16174620817) (lf 16174620817)) (node (lf 6510223433) (lf 116011094360078) (lf 6510223433) (lf 6510223433)) (node (lf 1080994218402152620) (lf 1071960076413943844) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114909770817677) (lf 3539327) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107957927) (lf 138553498501216) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 846766899026231304) (lf 1827015) (lf 1827015)) (node (lf 112434676557187077582389300) (lf 1071961177536184382) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 105014166282395) (lf 86865713848350) (lf 105014166282395) (lf 105014166282395)) (node (lf 1040447) (lf 1135023662652096540) (lf 1040447) (lf 1040447)) (node (lf 1843423) (lf 6789068429939049660430) (lf 1843423) (lf 1843423)) (lf 16980599019))) (node (node (node (lf 11074117765) (lf 3375405) (lf 11074117765) (lf 11074117765)) (node (lf 352267) (lf 7600869285471334072336) (lf 352267) (lf 352267)) (node (lf 647243) (lf 1135017065582231616) (lf 647243) (lf 647243)) (node (lf 108807751456828358694338600) (lf 1062947379332612146) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 774698310208405636) (lf 3440993) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929043885775664726162) (lf 139649520484396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 122609506451536) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 101166210285606) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004465171) (lf 12214255651) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 1080950779503951900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 7231979435594699227144) (lf 15101272265) (lf 15101272265)) (node (lf 134705544077493) (lf 107764890763326) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 303139) (lf 113260637044800) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 9150359766565317345310) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976446263456) (lf 12617629710) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1139548161054703804))) (node (node (node (lf 11208417415) (lf 3178809) (lf 11208417415) (lf 11208417415)) (node (lf 11611234445) (lf 11274616860) (lf 11611234445) (lf 11611234445)) (node (lf 12249124504285802479628) (lf 1144037459110920256) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8855486620552901755048) (lf 1062957274937262148) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87420906365067) (lf 3211631) (lf 87420906365067) (lf 87420906365067)) (node (lf 103916265447603) (lf 131953610063926) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327135043605) (lf 116011094704184) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 1071960076816597034) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080563219) (lf 15033172003) (lf 2080563219) (lf 2080563219)) (node (lf 136901614297257) (lf 1116991671687872540) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810635) (lf 936836692819181580) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 134155988795496) (lf 16577880247) (lf 16577880247))) (node (node (lf 6641602578041397330052) (lf 1008922877850550356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 9150512888952648220702) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990851) (lf 90169885884436) (lf 1990851) (lf 1990851)) (lf 1148555359906676926))) (node (node (node (lf 756683911430455428) (lf 3375433) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228210727) (lf 100066161770526) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125297862) (lf 9298239993616737894484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930667) (lf 91270471270436) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10035389073414974177288) (lf 3539321) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702859460773) (lf 136352864600136) (lf 134702859460773) (lf 134702859460773)) (node (lf 680007) (lf 1099008065611399276) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 12617924658) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579275) (lf 17047249022) (lf 10671579275) (lf 10671579275)) (node (lf 16912982188) (lf 139646432968732) (lf 16912982188) (lf 16912982188)) (node (lf 8389402717) (lf 101164465455116) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933528)) (node (node (lf 8486322021408760414342) (lf 98965710602256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 9150485875051465343020) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 12617678868) (lf 15638241445) (lf 15638241445)) (lf 3195149))))) (node (node (node (node (node (lf 1204357) (lf 3408145) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 116557896908816) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 9150593961442522431532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 134150351650836) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812294115631236) (lf 3391821) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7449436175) (lf 123155906297886) (lf 7449436175) (lf 7449436175)) (node (lf 1712209) (lf 950360685572194312) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 9002812838871671652388) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 131955220676686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 581655) (lf 76974940848136) (lf 581655) (lf 581655)) (node (lf 68727597867123) (lf 1044938479991849016) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1279072873654468628) (lf 13086752796) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8523358271) (lf 1117002666804314140) (lf 8523358271) (lf 8523358271)) (node (lf 1024093) (lf 12617613324) (lf 1024093) (lf 1024093)) (lf 1121530463204868280))) (node (node (node (lf 2483101701) (lf 3440927) (lf 2483101701) (lf 2483101701)) (node (lf 11342749833) (lf 711647910256951312) (lf 11342749833) (lf 11342749833)) (node (lf 128107668971721) (lf 927841584031465526) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 801734202898137130) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1946263563) (lf 3539285) (lf 1946263563) (lf 1946263563)) (node (lf 16107503760) (lf 139649252048936) (lf 16107503760) (lf 16107503760)) (node (lf 7583965201) (lf 116011094409236) (lf 7583965201) (lf 7583965201)) (node (lf 7584211051) (lf 8560226089090658467876) (lf 7584211051) (lf 7584211051))) (node (node (lf 7674566190327676371080) (lf 1008913528579162128) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 138555109113976) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 846767998537875464) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664576213) (lf 13154877508) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140627843104918) (lf 954870333990141982) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 1135039055815114780) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 846766899428884494) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065756268))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053936882281627786) (lf 927820693310537744) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1053955576127045770) (lf 1117005965339246656) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835915977) (lf 1044936279357980728) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 94567664820356) (lf 3162467) (lf 94567664820356) (lf 94567664820356)) (node (lf 31339638579221) (lf 116560312827956) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229322158224) (lf 1826976) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1144046262788374758) (lf 8560226090190170095654) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10182981046450943836164) (lf 1335360) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136309) (lf 927833887449874460) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 114358336749576) (lf 1007709) (lf 1007709)) (node (lf 9298262528114529304756) (lf 8707800059272789360708) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 139648916504640) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 8264961087021922041886) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 738678309751390228) (lf 1925349) (lf 1925349)) (lf 2089087))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884139) (lf 13422362652) (lf 130304812884139) (lf 130304812884139)) (node (lf 100948774286038799349235726) (lf 8855365006862502707272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742763) (lf 13959954512) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 3457393) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859460787) (lf 13825065024) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510330671253) (lf 127555966140499) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107217) (lf 8781587021274110623786) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546515) (lf 16107044931) (lf 10671546515) (lf 10671546515)) (node (lf 136351858475176) (lf 1008906378532012060) (lf 136351858475176) (lf 136351858475176)) (node (lf 2056415) (lf 7010501415318493364236) (lf 2056415) (lf 2056415)) (lf 66528306077753)) (node (node (lf 1368103) (lf 1080987068958376032) (lf 1368103) (lf 1368103)) (node (lf 6912811079) (lf 9371954882630858309662) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 846774596413046804) (lf 7047258181) (lf 7047258181)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 138548129792016) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 819754092523339828) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 828752502127525924) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033517067) (lf 3539277) (lf 5033517067) (lf 5033517067)) (node (lf 7449600015) (lf 139648580960286) (lf 7449600015) (lf 7449600015)) (node (lf 5436465169) (lf 950360685840629772) (lf 5436465169) (lf 5436465169)) (node (lf 139104127639725) (lf 9002839860469435924516) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10805715087) (lf 3539325) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796967) (lf 123159530176596) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 846758102933078024) (lf 1827033) (lf 1827033)) (node (lf 68727597867093) (lf 7231979461982978293816) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302559) (lf 116561319460892) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1080977167783411740) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 107761535320076) (lf 16980386013) (lf 16980386013)) (lf 8389615723))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 6715389541134645952528) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 9371954895824997842998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738633) (lf 1044928582776586282) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3020038157) (lf 3391835) (lf 3020038157) (lf 3020038157)) (node (lf 3691405331) (lf 109962706092076) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192721) (lf 14161182740) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 134151425392676) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 810734797835190300) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901717) (lf 8560117987306438590472) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028021) (lf 13960183888) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 123705863954577) (lf 900819991971561526) (lf 123705863954577) (lf 123705863954577)) (node (lf 139650796011678) (lf 1144052852273938460) (lf 139650796011678) (lf 139650796011678)) (node (lf 1585320401457315920) (lf 93468018163726) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1711436585663037532))) (node (node (node (lf 2617368583) (lf 3391797) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 1134986279256588304) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315529797) (lf 1080980466318344256) (lf 7315529797) (lf 7315529797)) (node (lf 136904835899561) (lf 127555966599272) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2080514063) (lf 3211625) (lf 2080514063) (lf 2080514063)) (node (lf 64324987412501) (lf 138550545711156) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 116011094556710) (lf 696403) (lf 696403)) (node (lf 1144045712696983758) (lf 6789203553321033809962) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 98966046916740) (lf 13423370312) (lf 98966046916740) (lf 98966046916740)) (node (lf 35737953542185) (lf 927836086473162780) (lf 35737953542185) (lf 35737953542185)) (node (lf 679963) (lf 846758103201513484) (lf 679963) (lf 679963)) (node (lf 8121147447) (lf 8707908152260916215888) (lf 8121147447) (lf 8121147447))) (node (node (lf 88253503491431971867082756) (lf 1080973874818842696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5704851525) (lf 954849988058808350) (lf 5704851525) (lf 5704851525)) (node (lf 1925351) (lf 103364831641620) (lf 1925351) (lf 1925351)) (lf 14093884494345342271550))) (node (node (node (lf 92918464454791) (lf 3473729) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992653) (lf 16107044892) (lf 12684992653) (lf 12684992653)) (node (lf 131405666967755) (lf 8855392031758801862734) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726059) (lf 15839002732) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394321764490) (lf 3277173) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103916265447589) (lf 16643981376) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 1728700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194321) (lf 846777896961245234) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282159239) (lf 16912449571) (lf 12282159239) (lf 12282159239)) (node (lf 1414197357364789290) (lf 109955995140124) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 2056395) (lf 846770197829599244) (lf 2056395) (lf 2056395)) (lf 13872496543862660726840)) (node (node (lf 6912663591) (lf 1144037463741677664) (lf 6912663591) (lf 6912663591)) (node (lf 13893181639) (lf 1008898681950699560) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 7231952420594004721684) (lf 7315693605) (lf 7315693605)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 774698303697944592) (lf 11342766245) (lf 11342766245)) (node (lf 114912455614601) (lf 954862082686713908) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 11007164452) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3457359) (lf 13624254603) (lf 13624254603)) (node (lf 11611218065) (lf 11274813480) (lf 11611218065) (lf 11611218065)) (node (lf 62128917192783) (lf 1062926485121818636) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 936852087592583204) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731940489) (lf 3441023) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 139652204838996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 10738532360) (lf 1728711) (lf 1728711)) (node (lf 66528305913909) (lf 127555697705016) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960982613777367054) (lf 139651063988252) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228309023) (lf 1008922871206674460) (lf 4228309023) (lf 4228309023)) (node (lf 778319) (lf 129751768203276) (lf 778319) (lf 778319)) (lf 1007723))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 6715425569931664982032) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 1008916274136809536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 828760198708920370) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133602945179827) (lf 131952938975276) (lf 133602945179827) (lf 133602945179827)) (node (lf 132506252353743) (lf 116010826072120) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 8560090982201348735014) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013756563) (lf 13087637548) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 927828389891653660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1044938476770623496) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 15973449838) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123156108132496) (lf 1135014320695902262) (lf 123156108132496) (lf 123156108132496)) (node (lf 175926223028280) (lf 7600833264370896437278) (lf 175926223028280) (lf 175926223028280)) (node (lf 8302034753247350751392) (lf 855787292823371790) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 139104664395965))) (node (node (node (lf 13355786375) (lf 3408183) (lf 13355786375) (lf 13355786375)) (node (lf 1351139264859291660) (lf 8855364976076177129488) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12249124504285802479684) (lf 1080987063388209216) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 136904835670185) (lf 1540256) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2080497671) (lf 3244397) (lf 2080497671) (lf 2080497671)) (node (lf 64324987297813) (lf 113261912113206) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 116011094655026) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 882808892466692138) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087049461892) (lf 14228414548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308765289750364200) (lf 98960341893148) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 104576584825608356753915930) (lf 828750301762093068) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130791) (lf 130855843250256) (lf 16712130791) (lf 16712130791))) (node (node (lf 99517413531813) (lf 954876381639639118) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 1134993975837982750) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 6789140490831622602772) (lf 1990891) (lf 1990891)) (lf 140204310388927))) (node (node (node (lf 110510650499205) (lf 3178821) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 92369580261406) (lf 130304812884133) (lf 130304812884133)) (node (lf 113813078204559) (lf 8855446078252865290324) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 846768000416923684) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898509) (lf 3424633) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 116561655005256) (lf 134702591025317) (lf 134702591025317)) (node (lf 729159) (lf 1062965523690389572) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 101167015591986) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 237595) (lf 17046683683) (lf 237595) (lf 237595)) (node (lf 139100905971885) (lf 131948912050204) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810525) (lf 93467883945996) (lf 1810525) (lf 1810525)) (lf 136905641238713)) (node (node (lf 819747502366670982) (lf 86871082516496) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893165191) (lf 1144006672785080360) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 855787293226024980) (lf 15906709733) (lf 15906709733)) (lf 3293449)))) (node (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766217) (lf 1080943082922541072) (lf 11342766217) (lf 11342766217)) (node (lf 114912455598217) (lf 1135006070465888308) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 936839992696242214) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3391829) (lf 13624500363) (lf 13624500363)) (node (lf 11544101008) (lf 123156577386536) (lf 11544101008) (lf 11544101008)) (node (lf 7583965257) (lf 855762000096509966) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063399415980) (lf 1098981674178215972) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14026940557) (lf 10939924496) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 139653010145376) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023647) (lf 8560027915313891016712) (lf 2023647) (lf 2023647)) (node (lf 112434676557187076642734132) (lf 12752224318) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 105014166282391) (lf 89620801388574) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341855) (lf 1144030862041055260) (lf 8523341855) (lf 8523341855)) (node (lf 1827023) (lf 846758103335731214) (lf 1827023) (lf 1827023)) (lf 17114816755))) (node (node (node (lf 13221601413) (lf 3391789) (lf 13221601413) (lf 13221601413)) (node (lf 876587) (lf 819734301314039824) (lf 876587) (lf 876587)) (node (lf 614411) (lf 1144024264971190336) (lf 614411) (lf 614411)) (node (lf 108807751488355205487591464) (lf 11946688562) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 79174300680324) (lf 3473761) (lf 79174300680324) (lf 79174300680324)) (node (lf 1089970077883973778) (lf 100067638165556) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123709085524113) (lf 130852622024787) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735759) (lf 855787294433984550) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46731190509587) (lf 12215148598) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 1116979577059786780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 8560145008904202862600) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513108) (lf 8781587032269226901566) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 319523) (lf 116559171977280) (lf 319523) (lf 319523)) (node (lf 21475369016) (lf 9371720695450234617886) (lf 21475369016) (lf 21475369016)) (node (lf 843877) (lf 8560226076996030562318) (lf 843877) (lf 843877)) (lf 1139548161054572732))) (node (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 15906218155) (lf 11543085084) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285802430476) (lf 1117024657037197376) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 9150634525732254580904) (lf 13154648132) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113809185431691) (lf 3244399) (lf 113809185431691) (lf 113809185431691)) (node (lf 101716973740197) (lf 136351656640566) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 950367285863284792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171728) (lf 12617859114) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3691175955) (lf 15033720928) (lf 3691175955) (lf 3691175955)) (node (lf 136901614280873) (lf 100059853537308) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056413) (lf 1044923083876270092) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 130857722298476) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412526040113757855906) (lf 1080980471888609364) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 8855392005370522796062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 8560036929110215540756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1148553160883421374))) (node (node (node (lf 900799099506311300) (lf 3408201) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2886000655) (lf 10603724830) (lf 2886000655) (lf 2886000655)) (node (lf 8191291231262545068174) (lf 9372026969911710318676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194667) (lf 846770199440212004) (lf 7584194667) (lf 7584194667))) (node (node (lf 1225023080250851340) (lf 3187075) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460757) (lf 138551887888456) (lf 134702859460757) (lf 134702859460757)) (node (lf 974931) (lf 15839420524) (lf 974931) (lf 974931)) (node (lf 16577880243) (lf 104465550524466) (lf 16577880243) (lf 16577880243))) (node (node (lf 86871821664394) (lf 107212987154460) (lf 86871821664394) (lf 86871821664394)) (node (lf 1564735) (lf 927851479636181020) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 882808890453426188) (lf 6510321693) (lf 6510321693)) (lf 1121531563521933496)) (node (node (lf 1035927981061849222) (lf 100065222246416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 8265069181109560524844) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 104463537258516) (lf 16443613413) (lf 16443613413)) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p35070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeea86ec3a30f95436e2b987be90b323e442c50d98eae1d4c2ef50d79efe420a86ad0430325434e48389050f5543463c5907ea19f1e4c83f50cd90d221c448988c3104623040c985490b5541fe1c6907f210941068208910a12b425441150cb88e61b22864c7a10f3e177a863c4d70f3e1c0a862c5f70cb9430e072847ea183134c27750bf82c641ba85ec8711056065285dc4d309d542e646188c0a16f19a4372901ea16b04cc15c408782ee061a042c0850006021a859c58f0f7d41463259050a163208c48990af90d20eea7f4c6150bee3fa2856c6a50dc142ae27d85aaa15321d446250a7855a3bf2852c35b0755428e39287330bbd42663aa85a10e421cac3cc9098a143166c1cd8192a0b3133c82c50698afa41a284fc8bb120e241484ec7910f51426e1568ef8a1331f6484bc6b70d76177a82ec59920b9425648988b8a0bb16ac45c89131046244482e50798b3241e282fc58b20bd424e0be80dd034942467b4908f8772423646088c310e1422e2a086510f09422645c908792262442842c5990ea20e343e550838b321d441d287caa0bf0e4c82f50818f9641fe488891320fb21a41dc507b8d5a1f3283cc57d207a419448284f9120e22ec2d550778ea20e34832505b8b3a416a83ac3ef086d41ce7c787a8a0e3241c482506f8b360e140bc8192a0db242445084e2913f227c835c90710fd41a63c887a91f1e3da2450c8f91141419e267852b09c619047b450658b321e2c81e87cb20c72414830c9071229417e2cc878b207a24144838825122a41760c985090f95416e29f9048a0b3138c82bc8a111f2206c0c350558c2a1f62829c7a90b563e3e7c78904a0a31d542d086430bbe1e8435b87d8a09f134c39886710bbd4136390872b0bbd20ae461882aa097241c40c50498b1e16e2823c5250f0123ee46088c311f541161c58f6b20870ee44119041922621a281fc5a10eaa1f6a81ec78b0f5140ee0ba8f6b030e40e641190379226205a351c59d0d4540d63aa90338e6a40c629d8780a05f11147c3502d812a3f02815c6250c46149a814c6750d8d40063b087da9fcf071c3128fe69f3f071c7cf83270a4e18948004f9f838e07e41b187571f3d409e2ed85cf00aa07ea812c03b0189408e2fb865aa04317e432d501f8bee1a7280ec1070179406e2a08780a03318843635017813a15d2063c5ff0f7d030e0618005018d40562a085269f97188433a8fcb03fd404e3378242a0231bc42fb861b0442196a805c1cb2015403e334827aa01b186c11088d89f5b14442898faca01704cc1768fc2a01306841d550078b1a13ba802c7592007150432b8782a003017c0fd4fff812603127fec00301d53fee1f884369ff304cc7fbc03b029d3fd612e80950481091e12e82469fe31b4c7f84ff3878213741e94ff18cca1a227f7c4dd02913fb629c85269fd717e432e4fe98dca19727f3c05f03f93e7e31285268f0f010c7cf477f8efe144c3c3469b8cd21a6a3fec9010ff91f8e3f180008fcb1f940004fe58cee15d27f1c1c500820bec0f24fe18a7213ba424c8ff10911ef63de855f0f890f861e383e09fbf017c2934fdd8c2a196a43dc87b11df238447747e7825a21ec3f3881302913f6e0e2803d04ea077246cc05903f51fb63f688d8907723fc41d4fd9838a011430481e29197170c3f688ca88f70f2402d847b0c3e0fe27ebc66b0cda15d20fac5df003e07d42ef801f0ec605bc19e4fd5838a181c37e81e5000e0af27e9c6fd0e813f3610b81c51fa607842e285c71f993f4e001800503f6173c1224fd18cde091242ec84911fe21727e7c3c7008a18241ee4815878e011430483de8fd705243f588149f9b07ec7e5c00d0489200645b88009f930714022860903c1235e46b883391e220ca7e3c5ef005e07527e2c679013e091a7e1c6fd057d3f0633a82448d47163429b85b68d3f1a7c2e386a29f7f20147dec9131045319e30087ba81e3142c41388f9115503be077800d01e1294652884a1093e122452b4a5198ce294c2468a5098cf129c2478c669f770d541a58a949f730d345694f4f893e18c47a74fb78dfa17e439f4fb5813219bc1244fb38e9a1dbc7d8c3bd1f5f23dc47c886c9f5b16742d987d90ade11f2441c8e911053eae2ce853d097e16da331ca81151218c454546618cc617143304fa98b3a134c29b85269f4f167429f85b89f13167c7c44fa5812a097405e4fa3884210442934fa18cea1b2221cc17d003d10ce21c851108653e7e1e384e90c0a0f827cdc0cf1f3519c633986710ae93e7622185750ce212127cdc0d31505190645d863f920e227a2dfc6410b7e18fa7ccc17d01413e5e2c284e1030a3e5645088f910353e4e2bf81850b523e4640c8f8f920e22ea7c6c43d08b122660e281c704711fbe3f788989f1714f42ce84b11f0e15742da45038a12140c3e54f8987de120a7c3c3ef0b3a12c423f4f858e020afa366c67504911b2e36685cf0d953e0e2cd81790f2606547c0c7cb1eff20ac461891a9efb05dc1b84f7b813a091a7bcc16702f606b27bbc5f90cb13dd61a883b89ee702b407f4f6b8b3605d47b54f718d1e1a5c2ef4f6f86860e0418bc2ad062d3db615682da9ed70e2c7b24f698b2a14ac2bc85aa9ecf2bbc56f834315993d960b18192812f15ec25284588127024c04b85749ec704cc15e41d1837a07427b0c03b017d) (ReplayFast.packedGroup 6 0x1e6481f837f0eaa16843ec893702ee24d480091d117fe2ee249acaad118228cc548893513571e643aa85a10fb20d041a787810e5e1c8439589ab135a425a49bc5a5146623043cc87550b421f6435f86bb207e24dc80091bf036a0de47208cb906460c6c29383c907f200448bc4937918228cc49ac755126a1df43c2872f06c124d64608a330f321d542d087d90c961b945fd872f0f021ef43dd82dd0ab61c0c49b8935212d2fee1bc83611e1928ce4608aad152245fc8988ab517f628ca8d8c691236145fe4608aad15222fec5198abd155a0e1c55a91d10b1e2ab454888c117f6168c2da91d3090e27ec8bf83b510de23a4404919f815a04025fdc349230646fc5554a33957a0e1c3c991c709f24202460caad15222304519853d17f5301e0438bfda3360ed2519ca91155a230460387990a26143c3ec86bf0fb60dfc519919f156a05dc5fe916b956229e485ec59721792ff68e9829e904321d441048c1955a2a44460913117f72ad48b58ab891832a4455688c117f628cc8e88ab494671e648b58a3317f92fee8e78bfb23a3163c8d148c195222ab48e887992002230414f8ab523a7163c88148c1946623045fe51d195222ab4603d19f1572302455e4bfb980e2fea8e7cab90a6647368e38abca3631a2c2ef48c18b2a441c46088c310e20e0c8e651318b1e44625ffc59b0d7e2ffc85ec0d921793d961788378981316643c99130980f301c60486370a6a0d543a68793070e300e3b788f31223244c2cc89110f952fe62ce904894671654298817718061d2c5198355220e18dc8e24a3382ee300c3b0859517f20e045198bbd1eca208c48988b9235e473a519c57f0b2a473443888c31182439c8e791a71465300e2d085950fb61f641bf86bf239e22e446089131186208c43891cd2002456c5de91b11805473e298857f0b2a441c2d48491180547368ad8bf923970d2487f51c98a66471e2bf859521c216aa8e2c8fb0edd470e45c91c1922624448dec793237946fe3ac872f06b61e028dec39d20f7166483d50dd8f264372830c751236621868a1906110c146ee2bf8793237305dc1cf905da0ba46de27d84f91f0146d61bc87bca3671e4c1cc90fca20716740d79102a36303640ca51af8b421afc3ec87dd0ec20eaa861c5a307de12d486151ad869a1d3c3b751ab8cf61f0240cc8bb120e20640c450018b460ea480051a98d221ce43dd51a78b461afc07287d90a4243c243ec89110f9450e3c985992285138626784e0a34b02b40c444eb89d60f5434e51a38b3a16e42da91a1898606c28cfc355157146762cd83bd10d221b448988f9104623dc0c985090edd466e825886aa3331a947c450bda17a0ed2402c891100913be29d84eea32f42dc3de50598b0a41628cac3490779464e3c286190a4d46460a29058a31f1d543c0518d879e10128c5c145030d1fa616781868003000445b87e89f8307247e051899f9210ca8aac355071e4552517c0ad145d461e2cd83a51ec9461610a8d20a217166c8854807a096201a452c8c31149203643a880ca3070d3c5544891922622428c0c03500f945fe0338aaea2fb16643a6917c9fa307247e85159874645628bec6ad0dc21f3c8bdd08711c545e63aa909922ef1df48639050a2eb15542a3818689df134c277517389f613e418c516b86aa45aa8b8c4cf0a5e051438b858509c545be056848f01fd45b688b83bea2d7165488391699182230c8b3c871077d239e47488e6a08f145482351658aea43ac22351638eae190c3be51618a4e1df432883f8a2ab16548aa515f87aa13aa7f0c4d30b221cec7f0515d87220ef2277c72d09dd456e1aa83bca2b307a418c515789663e228aad08f220d211e4748846a1ab166c86a51538eda0cde19b8904a2a30e142cd80cf217a0eea8a7cf7522724536838886aa2970e7c7c0c5991f014526891876ca10316648405147829a052c00f51458e22414a8a1c39d0f9545062c887c2a1bf0e0c86f513f8e4e177a882c5950afa1e2c882513d828a161438b9058866f241c47a4335866a149419b513b903e230c48651398f221c443d44f819f02064a89bc7612223168488851358276061a899c4cf0e1e138a898c74d070e4202897c47301dd44b62cc874d070e1e4c3e5912ba0820eea894c70f2139449e1c783b8a24b167488151238c7e23d2890c74d20c9414e2ca85330afa414a42bc37110ae447e4838860a23b133c1e784de90ab244c42a48a9922622a4285511b8eb61d7c2ef50bf8716410c85f50838aaa420a88cc59d097a14f42da511790ea21ca88ac919112f23a444b5113812e154c0c451118f321f6a887c73b0b221efa886c0ad1ac5435e2cd83a521ad442e1d08f64a21302b46b043178e9e0d1c18b51078a6615fc2d551058f9642242d55103898616ea880c34b0b2a14cc2bf85ab1182230c43890ff87020ee287ec2ad1ef943ee29a90f98c621dba87bc599074e41ea2d3c5310952169a87ac61b0cb943ce3cd87bea1e312ec24150ef8f16420a876c64b21d6177a86ec5990ea24372875c68b0f3a1eea874c5fd03bd40de81b8910a1af1e2c86b8f64a1cf14c425585a889df164427750e59226244484250ab90d221c448988c3104623048558192a1c70e4c2cc86ad077621a448988231222064c28487cea00f134c80350e1870e437a416c8751059437e46088c310e2)) (q (ReplayFast.packedGroup 6 0x47ee2a0865723f5494688a8464a49f0f3c2708457249b222c451524b88d644543e6524984fe0dca923c4e10c7e491645d85a8a3a316041e791d109c1490e457891aa483119436c923f8fde23aa835c40520d6115a91ec57f010d48ee0b3801ea4731d3491bc78b0f9548d68ba87a8a4671a0436f42b5856a04e2918c60507b91d262c785ba8e871d242e48742a45f14fc2de522d8f260e5c7c0522b887a119a914c55308cd489e1bf81ac91671e643ee4001800222ca912c53d0b69488e2fd83dca43b48743b4521b8b1a14dc2da5219916e486490d83cd0e0a13ca910c7e3101d487e022860903c948762828404a43718c43b85219910222dc31884050a0a1dba90bc6bf242b1e643ec5213a3e61f62908c43d08c9483e29d877f2176430432791fc829b42ec860814d07b9483622b85510f55482e2908784a3fb010c1ee51af8d5a0e8c3e751918d56119287bc78b21ed45662fd83d8a20f1f943f950f187de10ba876c58d0b71439e01a803909d943360b780570a4d42ae39a90baa0cf04ec278504f82d2007a809c48d0d023fc622b8465112222127e5c64321d93f1e391904e9f73165c8fe44eb89a613aa7ced1a7235d3e5e2c291909f2716548664f838b2a42aa3f3c2c90fcd3db62678f96922716547c949078ea24562480c57920cd23fe2cf8f9c91f30d0c7b648f7873e3e0a478c59f21e123a62ca90e691c3162c81e48db8b2a441a46ac5e31fe1234e0e49012848f072412348c983923f2a461c3551f7121d60de8fc6832b166c0ca45af8b2a16ba159c1c305650f4e1e083d283ab06f40ea44678b2e119a271c4cf09c5137e26784de89cb133c27245ad8b2a16b23e5c5990f9506662cd81988323166c0c841978b36065a3e6c5990f991f262cc87c88fa316643e8446d8b2e11b2235c59708d511962cb846488d3165c23441d3837a074a0e7c1bd039d210e43a884290cb21d4432485390ea214a457c8c3115d202e461880a903f230c40f47f591e21fd23f2c9010fc921e64808878902324044084831920220c2463c90111a9222e474888a901323a4404450b91f2142a45bc8f911ed214647c88509157241c4554887920e221a427c907109d20fe483883e915b244c456485f9226217a422c9131089219e43388d28fef22dc3fb481391c2204a2e1c8ff0b851f8e47f87e2916b23fc46d480391fe200a2e1c8c70b8522ce46485c28aaf22d42ab48b19162155a457c8b30aad22b64568556915722bc2ab450b9156142a8a5c74d0f2605e48a541f1837e07c22d3c5950b4d48260b181938b36064a2d4c5950b510c7e00a82be857b0b8c37e8135063e0af23e7c5990f9d457e2c8915ea0ab168482a50b5839642d2824c5a1209140161ae900491b3071c46c502d839240b27dac1c91f693f0e0e58fc29fab0bac7ea4f8583963e12366c1c90d9907960e281e483c707140f143d9878e0f621efc3c707bd1c0e26b87029ef707247bd413989b204e20efc1c503bd07860e281e083bb07140ee41fd838e07f20ffc1c703fd09060e482408b7716742dd45b98b3a16e22dbc59d0b6d16d62ce85b483f7071c0fd41f9838e07e20fbc1c703ed13ce26984f289db134c27644f189a613c2223c3cb088d0f6e1e383da87bb0f1c1ee447f8b3e11fa2dec59d0b790fe61e483f88493072412442438392090a122c1c9048912062cf848088fb167c23e44838b3e120a242c59f09091f862d087e08fb316843ec47dd8b421f7215fc1cb057d0b060e582c0857b072c15e42b983960ae215dc1cb05753d8e0e58f628357168c0d541a58b4606920d3c5a3034d06a62d181a88fb716843ed47df8b421f7a903c799207d431e3ad90c6a01b071c8064fc583923f127e6c2591f993de62d18f78a40b00e403e52038f021dfc8b1875321d948063d0879f0d764144851877e835b168c0d651ff87e2149a8fec1910aa6119a8fdc3ef096a10da8fcc00f02a947de2a091f58ca21df28afc4d30e6e457a82ac75f20a947ce39b8727212d47c63cc90008d171a2c88d47c58d221ce43e251ef8b3e0fbc29351ed85aa0b5c74551eba23e2092849c5a3212547a60b68338a0db1c6c83651e78b3a150425e85bca3cb22ec482c907120a478e2c5909ca3c3162c04351cd8e3647328efc17521ad4776486888d91862232836c4cf0b1641b28edc8a512194766382877ea3af0f947c6840720d741ac443506d8f52051483651d58f021e143929050a3a3227c20251cf8d023cd2885c0dd01c2007a411c9131046442a8e6c58b232116ae2ca85aaa38f05d488551838e1e414a8bfc34d0e9e1db2829c79120a545e61ce9104a2d7241c48287a8a1d323d43b450a98efa1eec314867b0db92ffe178836090e721cc1504bfb838a43a25dcc633233928ce1c183ba935b04ec86049ab870a435427d919c926b14ac8e348c18f3a1e6c2ef4873955a2a4446089350a1e144c294853f156a47343cc87d910e60d048c1872f126f1bb43bf4873955a24d429488c10a7e2ad48e687990a26143c3ec86bf207e0dfc0bb8937118224d42948aad0a7e150455a857f239a1e64289850f0fb21afc439488191f22202439c595155e2aac55890ff092221cc85485a8926b23045568a91146616843cc8755207e1f641bf86bf135624d4328877d0f0a1cbc1b08177126f40048b5493595222ab44608a331356) (q (ReplayFast.packedGroup 6 0x44f29f4c60303bd4b2e2c480b50315063631092ca8307060c2a4818ca7cf12942518a0aa7cb14cc2d553e384763b7a9f0c5910d221cdc3dd53df88d24f762a285a8a7b71f743ef875f21914f662bd84a30b5103a607480e7003d4f5e01f93d5812202fa889c8bb110e412c2bf9112a7a7010402284eca7a3174c2ec86c8a79f19649e6c5c70d914cae99585aa848b1f0412287bea79715f42d4454b9052225c413859b01a20f94285854b08cd4f262a88464a78742ec9e190c0a78f3dc43e046ff85761c0437f87daa78b430485d81332787010c0a753c18982195421b53bf800602fa0b5c52302d611fc222801ea4a314e421b52138b9e196221cc3a30871442e01d803f09d910e635983e5087a49443e841a9a76606a2122c7990d16484a0d5c2451f8a3f920d4d10b276606ac0d4816b087101d688d87de80df01d4037801ea6d700f49b553bd812203b29ddc63b2773219c41c53b790463da29dac0990d994c8630285dea4134c84904538380f64e0a882c751220947ae8f58370a76705ec0b381a692031c6c48053b185761c0437e87be90a745c40a282ad10a54ebe31d806b275b1fdc46853ab88e6132a9d4c033017d4e9e21e8468a74b05146e9538d8d2a1f0242dd38d10b64aca8d2c589234948ee0b5923aa323127c21e83e523214e8e25c8b08a74314bc29a8af6a73f1abc638539d8a7a12fc21b539b8a261f6a8a4c70f22914e6625f807b0a7a10da9cbc53d097e16f29cac6810f221eaa9c9c3e501e145268a484dea71b058c9c653918bae1a729c7c4470ae9216e415885aa5ef16041e792f6a71b0e5c18b51398afa44e29c5c8af12194e2641987fea70f1a1c3d55385912211a29c1c655098210ca89cc71122714e060978170a3f3000c8fc537f80824df630381e4a6f718c48be53738a664dca9bcc04307c14dde2a385aaa6eb058c54553738a5e2c3a20ac427082a149a9b8c6190c2e149a9b7c52b0a5a2be2998c5f926614db679c8efd059a3a829a8d3510b514dae301827903c90ece2d185a107654da61e784e0a6cf1db447dc8fb0b514d960028244a6c70f3c97a5361896e16ea9afc53d0b71454e2008e5ea273454c89c535d82ee162c0c4535b87de12cc21b5359895e16b296bc57f25ad341e0428d06a6af4ca421753558e721ef29a9c17703114d4648888b8a69f1e4c456534d8c861dfa453c81f10c505660bb913c82a70564003815289c7138c429c8a710a60b6a9a5c72f25454d2625280ad12254d1e387876ca68b22e49a1d08722854d062a08651085d48063aa87db24021f7a99fc5851ed222ec82592d6a67b478c8388824a677001403f5339887a4cde4568816a49f14b492751c3a3863da299ac03d01794cce04c801e80e701cc00f53318bee1ef2411c82311714cbe2ae85b4a65b0254122532ba10622e2994c03907c14c9e1e58574a64b15e42d453238d7e11f2990d0951ed14c7e38d909ca63b0f3c790531b8c2a432298cc52503594c5e3ed87df231e1e143d0879f0c2a17e42ef5315a1921f62989c39b03294c460bc839f0f264172987c03d03c94c363a6876ca61719a42ef50f7a10e43da984c7a10d914ac606892b108d14c1e32b8784a60b03440c8530383c2000c0fd53018d861b042ef52ff8c020f728e8c14523a14bc63ec87db0d4a0dfc978846aa30f05d48c352fd82ea064a97dc3f90a4d4be634083cf1e9948b60b1922ca5ef137c926845ea5eb16047c6924d09bd448e26f91230ed14bce3c888aca5e3226c4168194a5df205c7de8891256f4adc0c852ed819e06523a0cf330bf23ddc2e88740a5d718141ec486590ca243a974c90923c54b9e41688fca5cb3e442d552e3a17216aa970c69107b94b7e1a3876ca5bb148421b52db87de11f291ad04b20e248d296cc55108b91e9634087a508ad4b5e0ba8186a5ab2434969d0b90b591a2e348868aa5a310f445652cf807e0f6a966c3e52421491e2bc852b093a0f3c92352cb80b207fa724c7671c914b260698466a58f1d543c251d58eaa4752962c79925871d543ec52c18cf61eea95fc64f0bbd4af630483e09c3f398470f82071c254aee1818fb706154ae644b88bea56f141c23352b589164842959c39702f24822958c55303214abe1f784caa55b19a434e52ab8a6e43b2954c53d097a16f2953c3cd0e0a42ea952c3a9034d4a8e329877ea543225c48c87ce91ef034447b529f807e0f7294ec465222a1f22060c09101814a6e329835f0efd1e962a887a4a53305b43b083a906714a5e1e6813b09d94a563b083a90fc14a4e22e929191162072916c17924594a0e3a69282a51f003c0a7528d8e6a0d7c3c0528b8e0a1e02944c7db0fb20dfc352819708d24a1e44b8828a50b14243b652838d561f22940c58f0b6949fe2a98458a4fb00ec05e527b8eba0adc38152798aaa1f2a93bc3d70861420e7de90872106461a93ac5df24e7110c35c847c920b241448a5271918e233a937c78b24db1d343e4526b806a01fa934c015029d1036206889f913e137a15ac1690569499e04c8fc09f73209c44a8fb8a4cb00cc060800d00fd498e26e8768a4c31d343e5525f8d661f3a4d6c705135911e63388479088d49761f7847ea4b70f94233504f80720f6a0b7c16f209d496629f85b48c83190426f52578afe16ac0ba925591723ef40c851fb80f647ea929d0890b55) (ReplayFast.packedGroup 6 0x1e449c3468d8d1a177a432c86506e54abe21a92af086553ee0c880c909094de63009378a9f30fbc06f54f787de52f296fc74f25bd190624e83cf0c8216a2a7ac481090a0fbc26654f3887a2c1aa78c4a50b5d53be0e2830294a7127452954ed84760dca275c53909d553ae473886ea9d305e48a854e7876e45343d354e58d5e538491f86dea8af1d34356839128ad538e25386af29c248fc91954e18d5e4e9aa6fc58729bb4e54a6dd14d07755366001800501d5533e29e84b120e93ece1c994cf09f63eca4d5c1791355535e21e80d1032253569438466a9a71eac96cc54725b153463b183f51f51533e3a68393077a43544348555122101ce29e84b107de10bc21b803900e5533638894cb8d021e9aa64c43d07ca52baa63d4c70e221c3c60b54c7983e1c5c62954c5879213542934ffd8d0a1b7a75bcffd0c6e3adaa61c489093a2e3278ccd99059a35ea78acf151e3211546be54c18396071c19d54bf9e3637d426e8f1497930e145e454bd886e10c42fd83e0a9770144019808094ab129c251848d14a952e62678581115552de4c6898f003d260e4c18981003d52d69d3923f0dc1227e44f84048ed71dac27c8770a9671d3435594b18f9e44549d352f382f24bca92ec4b524b952be3a687930d564a72a56c6810c62127c21e83e5248152ae29e84b10b6d45262c383cf229152a62c3870f079e42748ed84dea94f12e42db85110a2a11fc2b881a4a6d316049b454a58c6618c454c4bc987020e1c5e44e838e9e3a0aa51c587272943e629890f8a8cf19bca3351af8ea246ba74fc2d51d3d52869b98b12a51b14ec946505f82ea417aa4fc78b2109408e30a902284c702541314de9806e37a2a4ec0990481526e29f918ea54b05b49524ff583923fd29bfc25f11a50dbe29b836e86030c049bf54998b1e49628afc53922bd525e3c9838724c151f61a59044a67f051499f482b86e2218c88f882b122a51f2a4ad0b10329524e2d384a9117e524647386e28eb71d7c3ad90c9212e1f727f6c4d31fd911d67d4861f08ea1b22a47cfbd0b361e4483781790a0222b223cc575013611e27f8c43d1fe1404e21e8587202552368e6855520d9522e39787bca91314dc2c690baa90f0f1c1e485d30b9614f425f842f086201ec32d54858e1e3d726edcdd51be60b146ed5483844e0782a40c5730f8151fe4b68631129d4ff69fe89e69b07360c76c547d82f251ee1cf87cb28f314240c949c9890e4d04245849d139151de25d9474a63b122498e547587960f2499154738d2a0ddc3de5471898201f29a0c3c707924d02a37c57910324c92a36c22928a551ae29d84eca8d305b419e546784be1a72a32c1450b0a40eaa31cefb1e120b1474e546193aa0f3c4f24247812a091a06fc0df088a11fa9c0d40f0d3219ac3ec5233894e48ca878c4b321e10dbe2c684ec86db0dbc2aa836ca62f4e040978003029d4afe32492be8f5f14fc3aa93168f4f1e9c2a387ae836716742d181b2a8bf20b448e925ea8bb22e48439410a8b700fca2cc60107c14c0e30d82170bfa4c0aa2bc3bd20821f3a67ac5a10b460ec467a49d9807a2762a2ac0950481514e2fe9451807a0782a27c61b03f1513630d832103f1512e03594498fee20daa23c5cf0d3951165e783cf1795510e19483210611510631081f8a87f01640fb543d80aa07eaa1dc05503ed50e602a94378c3607eaa1acf7f0fa148b63a8922c986b14c461a4cf5870633d29c4d389016d4cae2bf8531265550ce45c8fbd286303640ca505d870a1e4c2be905ca85f0ec419c51b98b161e448dc542d87062f661cd839d17b150ae10f8055285318840fd5427809a07c2a12c0f301dd508e307863aa84305d42bf8184a83f1e143c0864321454c962959324a83b188446c4e9f85a23a7a18ac32905750c4e18a85090625506e2a08082a8330c142748302a82f009c0e853bb8c1e17a49dd9414a19719a431086e72195505601681d0a827107c7e754118d661f329eac03302064f52a07c6690d3150366e98e1705a2392aa05c53b0b221cb485d46bd8d7a0fd423e52f78a5a4bdaa04c5f70bfe1df2a03c531092216a29e5c531279513de27b85070b5242540c944659232246c44b90b908ca13dc2d44ebb8d5646443a892a09cf715fc697d08f0b5534a601c85fb084a0f72131c263007a031268fcd291d1a39ec1048d1e9a5334bc101820f1a5134be69782051d75501647388bea7ef16441f053f38c0218143de4ffd970a18cc5a24eb7969618c45a24d2d9ffa02fa691cd2d0426081c6914d2d9d6e08146964edb806a020a74dd3f71d41360e74b824d1b0135be1858133058135966c18e9b1ade093c6b24e9b84a24fca6c1cd831d36093476d54039b023b641288f2aa803001400a8150a7ff000c0078150a0471b9481153fd93d218c44e653fb82fe15d25a6c03713b3180c0f049cf93b2127425189ce93b3279c4e6849313b128be5178b4c86d70dac76f53f9901a2312741c34d1d054fde6c3824d1dbd4fd630381dea7e7094c73f53f1807a07729f7c2ad1ded319e2c8873718ce42ea9f6c1771f2d49168259244a7d70b3470351c5847638d27bdc2c51c2d3bd67e286751ef615d247dc8fb0edd3a1e33a82429d0714cc31991c50b5537a611381dc9bab3a0c6f48e8705aa37526f4c2d305a237a2741cef51bca0b5c741513d8a5e)))) (q (q (ReplayFast.packedGroup 6 0x5e441547eb8556545a196d4ed1809064609687ea82570644095832d28fa453456d484b816a2aaa196c19114da14cc9b388c5222e04acad38a6282570cb40c8948f032204ac38790530e1e54f49ca412ba29a162c0ba830d032256c4161953d0f22212c0c495bf005604ac0a4880f109247ac1aa8a9f2b062ad405595bb853a2822ac1c299153d47ae0ba8791109656fc095858b224e560c434870710be0acc1b8412b825604b48f555b3870a5712a47ca6d229b14ccade93668e7b0e14ae3432d8eca064439e84db0e1e39cc1968e6f2b661a04537473dab76523cadd8a6b2b6256ec53786811cde161c53a876127021cf42fb8e731cd61d9c8a655bb832256ce2c581751986212c0c4879102ea166cabe95cd29be2c62abec8b9117641c4add484ba09621acad947eb8fd6212a0c8c1912afa247488b8393077555e60778da4aabf53a4503548fa17e298a752c0ab031106460c892ab0b0e2c5c38795791d4a557c4818b0d087a523aaeacb8109122e2aaa2c3cf2a8a4b32a89d10b017d4f4e1eb90e722164f4c02341918322544c95492ab14ce29ac1e7870f1cbe4bac7395513832253cea6f8a6ea72b536c8f150b1a162064a0c8d2ab0b164e549549513032252a67d686bf096e15742af847d0a421f620c8d3a129e6064450394a91405544e95484c32b5e399c2dd85130abe1f6435f94f3087a1224a478af712061c3c75254f3a7422c0ca548af4a9a71a042c580ad094e062440e88211116243ca695395a9be4aac2c58b112a261c3c75294a912062beca47955f29e54b3624492cca29b449c8a69394a3d747ac83755d3871e574606c9494ab9f10f49488458a9ab2c1c57d843d07ca0364a6a8194ab9b14cc9b355bf82ea56fa899c5832265572e24986e0ab93160c84e55c79f060eea85fc34b217d57163c894db0f51570e8469366ab8308ac7ed55bf8b16061a9b3c57d0b5545b6299936691fb45b447e528589f64a12ab8c7712ae156f646291172b6556ee2c388ad2b7311343d555a78696569aadbc38f032948362c3920caadb0f34ab652ef81a210f497781888ee318c429a88b70ee2141487d55b582ea45423f7c7ef10e156ce1c283baab630dec72b55af898616f290ec49f243956ae29787172b5556b60569293234956ae0ba8f96ab530d2c1a88abeab4f0e2c1de5545aa8a5682ad2c3cf2b4148762c083cf0c624872abbc43d2aed568e0679586ab4314bc2c084deab3f1d8c8ff559d8c660d544d54f459e8a566e30083d8a43b14d490e5599a9d60edaacbc7991dff0eac3ed4ea58b0e42726ffceff1bfe0b2c75255958d861b04ac9c7390e52177aac8c631135555ee1a88179070a55ec27d90d4aaf70e140bc83511eea4354abd886cab1f12dc90d558da0aa1962891c52f2245300e3a68179073e1e4c6019261122a245c88f88b70ed20b241b8558b81b24bc2ac4c3511811463624f918caacb5594574558782f20e14821d0430329561629e84b10b69487626f88a30c7e220c47a921c8ed718cc3b55583870a42748a683b8ab0319e4223557f891e3e32aafc179070a42744818fbd291e10ecaaf8194aafb0e4c91c419181a210f42c3859b02f20e143c881950322209428088aaaaf722dc94254df870a537aabac6310d02161caba9394aacb0f3cab2506b87ca41aaabcd3a1160252a458b5577891e119aabac49f121555ce2e286c8aae321b41df50078a6e401aab7c53d07de12c421854e5894e5392ab6c13b06dd55ae29b910b2a3955264609548a6af12c41f7853d26ae533a953c16f2a4647ba3b8c8b711021dc49538404aad3129c05795678d0a11727dfcfbf01fd559672d91591cc13eb635f84b726c23eb42da41918b360642ab1c4fd1155558684b87d8a9af1d843ec4191887a034424794d7032213f44558824aabf03247c3555d8e0a5222aadc74f06961db2aacc5f70cb1555e21e94b8a70f161c9c355558e1e1ea2aa9c3a7247121963c8858710c95546448846caa9f12d47c4554d8c62127c370554b8f324e32943c48d01b253820ccc48d01b2066494394e0aa931f043df87271ee1551e03d8436aa8b225c45148b1912e22c2aa1c43d112222b4aa0c4fd242131761c2839f18b954fe35f9504aa7b0e145754eef9d163bbc1658decaa7707fc1fa8621090954e62e585d30cb154de113950caa6b01440755533953a019c50352bd808a4af2a98c6e70fb1350e0338d42aa5f4fcc1ec4c038e9a1e4c1cf8c02aa5b0bd402081e286eb07040e18374aa130104a84552b83ae0c2a6b7cd6f060954a604880eaaa4f18cc723552582660afaa91c7630eba3dc22e6c5cd0bb61a72a90c3011f9e5222a8fc1f703f20174815551d8a6e401c918836eaa37107c87383dca923027c124539187e63fb22a2c5c92721117e3428e6e88b7116c2a2845e921752444855223883a488a899c52f22655466028807caa2f217c1b85515962e0f3c58055138a5e2c42a86c60704d65142a81c26d0d3d05a619a833d02d20afa196d50d2a050cae196832b0a4d54463b087de8a1f143c2ba550f8bfe1804279550d8b92175c34c52f38b364bca232c43d09161acc23287cea70b10f40699384aa17122c2d755098c060792a83c60703c5541625d8480aa0717fc39f55018f321f02a7fc59f07de3fb2a7ec3f10c4d21969c3823b10c94d461ce9350a70f) (ReplayFast.packedGroup 6 0x4aac2dd851315d212e43ec921d15ce1a94382843d07ca1eec33d924089ef13dc2058fef15d646ec57944f788163fbc57585330b1216ac45d863f25ce2ba48b88ac1198622e44488fbd25662b4c27b8a9706b2466457293690c8204ec382829d15da18c44a08aad06ee54aa8ccd3cf2af913de20585331fde16242d588bd110205d48cc8ae5093a18dc1e78405073613da8ccc40b0a663fbc2c485ab11723ef466188bf11ce05d49e78aed094618cc1cd81950192036457386e1096a46629e7c4c11f3a576c73352e79fde102c57592e70a6616242d588bb209605d4ac195de9f3b1e647ce530da78a431a973c40b152e330c2c88fef15d614cc2c485ab117a220445b88bb209622e47de817525ce2b9424e86370736064c27b8509080a1da41e6930d0e0a13cc09d8184a61b162405a8455155a524c14d8aeca5cf4acc569876109a614e41cd8193032a056c06c91ef15cd45563cc93e10eb542b6382930c9fdf102c5324f77a18213cc29c8fce8eb71d6c3ed49418af61a14a49493da23e0dca408c49118890d4e54b835315811aa63a7834b25cd150e84095f90771102e2a18cc32b22102c354881102ea438a2a1c40b0a8656441c78175077621ac82582972b062af2408c38f224a582c59246a988160e3ca47960b163d102eade83fb19861d943cc94d50da218c4205858f1cd61a9e82a85ebaab23ddc3dd440b8bd656f4a6a86312b2205d42a182010a6a03cc8aa834b06a2583c49e89410afe236c25488b9117622f47de904b116e22041c784f70326065420584050a1205840ae80290ed201a43f887f30fc620440448fef284117aeade94d50c621b44661879907f61d943b085eb0b1e16ec73587d9097241549e745eba9aa330c3cc95912b7a42b41c7896112ba18c40ba853507765254434886d10de035c06a8fbd10be22dc44088e70326141c284815d0ed2127c37086e30816101435486a7050e17ac01480010f2a0dca856c7610c62236c25488c5117e445c47383bb06fe42b43f05155ab7a5354318959102ea14d48aa54d5998656f41fd95912c06163c2dd84b9090e57d41bf912502ea5352b07c34b15b5580ea4796031631523ea479590ac1b239caa65591ab220e1453a960ba256525a90cc4a90a6a4862b04c35114c148662c89218ab23580c2a195bd052e5642b03c34b14c55646ac883410696298c5378a5f0ec218c41c7823b077621a47de885f20de0db40ad82ab067608847355591ab2229bab02c4a90b5d580e14e8542a94b144423f52e79ed64b9c87d519d8af22d227d9d2e310e126ae02081dc8a8756f41fd8cc3135644942a18fb315422a9ca528393093e45f27d9d5bd0a6a18dc1aa8fb302ea45561c7919c9f6756f41aa86370a863ecc53a49ab9356150c8aa8a9f23762a9a8aac5432b7a18dc1aa91551f662c7a8aad1551357580c2a18a6d14ea0e4c8f5915c8a8756f41fd8cc30eca150c89286611cd618c431b8aa08a87150c0ba89ab06aa2a7ca61c385272b15fcae349ab8a8656f466181750f3214d43b28e4b06ce1d843ed837f272a2a7c29a86372339150eb0195bd07f626ac2a18cc32b7a0fec3b296030f323e7466287990b42392c1b387610fb61f6419183210d76149c712847b07f2369400686cd04fe38d22a1c7650a860da47258eb786a20d54549454399861d94ade83fb0a86580c39d85910a26530c4d5ceb71355580e1aa8a5ca9871e647ce87bb0fb21b9ca618e66ac0321ac1df55ff9a2e385c1028e24a5831c1496049138276244a8f5c53323d544d689a90c0a3d721a44389087217247aaafec1cb038e0cfaafdc69506f157e6435904b22e944962c79124ab7b56f4661858f02f20e3c7d585bb0972574457a55f78e76401aafad0490a264442af6c705200d56f6ade95ed14da05e41cd8cf52bea0d5454f83bb10d6412c14b9583156957d6a3e8adb02f225844ae859b181243541dc8b1f02b613ec284816102ba21a4435886d0ec23ef482588b7032a4a143b780c901aa03642f28b05096a0fbc92e8f891fda10ec35f8b0f0b122c64a5c8709010e18ac3cb8143000156f6ade85332be715ec2d555f18c661b82af7d3f307c1450639d9140abdb2be4a478a66abd73ef483755e986fe44da661c12b19862bc2af3c55f0fb545ae3c8858322d557961d38194a5d30f9424484069987330caf2812b15d21c3c09592e92b420f3c9cb8ae4a5d31c3c9748a64abcb4aac661506b887a41aa974c8a125d1330eaf2812b19862baaaf2c12b14c900ee01d8150abc71a9496655e18abe3bfaaa3c5210a261954aa3557d95da128c73384b5250e2b9a661c53326ce330c45d904b02ea166c3c8957d26b9577e14b8aacabbb18c431b8bf0abb7122c57353478a5e4d1aaecc70f24391e962c387a4a29314d48a443378a5e160c387955b066e4272aebc63114cd56fe1dd95a3a3360622ac3c16315c1301601381d28257301409551eba6ee4982095d1eb06aa0e140bc812b154a29cc1dd915110d6283c82595832a7f0a5c55d51eb82562cac8f5812b1356561c31480c92b4603645078b0b2a7e2c8c3198631154a2bfc03d94ceaa7f54fcad3c56f1f39560e2c480b5031147ae09591eb163954f61d88e58aa2f0aac1b851eba3d6523eade88daa72b0e1473d4fbf9f7e06528f5ca73025704ac602c7c7072639640c783b09057)) (q (ReplayFast.packedGroup 6 0x1f22ab2c58b2ac95b7625185acadb7418ca514f8f9f1e16bab6cc53322f31d348bc56d782ee53b2b6ac68b0dd24852b69c79129d95b463c88f7ca0f71e2c83d56cf8d2a599a7d9cfb307754b8e27c92e2ad9b1c144705647871e591ab65d0010ae606ec95244fd904a20a4455889709fa11b2b64c1b120b55b1e8f1813b05561c141845497a92e5262b62c3772a955b0e1a590fead831d441c68542ad7f46f448e96bda22e28cab5dc05f03f5525e3cc87552a6242643dd5279a0a21e7c96151398e9e44e2929c53324a6525a7c9c8691f263e0c84384f924f15ae63df877f0f02185c46056b79e6a3a841278edea36f46dca3d88b8ab171d84ac556b5816a361a9bbc39326ee42bab59c5f70efd5ac624585af2cc622e2a87c7550fbd1c7ea8784f3218214e494f45f18be21c7aa99d53315ed21ee125869c8e3f13747f9887b0e3d5abe12582409fcf145419281fc9f3f0c947cf41fd9fce07f402e8526ad5b0b5c43a477b801a001404046fb801a001403e442d885a0212213c12d02910ace3bd84270cc1074e37d82b2805f17cc16b802f03a55aae2f481d28b830c3c2e056a98ae606b2b53c1af272d065e06c8163032d5a9625f9224ad470e9475d56a1a4865042b4fc05127795a760bd81a4ad3705b43b09295067a1b0c46c50d38d02162c3c5919121a6224a9efc8911f7a05d49ef55cf8b12401ca44813b079a573c0c154a78972529ab4cc17921615a5eb4b82d105963bdab4bcdf5058a37aab4acdd3059638fab49cea11bfa0b2c77e56919a761004793568f87e210d2176c2ed1ec55a362218484ad17003c00a80ec831b063431080ef27a21b2c36490010b8e4322950c48d254152ce24694b2ad132244a70525582ea49542d648fb8a6623ea92bc53324ad4fe60d78faa909359949fc80fe8b8320ec42494270b820acab43c90d21724c92b42c0372d0717f40f15681a18259fe37e82baa48b161c056924526b944fe2c893e1227e1eeab3ec04b004603d4035567b8bc6184420186d70c7559e6118807cacef02641244499893258dab3ac05100fe0014076531988f24c629e9c1af255132f629c93d2997732ec65e8574ac2b22e4462885f222e0dc41dc82ab2c2924463c5839302ea42c41dd8509122159ce2c5904b20e2478484e95ed827657b28f2d1e51ed159c60568d79855a35e2b37c6bf258959b623e848107ee03aaa83c2f72a0d375e6eb82cf1d1d4bee81592faacd71e648595669ab523d9a910c6770485051e9108146accf0ddca4556658af612942d656638b2e15ec9685661887a123c06984692cbf20148b7565d8b221e643dd565b9c0e3c6c1688eae826304c40a7565989a6135c3a35657870639eab2ac7610fc1594e3aa8fa7245e157c37787d8aca31d8412486770fb1529e07294a7035e15742b0847f0a4606923e8c197032a141c28485530aaa11b488a87d084330c8410c81f6ac9f0ae415d800f0ba207fab10d621235d593607995bd186e12b462b564b871a44aca4f56498716058cb23c17521615916261922eac8745a49ac56418a5a41b289cc5332271425695990952b9958fe2bf85aaab6f05e4adb54fb82b6148ca7d563d86860ed2b1dc3ab240d58e63268647219146de0bc8793236e16bab1bc57d0b59538624694e0a94f06bca5355478982551a9b4c52d26d152ee08194baa92319e4a485161a2c645828b2d32722c9152e24a854a88731d4421c416b82ce05aa8e8c52d23a11036296840ca3af12248eb56338c8e1df284fc57d213e4d9a175c2eb0dfa1d1a905c511241551ee0bc90871f7a1e4ca3d52b181a21264b1985ad06fe22e43f08fbd11221a94958562987c611b2841d0832c5158d611082a6ac6712642d69229117158c606c9322a8f31504328877d0efe551c1b04911922221a29bbcfbd210e1f343e7855528f13e4e1c9886910e23e4c84390b926ee140ab17c78b068641fab16c5a715c958ae3ab8784ac5322e42d65627a12a16b2b12c78b0f55588e58a9207162530ce3aa918f0efa194c1b048119866204461c4c33895230cab10d2d31235587e1d39410ac3b192c3bf522991223ef40688197032a141c91447158e2a0002b0dcac1068e2b4ab0ccfbd2625585e1a88ad0a9f312d4a7c561586820ce2993c4d5264d1dae1aa876aac2712bc2d755bdab7a29142578c38ac23187c36456038c621b62aedc5cb0bba1d12adec4ab0952292aa77c1cb29dd4b7e96f8ac0ab233e3c3d5557d89b2135c16055658d061eaaa95c6831e69195632a842ea56f22447de85550aa24ada21fc43f00014ac6a9592b0aab321e446752b189324ac2a95c50708d54c4e0bc9312852b08ec14a53dda7e62302423c8291f7a225c45c93dd08cd0a560ca8295108e20a2991c7d90fb61a941bf9323032a15242a985a9257211a29efc43d01a24ada991c8291f7a225c45c93dea627033c9894ec789764c8a411c8230b51204625488109d4f351475382051d8d24f649e89149867125c61954d58e2e4872a49c6b32599523e1fa8526a5431aac9509210a8434dc432d53cf808610c2232c57b08c94b9e3cc93e123e646668639096a14318cc8d64cc382ea42824a0c0090036053a27bc40b198613dc2c791251f562bb4572849f0c6225045798fef15ce12e435195649fdf127ca6449418b1e3eac572912515da18c424f87992092) (q (ReplayFast.packedGroup 6 0x3f5625992da9cd346cc0bb8863103e2172206c0670b02103272ad3e927ea1ef2728c58925dd38f61c0909a9c671f0417987ba9c5f4aac8d0921a9c530ed48469324848b16443cc82449c4f12f490d4e2381a60f94b2f4e198e46425a705c0d32cbd37467d686bf0abe4b0a6e4c6b32cc135567eb87ba9a23443c17895f69a070b7415d47e78cd21ba434e45edacda03ba2f0c03f1ffd17062fd929e8b7f1b5c3b38403042a16fa012c02500d902360e0808d00961f8a05ec23b01790c0608b80c2817b38ac05e8e290b8238b46818e0b044a0bbc7ed8dd0817b170471685ed017a0fec6818e0b0cf6092c3f383011c6638ac2f081dd03be010401b85fd1b92344471782d5042a2a4a180c24b0602181c2f081e1007a39423f3ce2b0402170471685ed017a0fec6818e0b0cf6092c2f0830117f637a410b8e331c5e344470c87670c225d2c31e95591aaa233c6e4803d1c4517863f382fb006237222e0cd031c16092c30485c1290634422e0c5e10b8238a22f0cd031c160114125860903ca0bbc71545c19a06382c1258fc90b82085c70c45c19a06382c022824b0c1207941618fc9040202f41fd804d0bc23724012806d0fe2170471382e51c55170609685c08bc3340c705824b0c12178205ecd031c1602f47e78e2c8bc33f8c71540bd9a06382c71e82291c5e085c70c8611017a178c11282010cf638ac688840100520f34714824b0fce0c047198e550ece01042f0863d1aaa233c711c8791c451f9e17d82fd1b9238cc3f38ff29c7b340c705824b1f9238b471e8e2f28a6374271ecd031c16092c71e804103ba0bec7154e3d817a34446818e0b04963f2471684010052372471e8dd09cab372471482d515851f9e17e8e3309ba1f9a71ecfc91c5a17b401e950d03ba38cc26e8ff31c561f9e17282ef1c4e1f9c7144e23805210041e984db02ae005481240bd9a06382c12580372906089c3048e2d017a374622a8d54817b045c05e4d6180a601f205ec77b0179357e11090f49aa708cc3bb83689a2b024480e4d03849e38d2180c24b27ea0c04303937d261e08040108045006e340c68a8bfb042e354c7188dd11cba39547348e230382022c1e08611009a01b43f8883b0fc6509c096830d1faa38f26a9c2512a11340e100824b1ac2356c6818bfb042e17b46af8d5308021844026806d0ff2219c342863a9ca339446ac501f8de2407aba8c23106d1345668a82511a21520e01b9482ae9f00e497f4e499c6a093470b45e184960c047f182fb0bc2180c724574d815e02d44fa4e4984962fec01180411c92077410082172e9609447348e551c461844026863d11a21fdc057806aae9738c4a84c4551c5939b6112877e9cab39a42008e5c9c93092c0208e6d1c923944301950903c20bd41148e411c9e1d9c72a4e4980823f8c17d85fd0c0607741128e489cdb010412582512e9638cc7f182fb0bfa077471782250ece38a2724ce6d1c9239a2728ce512e97094471557498496030aba3c2fd26f95d168cd8a32a72b02ac6be4f8182ea4bb240cc175272919ce33983b68a0315fc0bb80ab103216b227fc50109fe3e02ba1c53d09624cbc96d4503922a20943c9850320dd58560bb9614ae8315043ac835d260d5cd6b9a9368ae7f48ec29350af872651ec857573d8eaa463c3cc92c50e421e143e08669257d11ae1f2849508d5492e359924aa2ef1d548bb55c3ab860eeab9dc79b24f55ce62c884ef0e5a502c3dd804325fd5cde0da84f6a68b4d149f25735913a5cce44892ccae63445490851dda3ba1eaab97c2ab03ae0c22b96c77d0f024afc1b0572b8376395ab94c03300fe5c9e00680beae4b195caf357238eaa400ab90d3ff24d55c7e2c480ad2afd5c760bb88acae3705dc8d2505d82ea4172b8cd13b11c15c5e7de92fcae2b205c825908711761f2e3e584f90b555c4e7b89666ae2305d41c98189102e3ef484392fd0a1248da9b1c5350e1e4d8ab87c0cf2bc95c363c991432e170e7448a911f2dad57263c884cf0e1e22bc48695c8a5df05d4056848f25dd5c2645d970925f94bb61c792ec88cb0e4423247ef8ce24afa339c7ef08d1111e33984469017202c438570989f64d9ab83c5fb0ef95c162e286150e8e1df2b81c54123dd497e1ce925eabcf150421b542188e61b2a773c5fd28413b263aa95e71f4d0cd60e581c706693a9e773827f1d9139e6b818e79041a3a9ab81c1cd04263a9ab2fc43d2cbe119ab80d2790ded5bfe79b8edf2dfb0a04762435785920d5ab7dc5830e1e4482b7cc78b22564982b7bc72f25355bd6008801701d95bce26b82be8137026c0764c1da98e318c628871b183930162f98c04ac23149c3389610ade30e4c0ba878b21025bbe28490d4addb08dc33056eba4423a1c3ec43df8c2e4dc47d183df0a76198280ac65d0cb61d6480a56e98236041c0d256e78a761644b5c51338e1e478c8ed9132adcb3c3475082031d894d56376927882fb05f40d251ed9e721d9c7994f0b9bda47b47854bfb84522fea206c4a1079e1032348c69126a95b8e35c92daabd70d0c822518b82ea473442e84fb2bd6205a42ec58523150d5e1ab885d03a5556601285e5080213741e995590c7937a61348de8adc300d4118810b2a313e7e7cf951ea92f17bc12994148f8b163ca4b468b8f32163cb3587c10f8a1ca43459560adbf224484392110a0a) (ReplayFast.packedGroup 6 0xe0cb68892aaab30e04aac95c2acc7501c9929341929e121c24b934112d1556649584f50f2205dca2ec48b2cc622e4b1b5105878e51742be897d070e24ac83c87052ab2250c86e9105122a14a4295904b12b6419c0435559a77e14a48709366a8bb25d44a983c7281625f44ad8793070e2724a2e93249393254c24b89c912d14f963aa955927c95a1e25e9340a2a7163c29f91a289ff0e1c28184ff115527be8a98e6a93bb0f1c4ee49b993de26e40b6950893bb27b4a0589dca96f0f1c005801d0032004ca5b940b13295a160bc9208ab2b0ea49035559a40e067c82d5531878e002c00e836f29121cd40a755098eb24f92a64c53f26c14d1e29d8759298923d69a3870f22d623d29a2c58f268952061c69104a68b1e640bf4e8f8e9a4d126edcdd51bb60b1c1658e8ea7cb167429f94c4a79308bcb4253bf8eb24d862d1816d2989498629691cca47315b42b385268ab315642ad937091af19942f7868911ae505a907c561290131d63578c4a97d32fa47288c7485fb09a417e51d18b2242ea8dac11d01851a36349868ca25f201c8cf42fb80820bec0ee4c0585a63012844c53f0ef9404e1f283cf20250bae30382eaa10b08aca834f738afa5a1c98f4c0b81923dca280c4af0a01300621e88ad102e469255bd5070ef92ac604893bf27792aa685c9636920b48e4387890494631e4c930908927c928be42f96d08d534d9c27c92368873421c82591752109102e55d86a9081624740d7905b1462529c2c793f923a62fe42898a2f08721e6435387d9155a55cc55487c106f238cc78b8631156d10e68e994a7035e28bc518858f0b76121c5588c0b18021e4c21c4ab1957a53245584fad912e4b3248ec40b1576297c48e8aad155227ec0bb90ff181b21ac82591a495530d2c55c491d923a44c4152491d8a7e297c439891d156630341af8aa902a605141bc8dfc981b2acc52f8aad181a2aa40a98343028a37d2606caad0e5e463c1c08abd177f44ac86e491d8e5a163c48e835f241d2476a0584ef00861cb497f91b48817102c55546a9923a1aa407981b0977b02b497b4aaf894e5422354c40b155624740d88a79155a2aec52f8f6b1f7a21a443986a9156e5d54b618ab88d5357ac554858f2d4a2abc3548ab90a7e1cbc1af918f245a2af25ddc4b91ea52ed639687be946b163c2f591a2923b2aec48e8a7909ee28be82d8ab8923b2aec2058bf90a26163c2dd8a3107f6416c5178a35157a29e45558a5f230e20b448e91af156d28d635392151cd644bc5de8da5019e27ea517cbf90a26163c9b080c31ac628bc5da8a35242a03bc743975c946b28d40568b52976b48b453c499b875e2f2472c45eb8a26565a205cc0d15765d9c55e8bbf08161e6480094d70d4a44dc1bf8a5f02ea163c7d6913115622abc06c955888172adc3cc900129ae17ac556899b08160a924cdc58f0f3240044cd86310eca0fec35381b1024a127c7a946a78f321a9a4cdca3103625a9455745eb8b1e16743cc817f155a2eec2f58a3310de239c4cd8bb5176f5a940d8499b93361a943cc86310db61b8433d84930f821eec5db959506f117ae3b2858f146216ec31885eb1cd5303655d9767157a1e648008a78977f4f24a988c0d16a62efc0ba8aad10e645448e88a34aa632ae43cc94d70ec2163ca4c853f237e0de4b3587c10e5654c495653c9a3e22af2873c53f237d433686690e700f949b61f284930d564f2493651d194be526429f8759237e0d74ba0848709722aa428f8785155e2ac4559862907ca4742b9dc7292e7520ae3c9882aaed31d341a88542aecf5d9c8968aacaecf5d9c55d57598d5a5d62bb3cab914be2ab443997632d7e2adabb2d05b024a5262bb1c53f2ec31d64329975f86ba1e12baec58f0b7638d46d282870dde39c2badc3912eb31e4c886575787224deab6fc3831e3d586686f8f689c433884b325563815a59947c88182a95f586445c523f87ca1224357954d247e48429c5c5ab09f641ba982c17521a9493624686810f16589435596df1205490e9c594a2a21352bcab1891494632abc29e8a3117f21b4434f8abb0d024e5c52f80c3221227ea886d12b0f9928c651892a916a128c6954939701864434518454fa486450a270c4e1249a5c7a2a5c1af2c89142e2a5850b0a9e4c12baac9fb1576130ca4c5753a64e1dfa994c53f223212f4328908b0b1a1dfc2909328ae970ea4a88566d8e1e5512ab9c6692ae64ab22f5c79920aa163c5fc935f0a26485437585ea977b2eec5de86311769579ea609592aab34b3444d882d032a29e2a8ec1a101dd4ca621795e70c0a4ca293ac5210ea649d297dcfdf25f5227e29683cf09120f9444f550982ea033c7df545380122504a8e5327a436401ca4480432445064e0ba92d72072064a98dd68b034938867c891a485db1bf41764e099c420844704530f8eae190c3c242fd85fa4fd26aac8551edd147e2c884d328161cb4277877f20620f1c2fd80431282147c3ab87530262177c4608d54a5df164429d872d2405214e38b834710a5208e2bf8175104506660cc848d0a0e4bc27dfc0ad1f7d468639d965ca303004c00e81712989065e1d08196a1eb1d54a87931b0fb5426e7e3877ca11b1684a20951f0ada4b0a812c3212881407601a81549fe7460401a928e90af215c189475f83f251043af921482ff006400e817f264d))))) (q (q (q (ReplayFast.packedGroup 6 0x445423549cfa07246924e6c6e1280a4c921d9c3b303fe01747ef4849894a21224e5c87121724d624dccf591d5a084c6a541dd80820bd40ee49b3807e516c92892fe826f0b9c09b8fc2932f3a341068e74932b0b2c1678eae83bf0bbc0ef49939a620814748498fa7d637724c5c48b14ad260e9f38a09094e2c620efc1df03ba25fe2e3936492d3398c22a8e5a92a717bca0b493b9b263d541298ea8925f0b2c71b480390061fea493cbd7179e1c3c5ea4925872241ea0c2c52b20d902a62c280a90286061248bc58f120b06c42dd48958a26485239fc895122e49b2362c6b307221f3a34cc6b324dd06069668893110e162421e8597079e5cd4a5c818108b119560ba8194874b0e943a89435230d1776245857b09f214142d492b92421176629892cd11224d2a2bcc65323b113fe06c95e489371e4c941436f927613fc4a589b906de126c2bc89630936176426d85dd0b9644c439f8655078e002c00e8fbb06ce0544a5f45d992c6389c4ad45799256236c46291172d86250a24dc49b078e24ac0bb85790b421d842ec938312c614f488c94c526c2157c3ed815b06fe24cc497835521a917664b183c700160f24009853d0caa12f4a19457992c644c4482436f9276252c1b7849b93d224aa1b7c9b909fe0dbca43896286df24ec27f894b12a615e41b7892112c625a449585850d32002c2ec80190b96126c4ba4699a25a14f434c897d20921e6480081b08d3305dc4a180ad0ba70e04adf436f925624ec4a589530016176400c85cb02ee0dbc50389df225a27942c480ad093656fc4f1837f070244dc4d9449b8b161e8c0bb80ad0d02382c05f8699192d0dbe2bc8953001600642e9836f13ce249c24d84cb29910dbe1e3836f291204ec38286c512e9174e27f800b0a720f1c2e94579927613fc4a5857913d214cc4c78993124a14e4b0988bb20e225fca51899492ff0f1c00585d3803a16442e984ec8af324ec4a589530016007400c80130af227a44c98925092e494c2d68997117623148389117225226543cc897f2d86260a4bfc76112a615e4958897f27a24a524a7c3812d0924ee4dc896c8d8b162c8f08821121e42722e9cf5b217513fe4dc896d129613fc4c589d10ba6258c4a989690a66125c2d789691176412c362813b247a24aa362c8bd0b220f1c279873b129e24ec1a892188ba713fc4b4898b09fe252c4f089530d8a1abc4dc89cf098a54e42e9863127a23d424d1d3d925724b322e9c9cf098a27344e59325117222444a993a70bb200642e9801304921b241c192871d4e3cfc4d183a903fd1b164e784c512a60f1c2ec85d30d8a3d5c7a486ab28c127a686f88da93c326e44a989e913e2278424b90df2649274627f898b13a127ce2be90df0b51274e8b588ba93a325a44dc895313a627a44e889f3092e4f2c45d8ce7a0e2528a4e9c92b02ee26e4a9c8953098a273c67d8f5327fa18c44e9879128b9262e4dc84ff2a72252c4a983c7001600744c589691eba490c1b79489029e0bfc495817728fe25d4673858b1c15490e7ae896912da54e42ee85cb0e7e51fc4ad948512e93d764b4896d0b3a54e4005801d0b1e1e640bf900120ca054492183c728fe256c7ae8e0509ba3d2a921d5db28fe250c799834b05e63c5a832c3c7001600741b794891eb71cec0a74e0b8f22165c21e9242931713fc4b485d909fe174c36289b92a72254c4be86ab28fe3d6a27fc94b1372254c4c5894f125613fc705490592da25d42c583c712fa25d41c3874d120a4194aae895a89ff4d140bb859d0b2e50c48e9858f02fe1e2421e858912fa13fc49753458b3a50c48e99344a863130c90d81770b2e10f42c4896d12ea57244ad4e0b89120f947058920a5271624ad649b1887a12242c49583016a4a4a4c5c94b1372254cae1898b139a27440bb88db11723ef44d889a313ab0e14a1849b1939a27442bf925313aa236c46291172d8626c43b091f102da0ea44e9879107065852ae1c9531296258c248853121be16baaacc38329d94b26244843d07ca4b22a84c8912591532605f80ad1b2550ce03e8430a6a31d343c9853326a143a626181af0d45376e3d4907121d119561e383c90a7a12f432a4dd7875240040b696a8937326e44a546418a561902423c3e50922211a6eacddb1baa0b241668dd6a69722e4a8548238922208a71bc2d11c6d27262b987ba93730f1c4dc892f02f2272429f934b286625d44a1940b2a12256c8df815b127641bc412904b10ba24aaa19c9c9137224bc186853f0b3a46043aa922d12f94d2e4e4853f0b3a26e449781792696250c8c0875521ae25f29a5c3852a12056cb4c49c99392258a9a0c7552bc126e64e4895313724d044b189690a965a1ca98892b1242253c4ad8177234a0f3c40e888b2e3d26e61c3838113721d544b194c912854d064e489530b2e258ca98892b12b605dc2678585268224840d7905b12ea10f43c89242a68324aca98895b236f1614882c1771ee702b4adf49c99ee6254c49789c90afa4414a0393410b5944160bc8385286527267b9892f070a254c1e389751392502c8db895b12fa14ac3aa87992c613dce4a983c7220a3dcc4ba940b258a1e64495895b27a24004295965712860d041a1834912764d2c4994f738eaa168c2be9559128605b49df83a9268e15044ad894f2cc6124445c8f7310be24ec1ad83390556) (ReplayFast.packedGroup 6 0xc7e00e822d9e6e36f41468ec4803b40ac1d9400b8faa1e641bd831f07064e0c6d1800b1b660d8400e83410eaa1e2477e83b910d641c41d581af1c7a1ea438282cf045a37f429d81529c7b15f42c58efb16cd08b63be822d26d91f4e9c18db30fa6067c1d54db3803a002c3cc837b07064e0c6d189b506463c7a4dac35d0eaa157c4da8bb3875206d40d8853f249d26d62b685a1067e2ecc71e401d80161e641bd83830f3e0aec18d8f1e80171e641bd83832706368c3aa879f0f4215b42d0800b03960aec7c2801d026a3c7c1d481b51b66394c29f93710bbd002e9c18da30eaa26d40058e53075247a2005c00b136a1e641bd93831b461d543cf87a10ada157c2d08e4d02a6250429d85df0f0a4dc40b681b51dab493c0d8400b8f320dec00e800b029e39324dac79906f64e0c6d189b51c993b463aa853f293617e43c24e538eaa06d46d985f92935393677e8f0d1c730b1c6fe49b58eaa1e7c3d0856d0abe16840a989410a7626d481887310bbe1e149b890f5033e4c5a6d1c31f0f320dec6d184db0e36394a6d1c3830f320dec71c879906f60c7c1c18f091c9a4e0c3cf87a1069e3d9c5518b131b4629c41d481b51d6359cc749c86b1465394e3a18f389c9b1e641bd838306a238e6786930b06c937de9718ec09b6f187c1fc4bb38ae605b40d68761264126de0bb885d15b126d600e800b078e053ca3549ad86ca3c32276c58b0f12157c8259071030e26b43d4431f863e13b43e983ab06fe0d043cc8ed48fa71e641bd96de863f1f4c3ea831e8fa71e64276838306f63c341a8834317661e7c3d08da31c9a2c9c3e9879f0f421e646d986530442193c32481690d9226d44db93009b671e1429f81b49b473c746db8ebf042e3a4c16882c51bee549477c431f8f320dec2768f0d17661e8418f96772422394c71582811c3a085c89c8db2863f0eac3cc837b0f420c7c7298da3050e0a347158e1d048609641948db39c220b1471c431f87561e641bd831f1b7641bc76e93ab042e0ca4a31431f87561e641bd879f0f423ac47688da9050236b4b28824304b20c7c6d94ed1842e0ca46d9cda7058a36ca758c3ab050e0a348378eb1042e0ca473f82c51da141be3d08243052e06c2784c7d51e3d2ece27693450f320dec3c4906f27822ecc0bb8383069e3c146dac7d51e120e0c7828e41076a484443493a71b694f060ba879927820d3c55253c1870a1e247829043076a1f544348f09274f217c9b0c28706e541be1b08761268a4d840ba834109da1e641bd87890ada16841c29043076a21a47de885f20de3df41b9815b05564e9c3ea8321275709fc1438ec2a74f0cfc71e8e4ca6c313b43cc8a8c9c7b4d840da44ed8ae64e0c71e816d075206b427685a5271b043c0dd5321867e5074a8844ed870638f41d4857302da06b43b095fd27064d143cc837b0f3e1e842af938d1f0a549400e8df7028a2c7458a81af0a6e3ea427690c12d160fd4990538d8f3238f41d4816d0ec215b42d08339067e2c7410e93619f3e14fc1b44e3d8f324e0c71e87d5271a1e7c15d837b1df70ab49b08efaa71b1e645704e3d8f3e0aec3cc837b1c7a2b8284dc53b0eaa15cc2af85a10c3e426a9c1c7992b614d861c082ad1df206846d982872c7a0db49a5c85f10d14d163cc8a72a63f1e641c183a906f63c7a76ac37b261536de14682811b6e59dc76a530b8f423c7c78683210faa3b1479b96ff051a092404c8dbca5c7084c73b52df89b25bca95cc6811216528a958c793250f0e1c1dc908125c621c24bfc3db12fe0f62088c1a1022206da133c26711a533de20f904e969b32b467e84dd19ed0bbe5a682eea507092c74352718c4207ec00686cc990f134c28b850d28b2566c01c843685df321c1778c88a4df08b4b41526d8072516292ac5e9040e184431d525187f6021226ac61509a9407626984d905e24072927c1250b69491608d81ba89ab135c26a85f72615490e10f9438a4331ed490c403b89a6136401d450f8a1a143a91ec2992a4208e28edd11d23b6238290cc5ff2cb100662e285c70d8d004e009801901d548460d0810f03614476296911c8faf14843eb847c9b2f157423e4d8f9b2e363c7a484531e9911de2cf851708ee15d27aac56b08f9365e9088f5508a2365a908c44f08aa364a8ecc09901d53c2e2508d408f9b0ef482087cc9d3f0eaca6b83b09bf73c2c74f8dd905a637ea629cc3d079e314a807c6c72052403a0e7c027039e5124036516b8b1e503a8b0c02301f601aa89cc3292c9d445613882a4a13b0d7c1ae82baa1135c8c802835f057542161ec92eb2e0d41ee98092c4a0db1c3cad243d388020f4a7f3c5e30c1e2354938863a9fbf1bbc9d54f9387263e4a2f8c0310be13d762928fe69eb715fc92a418d838e0632130c4a52489077e13081de9eb3162cb12489f8b02227a79fc7612dd53ade1a391389d5b0484b3c46418af61902602c20f18093aa63aa90889a070c6c6814ea788865b8a216c2370859088e111944c82571e8c0954e8d806e42124ecc26b28d909e613c89d8813f027cac04e75a8ea0dba72dd47706dd13061b79160866b1304a3c41f5866a07d271bd55b25bd352e2cb954299f7034ca714c97891a52d252bc0d329c927c62c0924e93cf160c98f49e58a6258124f1c07b27810d4e75b835293c3163c9c649df8b1a55aa3e4c7c913a3)) (q (ReplayFast.packedGroup 6 0x20661c78818a99b02ac0c154c987060642a62d3eb06b648023d7d3eb06b61ebaa56c343070239ec87f84fb09f2355443453e7870639629bbc7050c523aa297dc6ad26ed06460bb96d10b16478c8f0935d0fd206423e4c6b30f9147069f38a989a4b081c692433386620ccc97d5109a382240a24dc49b087a442223bc6af2959026e02d85170aea11dc04d54bf869e2972782cf0514c952e654894b59a763a841098f32a95f361c79a82511dbd521e82687bc95472a8ca4354a186920d3c55f4aa386a60d3c551548786a62b326b8cd711dee3a241698f02a90b17645814e399c723bf278dce7305ae374a6b8cd711d220b3478d53af809a18449d7547f84fe39f2a3cc3c9079611f41b74a9b9532176454d547788fa499c7e2847ea6cb4d940f05475a8c2177aa36cacd0ca22b0aa35c5812239518e46992210f8151862c8879b0e4e1efa279cefb002a00142c893c309e614e497f544d8012006c0a894eea69f10f40bb934ea88f165caab534d8e5e4d3235ec56f0d7a2302a1ac153128250d2367c5c70d9d50d6460913e88b7127c1e7845a9c6302f4718543381ca541249ec17712790906120949d013b02740d2493d8e9a1e4c11d839d127a450a6eec5330b5113ce2c884f29b675a5c6d98ddc9f23560c7c8950a997b164465e54318b22054a9fac133006a053a70dd2df1c354e3eb2d938f05a60b546ee538f9bea0b5c7484e1b826e15d2098cefb02624e3a70ac2f727e9382670a8e091c353856a188e4704063852a18c2070416383a44ac89517f11bee02886fb01d9503e365801926ad4ff635796609c77034ca704e139c2639141628e3aa7d71d5400587daa7cf0f3c54e524b81a6492a9e8d6db21b94f2e4e79186a5ab15f4a5184a325a94f061c090fd269658f29dec4b50d911176253868108b94e9e0d7905aa707426499052278192489a9b9d17b0db14d861a78a7aa4ff02b440f888d24fe46929a2c3bb1dc321a44388eafa10e42e43544ea387225be2740d5a307692ff65fe8ea49b170d2c47e876e9ae30b141648eae9acf362c6b88e8104a2359a6b8c253049e35c26c5cd8b1d4609347704fbba4d23eec1a48adea633146498c53218a821d548fa43bd869e0ef291ac58b246947f6a4491fd200d4c7e25b922ea62f051442e8f959f2a4da2985c05108e60434971c09901d94a3e5518a9f29322a92934ca971f762a8a930d08b0a820d84179877ca3d31bb4377843683a317a410981d0a3bb29b42518a6ea39f29bc3578a68a39b0134102806aa28b1714a2347038e421c0a89cc107277944a63be878506be5962853c58f2955426e29d85269fc717f4114865c8cb717f4114865a92d325a46ae42778c0609dc7f1445d8aa615548ee845ca0df05dca694f8fa9424dcc2958b1a9f0b4f0c0a94f0987360e5453e4ed58a6e4f0a1b5cf1f06d63bf203ac79f0f42425c03a4e53902e13ecb8b4345868a0ab442b4e4d80064a3a42bc39503d2215a6dac85f1b6937de0bb913c9b673a441638e889b47128c7c794a29953198479949b585763bf20e9cdf71a4d002e0058ac11e121e641bd800b03a62b4c7268e5683a7074c2af853f0b6a3c243aa879906f6394c6d1817700161e7c3d087890ada16844a5894715a632a476a89b50bbe3e1409a8fa926e2464c84d831b2a1d32a62c5815315d2133c0a2926110ba32a45728817096222b421e8ae6936b074c29f855f0eaa1e641bd8da300163b544da8e2f15da4e048e749b580163c2456989471296074c2af8fa702da26d46d94f099e121e7c18682bb0f320dec8534f0980162b026d9c79f0f42157c29d87551daa177c2b685a11b66464c0cf950e9e0b05145744efb800a49a20e9cda300161e240e98ac115d645145774741855a30aa0e9c00b15823c143cc837b1ca6368c0bb800b0abe3bec2da81d309621d020e9cf051ca6368c0bb858b0016157c78496a503a6243440f81891e3b02b450041d39b46002c78e94cd188a074c5254f1d801629340e98c469e131e640058da31e0a0dec3a0caef15ca2bb438886310e823ce2782ce531b4605dc005855f29522b0477d85b51e0a130c5004f058016074c5734efb8a5214dc8e68ae883a7165c3cc837b1ca6368c0bb858b0f12074a77cc53b1da9004e1e4836f1cb6004c35f84849dab38f4398877c9d7f09f47124e5380162992726c573036a06ec1d4816d021e06b21efc3df0cb938f62fd85f9217536d61ca90fc9b6715cc2af853b20621e1430a8fc69b47002c3cc8af0982352bc474c57f11d1074e21e91a519da4cda005c00b03a61e6456749cb93960eea5aed4db0f5526b6761831f83d23afc8e58e1d10d2068442f93611b51074e00581d307061e242af8a611592162c1dd886b10e2412c83890b9010e1ea49b38f6902761c1429490c1158d074e0e9879906f60c7c3b295a913590c7e0e9800b0f320dec3c4831f18220d947b38b5d07123c140bb8db4863f074c3cc837b0abe3e9c29f8ed50abe3e9c29f8755070615b42d08f1f1e12067c0d0831e876704940d841d3a63e002c53083b300162b340058da31d250646096802b0322074a6d1ca7b0b1641c4894812b036a59cc5634bb390d60eea3e9c1b51cad0ece1c1879906f63c7c9c1855f1765002e3cc837b07063c7c3e9879906f64e0c6d18db30eaa15b42d087d5001606c40dd81a10a7e) (q (ReplayFast.packedGroup 6 0x582a36dc1bb29b61b6c56d53e790ba466cb1e46db870206ec2c283bb1cae5bac15382a510d221ac134814510be412c8388ac906be0ddc24a8b1c85ff0eac9f3415b82b61b6c9d381af2d4e0bfab93d2c329363aa41af90552e1f4f3432e42ff8a7e3e9c2af875509b6421472f82ff09ba39cc72b837b06fa1ccc179878520aa5c2e14b865c85ff374c0a98e5705fe0bc4a4d57078bae1b2236dd6190db55bceb4b8adcadb70e0424a46db82b65b6c58c8adb2e0e2c7496296f3028a2b2458c86a52d2e21ac437904b11ce5c2c1bb96671cae19ec136829702421b6c7508a9f042634eab85d62315695c1e56d87912df30e042c28958ade72b6c2c296eb8702574404356e387125a5cafc8958adb75864b6d56df8c6a1b82b6dc75502da0ea49038b1d2db60514564835b06720aac1c18a3326965b42b6dc5852d8f5d1404344798b2611e2b54c52b0b56231488b969787120eeab41cadb2bd62b22b2fc8192caf592456d560ba1be16aaae8d04b17654a2621e80d925e2141c9444fad9ed651947d6537786b6428ca4d42d993aa511c412419981b206620adc15b05b22a240bb9377293212fc5409285262e29ea9bbc585036a2a1c72b852b0b56128ca3788bb016a412c53c885d06ee29ea16cd76505b13eb64148ac51f5a2b0a942c58f258a1e64397949b1d521eec1af8fe885b305d4903837f0b0a06d4ae382d8a29f128c37042d982ea161451982d91cae21ac05a904b156a21741bb8ac8a1ab2afc98b8ad496bb128c36f4b138d0221ac437907111ce532c9bb86da92b31a045ae49558d021b6a0add61902b62a34b3c8a8882b71d542d08175071e25544ba8b1d12e228cc29f94952162574c43580c902b6561c585904b097221742da8acf0ab615741ad91930902526c36090a292ab1614a6f8b192b661c14a4d8341208a2b748c5835b15951ac60eb8494829305245894495ada25b1c8f0414982922ba44ad8495162e2a141c781752b6a281c27b81b5295257445814495950a0e3cb05414996262ba44ad90d507060524587928511b62b64aae91f116290526a548b0302922c548e99131140e2bdc23dc0d307ca1254b2f4149a9522c0c1c1895512b2052456c816d07521d84ba590011cb2157c2b981af223206b45038af708f6125491c85b31e8105261c1858b229e05dc3c896c310d221ac42f904b20e25b441b9935d23c2478c3d582b1055e08fc015870d0292203c22985c30d62352aad6ce4b2a830a741b341ed83da07bc0005039ab0640e47b55521ac4612848975285aa422c3a8b9c43d091a1624356859902ee46f43c9954088d7034c2354715894656b216cc175070a56fa0afc38906961d3c15693c11ede0b64189836d0f2a1e5c0af8165250a05040f7823d0e2917ce0f4917321410b660bb8389055a3dbc87e82d911f20c4c1b6815f02ca151c3ca87970be607bc11e818b005a0002ac0c8bb20964d4aa3ec0e100c1174e0bb85d2a4a7595ca51495b92b62c425dbcbb726bd256eb41925315d2256c589834b0e9e51f454283890b1e05dc1db886b10da412c45b90fb15ee4fe48d28a0692b7494c574968312b62b62a2bc35128ad256e589895b150a47c486ad12d162d256e58990d506a22b1c4ad92fb162d256eb9d817712b6255c3cc94d71466574c4358b032096560498050d5870a05dc2c790d507721424434886d1f7a22dc4ea90fb1606561457b55818f461ce4b3583772c46102a929cae924a65a5c589525395b22c3cac0925289371e4c2cc849aad330d2c87f8ce710d55a5e8808b0ead0f437caf95557a23e555ab41d68315d15a164578870ad072c4458a9679a9465416b5e890ea1df5b6c8774c6b8946127463550f79cde09cc6b1488da1725992420d0f7120520f605a86850476095c41e884110be223496c95049a0f54cc683566380065c9a9cfd39f0d661ab4637565b896216f29cfd39f18fd550648a89191156225caa045db8baa176c364565792061abc6a553818eaa50249c04849815a2122a7ad4f50995590e24296318aba15bc3df5567816a559ab12d1bd173d588e0bb9582a68746949a18816ac2b0324a70525f81a20f9424a92f093a3497c35980d313a1554e8ef8b16900f05d4b878f7f2aa51d6e30a878480eb01d43ad41018306201c080513b9d0e48849614ea58b16559489d8ea4ac271e4cb8591bca6f712b49bd4e399e1a37f471c82d51f863ce2a76c85f29d958160bc90d6a8c7518c9f155e5a6960dc2aedc3831395536ea6d92a4ab87570c825911f20e20e740c855c3917624541ce86a8ab5b4b4c5194bbf87022efa2a6c55108d10fae2a68797000205941f588a8a6b315fc9ac55a5815656fa9c5c8db07065572718c81720963ef445d938a919708ec718467d8cfa232aad1c1771d49545ea8b8306ab030c340bb857f15d20e0c519886910d621c47c1885f209641c485c8a850322236c1d49622aa732c4458b95392eb155ae1cd955d917222ec42f904b2aaf41c40c855438f261e4464052538afe2ba458b92531625218695890e12e2a061c2d582c709f221847be553987060e7462a552196264404574550bada64d2c5195505872a5b5a8d9cb1723662b1aa77c00b2585538e1c481e90692538c8ca54e58686590aa71c86910e2215485c91730b554b4e9698870a1c7438c6404aa995522432a6dc5732001) (ReplayFast.packedGroup 6 0x3bc36d42ff81e6176417f46db94f60c7e0a28f9b1b350bfe00592c30d7e136c0a981bb05fe1b6c823877f0c96211c15c817b2635023e15895b5011d0b8e0dd8e4a811f0ac407981bb02b6208c047834106be0b8c90396cf06fe0c7a171c35f068203cc0dd919b01e606ec990936f05c62b8458e8aff070212ac71442e391da03cc0428af9153e019c68b408f82b61d54845936f056203cc0dd882305c624dc49992790e0a1ccc392894313a6023c57083491549274e49f83491261250e720837d04de02b46ab4933928624cc4b18389069239ea49bc15b056203cc0dd82e31cae0a641be482389b6536c4e942b182b6136c158815327d60dfc49b818f036a208c5128341063628bc0a28e531b9e372c166837904d2371a512c4db02a64fac1bf818f036a002c96186bf0d4a1d54845936f144a05147298dcd0e0a0d3c9518a9b153d28965648ac51586036424893229047063c0da84db02a64e94411834127d60dfc517482389b6054c0c781b500164b0c35f875521164dbc411814528ca3734a508a251529208e5648abf158a208c5614a258eaa422c9b793eb06fe05d495187051f2e2b249048abe926f056c15893eb09b6054c49b83a9036a5864839831b1baa372c6e78379144a09a46e382cd27d9289614d8a24a0e71d548458a7b22d22a0249bc2b102b624dc2ecc3610682002c96186bf06de161483985d90e0a426449c84e3127d176600592c326421afc35284db02a646642ec81451bfa4f9e14c83788bb32b142ec8ac2a3332b2457c916982ee4c5a839c36106824fac1bd837f09b6054c51781451b9e0a740dd4dd5828a29ea49bc6db126d248676184e3828a138a36dc7050eaa422c9b7800b25861afc1b793eb06fe1b6c84c93ed12711b6e1bd8dd51d86248436d834315c124864908ace9d872b241a18ada9bab136c0a98ded028a28be8488ac8926f002c49b92c2908f1afc1b79199038a375449c42ff89b6054c0da8a7d14f605141a18dcc8563056c15884db05fe063c00986430e4a1ccc39787050eaa0d6c845936f02ea161451791e512e2283c57f91d5212e1444961856f1d8e2c2c06c884713a928be0c7801309b6190c39787052b662c7217fc18f036a0bfa42bd70715b50ac60ad84db0562215c4e9c0130c861c1439789d28c870d6cb5e864280270f2c009464386b61dfc321864b20a2432493d49d3ac322a1c546892193a64d9a42bc3ab070624b449093e724010ac60ad82b10ef31d540b683a92bfa5d2ca6286bf06dd0ac60ad82b1240e5b3c1bf82e306820d7c18fc8730b0a05dc188c0b51d010b8e0ad872f2cde0dbc26d877f2d7a4d52158c2b106be0d0449088570e661c9417182f30ef24234188897115c22a940bb9097070607a49618ec30f120c7a188ca2f21223bf4762837f062224fc03a4a2f92be2b6c54f89ad8706425c0bb879103d226b242bd32110ae2c7457f8383093a38a242bd32126de215c476d16926cd215e56d8a09153e0e240bb91cb10d2217cb69844185362ad21e8c2ab10ad0ac63aa908b124249e438287330e4a41cc1588b1d141e25c45708aa515fe425c8ea838306924b0c2888e290ade12447638b0a8563248493c87050e661c9483984db011e513448f81c385360df2047c75521164dbc2c29201212e4754828837f2586144451787890ade4324306862703ee50fc02484851132070c9b78585099e2a7c56d8af912c22c1447691cb05620abc0bb8597028621a4435885f115a18fc1b9808f0882137c1e88000a0e71d5484589210ca601fc84b9073053a283a839d2c30f121d54845936f0b0a56ec44cd07326cd01fe008800911320a7403f52798eaa422c26d877f25465af493c49219cb6248293cc64b26de49e487a91990d7e0dfc1558a2f163a2b845528b0b15fe0d242488e28945f5b6c9b38a2f11715b6e56d96db2e0f0d2454f56db953e05dc3c88856ad7b072c004801b038a054418453e786824f9ab0cc52b150d4f9e8488a86a3370bcc72b4e5382ea394a7dfd5d314791caea04872a9ca721747298f968e57163c39587ba9aab1744b834b13a1924b0a557ca3310d221ac42f904b154341c424a48f982ee0e049f3484d90d221ac0eb885f209641c4b6d46b1a096447c83886b089c70ab447c84e3109a13ec27c8d54920315840d248ed810e466c8e546db828a24020adc15b0db623b45058aa103622a249178175019e0e3c2438fbe954323b450587af15ba0e040bb853f0eaa161405691a51d02206c1a083491142526c3c28aa10e0a195c88e8afa91db14fc47681b120923b247d3837f0abe4b0c3528aaf16260eea557ca8d155e283aaccd499090e4b14352920706fe163c3cc853f0eaa526c85483412b3149262c792c50f321cbc94287bf0f763e2c1bb957291db23b4a4c8487258a1a94903837f0b1e1e6429f8755077621ac437904b11ce42a4397817710ba46944fe48ed8f5e23b41bf853f0eaa168426d83bb10d2217cb0c815306f6395c6778dfd0342067c0a28dbd003a2b3c762879102ee4922b0cc8ed06fe0eec435904b0b0a05dcb0c87052b8a46945075619ac32526a476c53f0eaa4fac3ef87db0d4a157c2da84872e6a18a437096bd11d95cd629f87550f0a58661af82a68f5f14fc3aa816d07524efcafe87ae8db7056c36d96192dd72824ada8a868db7056c36d852b0b0a)))) (q (q (ReplayFast.packedGroup 6 0x15c2c293a7164a353c7ac83911f5a2abc56e875902da1e4c04388172096217c4358f7d076a0aac1a0833b2c6a1e127d6c0ab1596353e02b82671a1e02ac59293a70b0a1cbc8738add1a9e282a055c2671a1e02ac47cd4990766416a055cd0f00ae02acb5f853f0b0a374447c8ad115c61d641c18087209621ac1da8341069e1e043c28aa70e0a195c9f6852d160123e618688f88157343c13380572d7e4e9c0558a109a1f3eb402b8d0f126a2c927f5ca332082450a7d6cd0f163138ae0bb8793070e38ac0434f739c5a0cea687c0572d7e343a752ce29209621ac7524f59828a2b2a752c38d2c7902ae873872f0b1e14fc05583772cce1a5cb8d8ae30702412c43583b512fa25e41a096b88157439c57187a301e62474055872f0b1e14fc2c2897d12f205dcad18381103a2ff4445834106921e043bf8aa70eae193c32b88c116021eec33d845a92d705dc3c9838712d538ae09d951691f32b4447c8ae29a9f163c07987a31c560e341bb83bb0f7e21a43c490e4909b2b4498b8b0084cf099c6a780570b0a05dc59283871ee6282a133c26700ae5afc5954267944a353c02b8f59109a0a9c2c2835d02ee1e4475296c7157a099c6e8484d8f222b8c9e08ad1054e0d7c4264f97870a2a3a426c1770f220e0475283bb109a2af27accd4f00ae2842716c52720565aea715c38d123a0eecad288690aaa4392714d4cd1239272e0a289ca990b5afc6424dd5870657126e8c14515a1367e8ef9619145d355e1a4907e9a9f355c6a78d9f1b9f5afc5914d9f8b321614267878b02ee0e1c5128d9f15125c44a3d8503120622ac226c44d1eb1367ea538b071b375044a2389149aaf015c5958057164a353c02b8585099e05dc6ab94df151d355ea538e0b1619353e6a78d571ae724d458e4d6d963a3da445c908721ba2b826abca25126a2c626a7c0571a1f161458f852b2c162c7a684c7811fd61e12600c39113c657e41dd4ab9a0ae4da2078c7510b32461c0b180f0955f05145414aa193c62b72541c3432d8128be5438a8f151a520453e4a258d5a0e444f3c78b2219278e35683912219208e1c7882293a70f9424488912455272e38d9234935b0e244e5496d801640024b5d5e5077506663ed837f0331250e35f9156926f0e0ca6e491f8692411236dc38929b911ee825911f15410b6625280ad28dd09061208e2a84cf075c48f418184fa35b204ec52b1f65015e02b8181159a05dc23d809d0db6208448782671516462c593858f176e4c5c57e4267a3e2279c593418180ae25ac4b6847b0ec202740c08a8b05b22c9c3cc858f2e762edc57e8267164246a4ab04267a42a163c3cc817712d625b44998b0926021ce43dd966b0c02099c34b8ab90476127c05a83cf1dc638b48da8d72926703641f2849325e10b6602b8181151602740bb879129be2c84a5482d91611060602b847b013a47c45938791075224cc59094a9030254445848a0d0d4a5982499c05708f647c459387910b0a0e0c4ac491f87062aba170c16d07521d840cb82e1067d23b60d794da88f7027402b88ed08f6247c51a8b26923f015c56f88ed08f62a2c7b5882502ea0274a548b090f22511a23dc057013a52a4584891f164e474c8988a0d08f62bf248fc057013a05dca548b090b2e16142678791030230045064181a9522c240d791032d4e56bc2af8afd0a261f6424486a5030123b602b8adf11da592454548ed80ae2b7c590809d0b0a23b45938a330ba621a4448891f015a283248fc58f035e529c9fc88951612578c57e48ed8f22015cb7c8ade908f1d841d4816d0fb615cc952938d0359208e0ba95c6813b015c86f809c8db7217456644e3a95a2b3217fc2330442065a158c2dd067d065e3b083a928d1056e90a868f2235027626d8f8f0b0a16ac58d408f80661dec05f40758d9a4ed404e405782b6023c29f8dd100ea4fac1bf8057031e05d48d1855b0b1e0ac40cb832306360bfc3828e53158a2b3c1e8c79105b1065e00592c30d4a4fac1bf8c3306c21c147298ac5157e065c06c8e51087a3eb441489fd112e58a44f142b182b6023c02b807527d60dfc6e8853f29364b1c38286291ca651b444f8ac480af01d49f5837f1ba214fc2c284cf07a20d0402b87af23462a0c2c781770b2e10f454683b50f225a1202bc07507a20d0400592c30d761a949f584db02a6374429f87550b4230cc15883610e0a152c27193e700ae0514b308ac480af329c6e7819f0342149c6cf805707f212f46fc80f90462343a02bc003001a015c05f8d0f01ea353a271c58513fa138c4ff43d180164b0c18fc53f0dda4b1a17fcdd106de14fc3aa85a1098200448bb40758a7e1d5417f834106b60d7c158854b211a0c7c39787330e4a0bcc1e88075002e0024498893f017e02b40f48d6a80eb37441b7807506fe0ed42ecc86b20965c6a1e8c53f0eaa0ac4846854b1ba20dbc4ff8a0f123e26b44fc431f85fe0d6c1af853f0eaa0ac4846854b068237441b79321250a021418f83d1126225444a6893f2dea07a406980671a110f467548dd106de4d5218fc9ff141e247c4fc81770f220f448bb42ff9ba20dbc29f932929364b1c8ea87050c52254444f894c856357848d1408f82b6136c15880f30376023c0a9800b27d64b0c1bf86bf05fe063c0778a2506820c7c51742ff80164b0c35f84db02a603cc0dd82ff29b6) (ReplayFast.packedGroup 6 0x4c4458e853f066a1d641ad840c866b0d041ab826685b305dc4839153163e14ac6a782d914220cd43ac835b0af1241e5478b2b23162b441ad835f10b32b8c48f8aa6909b454c0da834109b6213453e835b02a64e9453d484da2a62a1c413c38d212115e68fb884c881b2b3c72993170e0a47d457f4357ade22b84ac394651ed62b3c413835f10b2241c552426786822a348688a7d06b6248453d407f8156113402b858500fe454c0da826706ae103498887592116136c2bc8a9f12ea054c5648145069e37324bac75921162be44af896309b61cbcb67934d2e761dfc43991b10c9602d41e783d91ab639744b8cff5017915e6b7b9198881b099c1ab839322a606d41d7884b1c86350cb7b885686af099c0ba9153163e14ac6a792a30efe19444268b01093a5b3ca3780b510e5099e8a981b5151e0e1ca9e407f815611342c2857904ce0e4c03f875906ae14fc994976323464c3c20687850f02157426186290e0a394c82f8acf12ea25c457f90a3223a227c44e8b0b1f7a1ae45fe95b686af15e4133835712222c721abd05d1ae501fe055844d0af2099c02b84db075e0d5c2d29329136e130c03f897d25d658741ec497d872616144be8ae115fe4a3c1e783491e1d25f61c997111e7a11447a0407fa65201fa1abcd6d20ba367c56d42678af202ac2268057165625e44be918b15a233d4133875906ae22ac29f93292346507c3c287811602156c2af86290e0a227c58684b724e61ae42918e9f1c5a0cf2455c819163d0d5e186805716561e441c28175015616141009763163e3da48488e3123ca22e48f0885f027e0d5c1b842679656462c5688791070a05d42cd8585099e0ebc5718aaf1d4a3dac99484c3104a2c04825863f115644749ae84490e0a3c4495182668af302ac22680570af21d645478a95070e2a349a28a86952b14fc994928b157d15e6055844d00ae16145468a8f14fa2a542bc90769a872b24a328ada97fb03242404abf8b0a2a348ed8a80952b2a3486889f9869229da4e5d05d15c101fe14e807e926302b47ca4495a23e41c424a49219396580248ec3910775138689586c4889b02ac02b8585099e11342a58abf2262526425b891d21ce248405684e10b3224c40a281831f2a205c9a78af49243280c8b489fc923b526425b913113f202b448e84e1124239a4498c5990b0a133c56281770f264ce49a9492182ee435248ec9f9293212dc1b784870a7e163c89887a30b0a1cbcb6796f7123a24844988ad5153205dc1c3834917f924c62c283cf24fe21c44988a9500ce5482498c38d232a0ed44988341240524864908ae293f3526425b8a1113fe28141c38e6902ee1e4c4fe94472dee21ac8ca89f889c3161426d8b012a2a2c346e8852d09c12afe055844d0a9614fc02b8585208a26dc3ac8abf265219441a0835b0efa0dec3828d43206e283a6a1c4db02a623846fe890d028a207cb8d89fc957f152c4db97630a7e10363ac8d4306b61e043c287050c522afc5078aff081a2a9255fc585070e57124dbc5851aae4ca41a08abf136e283c57080ad071a3eb24dbc78b136e40de0568177070e3a0255fc35f157d355e29f807f0b0a355c5078ae1154a02b41c683491f5b05dc7404d578b0a1e2c7d689b70e0a02b46ab83410f021d2c1c39353206e48da03fc07f157d41162a5853f165628443c8971b103a412c404886b1d4a2b8c0b69763154e415c580932922320d041ad8561076a489c82250578942019c8cf4ea594225c6c825886b1036228440b885f070243f45688ea526520d041da4ea58b0a2c04490911d0e0a4a6a6a1c4db210a3a940429059015a350c0a2871b20ad350e5618a93079e350a82cc9fd14061e2cb2050458b0a2cac5088dd115a202b40c1871b10362074450880926d213948b78b01079a2c3432890f09d4b283c57f8aa5159e02b42508067028a040255fd04526520d0455f8a0f15c22b3c0a282991d492afe3c5907f157e27fc0a2871b015a415eb8c8182a08b41145078aff159e02b40a28f959f2a060a822cfad0e0a1c6c9518abf06824342820cdc91615355e2c290d115aa0f3c250927f22cd26de4ff8d5713f101fe29f865325360d7c38287330f0a4c3c03f8fad141e25d457f80ad0a5a0f3c25092f5136e2c2a7d6c58520ee238456a890d114a44724dbc4b724e924865538a110b0a136c5809515094249fc43891ca889b02ac02b844d1f5a24d4490484b9ed222ec82588b9210e161426d90dd26a626dc42596cf157d24867d68793070e2484820872f159205143ac83870b0a46648458341180d41063ac91f702ee4664b678ab52b0653b440b49218b0a2b6c4908fad06232b6c1c381770b0a39a456496cf25362ad442b831092431c14397892115913eb658f81770a56353c16c8a11066a1d648fb8b01109a1274b67946f016a2af219ac1770b0a2b8c1c08f59066a21327acd6cf25362af413383109a9f1c143978dd120b1113602b8d4f126a015c6a78b1d070e2ecc0bb878b0b321614267904b20e222ac226935c9a9f2cac2c284cf163e05dc3c885950a564d9c45c88bb115a412c8388d0fab724d72557c30d155e35b41c6830d0b0a1e2c83b949f0e0a41fc48a891b0682412c88f907121723da442b84959c5612540eb837c955f1614b548b1e84cf0d2455340ab8156099c47c8d0e815702ac1338d0f0a7e)) (q (ReplayFast.packedGroup 6 0xf3409d90712d9a13c2224c3912689025e00e8057012e154c224486187024f04afc963c8aa7154c430940b079a027a430c2b71421154e15b8b1e8893281c22485d318f5117605685528893481c1d48ad9140e1174587409f815a444cb324097803a112404f8861012e2842430c449163e027e00e809f03765b2c430890113fe1d5429d95b10e6a4c843be86ed0dea1bc4a3c8e672e0212ac4d749018afe2b74aed89fe90c35b2c0dd81ed2b621d5439a9035251a4c841a083810afe39ec29894e3153107b622e853b0afe07b4505409f803a027cb658ada813f2184480830d0eaa14ec1c0809f0e6a241c3be89eb13da4d5204fc09f00160dbc490c6bf2585241e2c58177206a0d040568e809203218458e906f1631218600e8a088893015c00e8a070892174e056857f0aa75604b32445d815a15fc2e9444980ae2c3a04bc0ad0b1214ecb329563117604ec825888720e246942a98555012e0f3427887050f522caa055c0ad08ba534a00ec057003a02ac0d793a70a964aac22446bd8e6a053471e878e889306bca5387c70d964e7c65f84492d7e31f2224c5890b321e2c5128c6f02ee0e1c21e96a088830e3475d40ab803a015c22480ab09de04ec24a844110c213bca0583c70e5a164429d84d30b464f0c4a08adb001e04bc3ac96bf163247dc2608ef92e7212ec35e444189de04ec1c6844110c24184564486189de04ec4328bbf15b612561c384418afe1e4cb8a8086887321a421c886a815702ac220857f092a2b3c0bb8793070e218224ac0ab088212543544857872241e2220cb1d02ee0e1cb5f950b08822c6224ac30d1202592ca568ace8157112424a80ab0d52213457040ab8e6a14ec26985a315b61d640b6835b0fde38b4055833a8d531e2c2bf83872aba5c5435495571229125624a857f10ae592c55283492561215e24a857f071a1cd41af81770f264374b8a8915010e447c09d8e2b06e25cbc1be4495871a0c3458e90d1092a215a480cb1d1d86434456d45578eb214ec2698557067122be2b081732269219629d91be8fdf1d641ae9030892b162c39a835f251a1d2c91b8915209612522a7d19307f111262cc8b0f02ee1e4c1c385892e2a4d4c87095f30b5a13d427c84490a9d119635985dd08c904f62519620803b00743bc813c8f1f1d641ad87828ef306bc955413d803a152c02b813d18fe529c638848d274e32042c481772a86528c481939f1a9504f60d794a7274e152cb5387551f4e157c3ec853f2b62395cb93837d05e61e1430a82971a11007602b801d027a2c7c58b84ef02761cb42bf877912022b440438383209621ac45d83bd114e4014553477989de04ec396884d0afe021c571904b02ee0e0445d8f590b5a128c5924557867e0d747cf413d803a04f459581770706542c14d8abc828339ec435911709ea412c8388d0f0aad04f62c4801d00ae04f429d8b1f16562c9425185ad1176412c4439071028104f66408c7b25aa31fa00ec057027a007238cd66f258a1a94a42895727062bda36dc449115d04f690383a9056e2b6409e8e5b0db61c64a568ac68e3359bc96286a5240e0dfc61089db18da58f49c188692e6631a236dc589240e0ea456c96cf2dee21cc05a85d2856f1e6429d85910e5a13bca05918f0f7e0f1c17887ee827b481c1d48b0f0b12248204fc53b18661cc4483401d8eaa168c02b813d0ef2396c15b800b06f64facad892c3234e33bc0cf81a1033a1aec6de809f0a7630cc00e87230e623b1484b81c90b2709fc76f409f86f633bc2c98575088e027c0068edf03fe189613f8ec4856f1d5415b853b0e6a4c843be864b029a157c37692c2856f1de456c8b1502ee0e04432829b156504f62c4875500ae24d409e830d02da0adc38a8b23070605dcaae87190b562c1c29894ff15f50ade2c48b1d126e2c6209ec935056e162409e86250a7607b2312cacb295a2b7215bc53b09a61d542d187350db605b41d4934706b657f4293819706721e0c312805f1c5a0adc844864f21920fe498096548db714ec2c486db03da2c8c3c896f310d621c4825907121721e369a987ab08a616b238cc79128ba13d47d946db8b122c7458c86db15b507b625185ad11762314825888720e2445c0f68141a9961c140a041edad2e2b820a0c68112d61eaa09ec58915922c747618b1915b625844ae868107125b8c87f895929ce04f40a0886910d615543c6878f0e320b3c42a904b03120c4c05381ec92eb11fc1b7496ba41a45d41e69066926b015c49a8b1125aa2c5249ac05718ee59e463c492196222b6425192d32d2d241e00592c30a7630cc391895f212d1fbe4a0800b20021d5485a87d90a76134c2d190310efa4f0c863836102f61fba480cae3295a2b42453c57f0b5614c4580484d8eb20d6c819484b9b922f722bcd6d7114e588a226c5851571099e28a81a480ff24042db405780fe099c02b440d81e6574471443578362395a03fc057215e01fa0a2c3cf1e4d01fe02b814500fe0d5c5458a0d0722529c8e98b09164e1acc4f3435780ae01fcb5f8b20866b300456e43118b2e4b4216cc56121b5099e1c391b6828b051449a8056828b01fc58d405780ae01fc59440ab855625aa03fc44d0156015c03f834105b2099c8a9884d07260c441ad909122a616145648145180d0c464258d430e5e0c42133c3410b0a099c0ba83932de2) (q (ReplayFast.packedGroup 6 0x13bc196847481db027c0c984ef1282502c1e380431df605bc39685910a764f14076832d02761d6462e8b1f0a860d04a17432d89de250419640ed89de04ec5f289a901da0cb6277940b00860f1c39685910a76134c2d092c50f32597463392ad0d1e4bfc27992a70261064e0c98819161d064e587857f0e2a2f7a09ec01d012e015c04f813d066a13bc09d819303da0cb223ac13b0c9d0cd60f684ef027611d4325922d0669150e0ba96ef0a8511d65e38bc115062f9a0f6d40b078e13bc39685910a761d5496287992cba3be43be866920aa42d438189410bbd04f623a809f813e04f40f685cb09de04ec0c9864f892a2a3a2e5c09f027a07b42bf8a85077b4c4458b41ed86b65cec2bf872f0f32463c426877f0a521504b5e817720aa31ac2d488bb2096560c1de81ed0b96193cb898872877b0dbcb898ab283db15fc83d8823134d04f604f81ed027a0cb4277813b237615fc81d8ae2865b0cb4547413d813e07b42bf813d162e2c4456c84a3210504f62bf8bc517be04f45f141ed8eaa1e640f684ef20660bc488741eda40e0dfc04f81ed150a05d42bf8f8315b2465454e41ed8afe1cbc1af9723231e31ac29485a911723ef45428f6b15b103b66008be6813f027c5438b1f25f62c6204fc799161e13bc88782f12069025e00e805701da025c04f81b72b61027e0f683bd109a05d404f43bd909a2a120f6ca87109a557a0b8c13b0325027e7108a06812f015c00e80ed012e027c0b883bd0f8a15fc0ba891f27d607b41bf8f83127e58f449c47c5ab6a28220f6c53b0b421d54a778c33230207b21dec171013e06dc53e89f7077a2a3c53d962f15190ef629d85a10eaa53bc619918108ba1afc39180ef212e369406989a483fb1d54a778c3303db117470c417183fa2a1204fc09f02ea530cb2b809f950e27dc53e857f1512539453d4097803a03b402b809702e2027c0f6857f1396417484184a5141d07b63e38978813f05c45468a850a762a1c04f89f682e307b40fe83bd0afe05c40ba8e21142105c639a853b09a633d43aa918108ba458c4ab8011003605c426086bf2586157c860813b207624fa1decb1f0e6a14ec67a8755230211748b1895f12ad07f60ba8a071c422c3a0f6c1b7150a2a3c39a853b09a633d43aa9321230211749469163010a07f44b58956812f597c00e80ed00ae025c43281ed1201025e503809720de2f7a076c01d01da241c42c83bc8c9730bcaf58c2288bb14ec398864b0ef90ef622e87ef053a229c2bf87c520ba0e4c7c98aa5077a2b3a3e2c8a70afe05d456887c5154d229e58f8ac9153e2c741a796f08fdf11743f78a87151e2a342bf878b14ee4d8494348578912496a3f7c45d114e1fbc3828a87151e215c54648a7914e247eb41891f20ba272caf58ace923f2b44af58ae2914f2a3c5468a7b2c5e29f242cc0ed109a03b400e890708ba25f44cc88a7135e2164570891f1549216682e8858935f551c94648a7914e2cac570932b15fd229e82e88a711723ef47b58ae293332a344d7845d133227e453e49af88ba4a34aa38a810a6228ba4ccca7d21a22a3a4bec01d01da241c22e8a8712f32c740ba8adb21ae2c7a22ec45d1cb61d542d0853b09a61cd4426877d22c6192c4ab8011003605c426086bf0756543a4b5c1c52bfe26624abd0c91dfd064e96b904b117658fc1c784fb032524de1d78bc91e3d24d635795ca82831e440bb857f0b2a05041dc4907803a241c40c8a8d25aa2a22483c865163a2c642c58791070a2562432c01d150d1f161c78f83077911d65428ad92bd62b1a22ec1b52b6103b600e8935036a070c72b409797c231e46168c7d0afe128cb138f6a803b015c00e809701da117423a854da8161cb42c794990eb205b47d48ef9081e47f223ac4ef2816010c09d84750e5a526429f854d0a3e0d04911877d0e962194483454d89de04ec3e2854d12f21f12483cae310c22b42432c3870a851f16277940b00861cb483294990a7e488c3be877f0eae34441af8bff27b9153621c893e88bb5264243858f140e11748f8953922325d8ca998589015a44bc9a9445d940e52642a684b708ba0dbc96287c50d4a59844eb454da932121c82d853f10ca1d549f29207258a1e64395837f03421a949248ac712ae2b6458882ad068658f4acc88690e42215442f889120f60c4c87e836d160609fc2a6445d940e02b42c4845d26a6205c42f91b315b1117650380ad0b1e4464b6796f708b9219658b8a0709f305dc1c38c0d077511760618d0681db007404b845d0b1a13e423a80ed1b9e11d459540eda4b212dc0768b2a8f5f134c86644f9812e3ac422e447588ea163488c95310a7e1d543d784f91df2002c61994530e4655822a9d673176511d62c684d30b461d547d384f900164fac3ec819d033e19c423a857489f31cd49938ea888bb015c58a8057003a281c056974526b903b68208a0e813702b4ae74097803a015c04b84f9013603b4196c4ef02761252076c09b0afe1174503409b865a1e8c4ee87c70b4606ec58784d30a76164439684ef27863bec4a0800f02f604bc9d981a5075a03b43ac852707ea026c77c88c0865b2efc196886515b50cb61c3879302ee28cc4f1886918ee217cb67832c89f3025c2a9857f07223fac27c8fb28aa7007404b8a09163a0e1c2c5910488730e3421c83ba813f599404f95631176) (ReplayFast.packedGroup 6 0xd4404d8b01029a284224ac09b1512125459244f993ee125450844398c623c5a199c0f303621a8c243809b0b961254580814d964a12b421c410195965624592409b813e1e8c29b858d223238bc874958f0b6a121c04d84f9068219e439d95f721760534a3985fb18ce102c2b9974d053e0404ae78a04820304ec0c1881d101205b429b84d30b3a040407f8063019248f419981ac8cf3015c27c8351013e38bc04d91f12b1e43a4b0b89fd1b922b1227cc09f1c5e026c8f890e91266163429b809f223238bcac785b5013647c424388591602388c586409b8a6e163404f85b5090e563c71790e900ae13e41a595a915ae27fc39d809a89f314dc2c6809f0b6a2fe471790e922324194269859d003a13e43cc93e123fa1c9c39d967f28a60d9497391552ac20dfc0ce81a1223615d433c893913fe27f41568db11de60a1c7674939890e103227cce2f21d213e4499c859142113e604f85370b1a16d45fc91190f4613e439d95f721760534a3993f3236a102c7b2939489f3163471790e92232247c00e836509f1247e29b858d221602fc77d89de92231b4c7f349078b0e49322f3cf7500ad0f4e2f383d29203044c7ef48a78a363d72439c20d2cf5219624793de90b3302402b4857a202015a0e8c02703a1086602c8218909756ac02b482d89663a9a411c8db00ad00763b2801c8fdf1aec35b86bf06de177a3e5c6bf2b4e50ca3e2d2c50d6e1aecb37836f20991e3639696e68ec71d5c93a4719a8f25c0238ac3a92d351b6e29889a28d535b0c02b46558a8a1ef2327c0631cf1140e1cf85028c9712249b1409f813e4aaa2e5ca8908722a02049c0932a25027e04f8553a25a015a04fceb116563ac404f921b090e389ca5485531616388c57f4553813e3ac490d84c3141d138e44b8334892b0e4c02b83512ed23dd4982813b10da13ec80388b7215910e602b858d0a6e55c2204c6310a6a102204fc09f02ee138a04fc09f087206bc32a8a0e8873015c0d88eb1151a05d4ace8385154a0ecca9f409f9646282c0d785531511015e02b801d013e0522206c0ad0b121b6c1da409f881a1c54354809f0872563c24a85cb0e3110e621c840d813e1c543548383081a192c00e864e881b1e643d195f7221e04ec1bb840c8c9f3d9c1b28f0d06f209bc27cc0ad1af910e63548715013e13e432787632bee04ec21c87188ec71c5404f858d0a6e192c00e8f670e0513e6325801d09f230c2354c01d0d51138606984e08e2b1c5400e8a0d0ef2027a38ac715003a1d8c9ba96468ec7192c00e8ade8e2b007454542f185e21c5232cce3d0cb11c6600e8b288e2b0bcc8034703815a129c2c483bf0db721ac438904b24fe4a5c0c1464b803a015c32581488aa70e142a9464b803a192c354c6a9164d13863598391123a138488688690a0a1544aa846a99d2659cc04f46558706162c4ac83bb0aaa21ac8259071030e57b4a65464b803a015c0a4809f0caa38bc3258537013e00742c78b2916422a2c82487990ec205d40d885b503324e8a32ac64b003a47c4594464b8c96007432a92fb1515195604f8e2f0c9f0074590464b8c96027c29b809f0b1e007450681af0b71192e2e5801d164224744f1886b209615548d245cb813e0074ac791d3161237245064543819e410a271c0ad0b120e0cadf4495803a2fa41c8849502ea033c4e78654892b007442544758d6611aa1efc59f0ec6523a1d9c589067302d4adf4335887a215a04fc09f003a2c6c594857f25620e1c3c98495066a2b341638f7d10c6447c85c89150f950cd62bf801d070e125409d805702920cd42c8873b218214a47d94335803a015c593964b0d510c7e519934b2dad05063b092150d761adc3cc93e1048a47cc84b913f24f657ea04fc335063e027c8f8816d07521d8400e8b2707060eccb6882ab06720d040a043bdadaa1bcc73a431f8706027c2bf859500ae00740a4817714663eccadf886b10e213d4298904b21722b7c57e80870b5a0c7c09d8fe1077a1e4436d43bd803a2c9a1d9c7910afe218c42f90b9103e240c3c64335813e15fc00e882315150c7e00e84e282e30ddc7b89140813f007458d40978eaa117439a8723063d007602b801d012e05c404f431f8eaa002cab041718a7e38bc8a9831f02e21d6419a87810e0a0ecc5424335866a2a120b8c31f1c5e454c54287c702e10c7e7178b170a7e38bc8d1855f07be1d641de94a925861f6c18f837f02ea0d0485e8b0287bf38bc58b853f2682468a1dece2f15090ece82f8b14866b0d04b788b1482e305c456c4193a00e5224021853f2436488c3be409f813e025c00e813da5560ecc90d409f812e007402b813d013e416ca4c87590b1e06c45db84b9150a2c440c98b1707262bdc58183e523224a8444d8509105a4bf20c9c1750f322bdc4998b02827b015c00e8097013e2a140ba813d0326438c63e419392222c5a09eca850b1204f4ad98b14827b1c14a4d835b02a64fac1bd831b1bfa2b1c1678efc813f015c09e809e82e3554c58a413dac922b62076c7550a7e50248b5409f803a015c5424097803a025c04f80ed0a76164439684ef281643ac8b183c7008604f43ac91bf08ba47dc9709434827b06d4b1d899a81db025c04f801d00ae2a14587857f077a59bc1b78718813f025c00e8057013e04f40c9817101d90cb67d183de82e30cb40b884ee865b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x414d8b1880d301a4043c9e900ad01d602b88db118a445c45d9071209622e442f83b906962b848c1819080d3000402b8a0909f22b6a000c07500d24bec000406980ae0004368809b003a01d4199858f071205242c281750f46035420596492d4a01a43538087226e0dfc19c4087831e2b541c2863107563d0a034c3330b1e0e24b5280010f46035420580570136007403a81490b0a14bc0798175031e3e5c4bb897b16020eec20690b12b7e21ac43685070a1205740b080b1014a412c45b88810fca021c3f980690811035604d83330b1e0e2406a837701ae59acb52870525d6015c199858f0002026c1c496a506ee138c79382972381035e02b800100ea0e24ace8297154d035602b800100ea0e240b8959d052e2a4a000c5530bb2026c00e805700ea0ccc2c78389029216140ba87a3028a102cb2483b3164a259c4b28add070a5a9479f8afb0d4e08ec18f9495216256fc77487970f2a035c06a815d016218b43178000876701d4b2483330f46102c2c7838902ea063c8d185130bce5cec3318f970765198e898858f0f32396ca5492150d761adc3628951029a25321d9c07502ea0eca2f3ca3515c505162ec809b003a0ccc2c7838902920ddc14d8b252cd65a94975814515f5176603a8333071205d40b8858f2d4a2b445658ac32952053456245cb879e2b521c4c389215e01d224ac4b7122d0e2603a818f06660e242e583850f32015c24a81750b1e05c42ec94d70d4a179c331837706ad198e7df83bb2b0a21bcb068a3a8bcf125436882a48bb301d4b2485cb13fd125619985cb07121e6424a94d7141601d40c783330dde245a24ac07500ae125485f8adc892b01d40c78333122e121c04d8a070b1e1e8c89894a92b2e1d2c24a96c5081605d42ec9039148517662c281752b0602d421e8817103a3ef44458f6b08b20f3c520449580ae026c503852f099e01d42cd8171146e28ec51e8f6b02c64e4a206c355177101d62a98074871f3d249678d9280eb1034199858f092a5a9400e85e70d4e01d43d18171071e29ec3318f3306ee102c08d80b51b291036547807580ae179c199858f092a4fe4a53840d0f3240040d788950d4a16ec24386792bea412428a9093088e143c0d1807506fe0074353809b12b614bc71a8e6b1b4a18c413f8e250c421b2433487bb0e0a176456a4679813600744ad85850666163c02b8afb160e0f941e7954525823fc2206d4a70666163c9fc840d00ad179e24a83330b1e130c8e992810a26179c3cc8e5b242a565c35d86b70cf25cec49686c5ab2646c43dd467982e229ea2f3c4950666474c54744958712172c24a833323e227da24ac5cb00ae026c00e81490666125429787990b1e27fc1c185d90e0a59ac88a87ba892b172c04d801d0292161402b852f066605c4a5491310f32163c3d189fd14062814b62840b079e1224ba6823b1f1a4bd4447870510861eec33d8256871f198c73543898b962842199c057225a0ccc2e58389092a05d42c28057071e25cc4b785e7164628ccace95d321625254435886d1616141c284815d02c2032406a904b116e220404381430fc61fc403484091f162bfa204c52f0c62498c20445e7892a0e240ba8b2b2952574c5854495892a179c33c838911da2a322f3c67907122a341c486c515c20e24591805706961d3c0d794a707120ccc2c2852f161605dc1c086a90bce21a45528d8b1d02224431880a315fe12fc03d9615024d1b160d7838915c2015c00e834b2b5919e61c485cb141d179e3a786331b1517661a58fb12ab5172e199858507064412158c2b1032d13e61a585d9077d0e261c4833289c70d5447e876a892b0ccc59583898b0a015c3878dd48667026c00e814882e3015c04d801d1bee05220a6c9d501b2138c414410190b62b7204fc8c102e1026e04f809b2bee04ec2c496c6813716340a68bb70b1a05349fc81010136027c29b805713fa2b2c38185532b5247c4b0b4101829a16345db81010b1a05349fc85370666015c1a8870312650cce02b81010b1a05349fc8351013e14dc00e91f106ca1c0c4ff8861055a04ecb408ef6820316340a693f900ae0d4404d809f14161624056810123e205dc56e83891d01053604d809f0a6e163402b814d06662b2c561849f0cf241242da81b109721b12199c14d06661f1c24a945700ad0cce0a680570136027c29b858d003a0ccc27c87990d4e319c8fe87050b9655ec54045cb8a6e163404f85b5090e015c1a8801d0c621dc478b886d06ca57a42f344f980ae0ccc0a683510a6e16345478b01093e1dc443691268667053419980570136027c29b858d15122c9457d81750f3216d424384b9160e0f9442d958b15b90cce02b8351013e14dc0d89049066613e20a6c09b00ae05345658ac30b96529c362d23f1589172e02b809b029a2b2c5618631093e027c2c6801d123e27f405685cb0cf35d5c56845cb8d4e36520a6c09b00ae0534a5381af0d46121c2e586790d8a2bd42c4817709351b160d786a3090e5d5a33cc0570e9a529c57d8b0707ca1b1435997308b97027c29b81af2092529c02b809b081b2c04592923f16190536a29809b013e419429b858d09a605343cc90490b6a319c26491fd0e4e4c043ec87dd0a42446c0ce81a111fd0536206805728ae0532206c14d013614dc2c68a0b15f61284505805706a20e44206414d80ae) (ReplayFast.packedGroup 6 0x3cd434088231725200e50c80d316e10a261c1839516bd07ce72b81f303423c7c1c18a6483e707cc6eb82891e3e154e1c18552851329941bf83bb10d2421c8de8a7483e736f472b82a7054a200c1d68f1f051e0a0c1448f371dbe3b14a48902903e654ea401ca6507063c7c40189f490575a44799480386fe0eec43590710cc6200c411c58f2a01200ea518a728cc7198c33bc25f0edd02c679380b11b0d18b629e965a8bb31b2c79b84e58d5a18b21e8c6772ced036e40180da86af08041198231044a08747998d3b1d423b142f49417277249520a6c4e514b61f4c1ab814d0bb2130ca4c8e2f295229940bc8a6914d60f44539414d8bb238bc67894a914ca29c40bc8a6914d610f40a685812b92299c8988a72903313dc53847f194022b940338a968fd312dc79747e58fca033c06c8a468fcb289c0698bcc8f2f3eec04d476f850e3b7a3b6c0cf01b22872272c4e50fa6163c5db8a650eda24dc3b781932a5e3c9c2ec8795966a0f3c59c476f94e229bc53a8a671fde127c5348f2f09720d5a3b6c58f176e23e42c786a71e6629bc388d5d714e11c0e59e8b3f0c622cd2354c1531e0a37f2331c37f077653ac3314679a42236f2331c67b0dbe48441398dbd01ee361a317c2871b7918b65d486af172917ce2c787a328c6102a2f3c24d1b0d17661d88f1f070a154e1ce8b7c81a328640688b708a9b02bc6c344f999f62cda272c4e514ca2cf4b3c8b4089cb2994a798a7289c729442648f2e89371a045eb444d87623c7a206c6ad144510263568a74876752447f243899e1a3a84b72820f285634ea19ccae90e1e2bba199c001015a289a18fc24b05490c2690d812525550ac61d3945f09fd07361e78c128317092c1bc414582be05140c58141039a163c0ba818f00022b040c98bb715d23c142268ae48127134c04941cd859205d40c7800115822bbc3a68309140244f457485371c5e2bb41cf914b28f620ac27d88f318060734314863315ca2a5c25f807b20ea16241588ae686131d340ba818f000203cc0d8913d15d238bc576839f11ee51ec4158ae711e6429c0e68ae4831705140008ac1059205d42cd818f00022bc42c5878b06122ba478284cf0e362384481890d115a207c452818b08961392184c0010b1a4aac90d8e2f176e06c425c8aed15ca434c57342c980022bca0c9c7590e5a064a158c48d09350aae0cd8f86852b1ab43598c4484af1cb40a94255873a4dea11fc12f2785073eb3f93c482e351844da415d8d66123c06994b0828b05140af817100022b045798a7f274e28040a0816d0a9a05dc574885d102e421c000815d237a2bb20b8c00114fe00045778ac115e61d340bb9143122a412c31f917115d214dc0b88bf8839b14d487d863105921da20b8c001035e4694500416180022ab20a2c141028a057e0008aea828b0004560800115e22bcc53f81770b160e740a28aef02be2bb48de89152096447c83896d10fd240f20afc16d0002152c500815d8eb214fc0008dc915ce12dc92c921b0ab62ba478291ef12622b920a2c711025505060008ac115a64184579412b8b16448204fd15f0a72567c04f40d782de53fa06ac16d07521d8415840a5a73622ba04dc3671e19021e3a7834b0edd01a6284971680af041c6de401d8f2e08fc1b94001810e000402b801d036a01a427b8a8680eb1e2cab2401d80ae00743a6970d00ea000402b91c91569007600e8001010e035a00ec0a5003a015c00080872c1e2b6c1c0823b076e21ac41f80b50d0a095a00ec087014a000458f8b19000208ec0bb8adb0702015c3a7960f12ba2584034801d076e21a4435886d10aa217c825883f109e22dcb69836d01362c741558ac9016a4b2c12b8255027619ec0e691a11f1e1db438295410611029603a8abd01aa47c4186807500022ad441188bb20e2412c45c885f00ae029455d40d580ea000455a8857155501a62a980690256050441188c5222e03541dd8501070a27da06ac141104622e47de812b00ea03544fd414182560004b7540698aa6021c03440d580ea3e0453c4069825601a40008075163e2c6455a8a870ec205d406a9217160a485406c83850d4a0a52095c069000206ec06b857f104622ec825812b29b62842095c001037601d4a6d95a31579035e4238b1e80eb154c03a409b82be015a03ac08700ae00040bb8075036a2a1c27b9151141101d603a80d723e2021c03a805701360004b078adb0002015c3a786a910da22dc87d886b109e412c434885f10aa0e044ae89610496057c2f98ac9153e0ddc0eb812b052e06ea095ce411c2208c410e8d131c3a01340e740758136000406a8075150e4b5454640758002035c423809b00ea015c0008b1d2d322b6a06bc001010e2c7a04dc09b01aa035c40c8799000200744af8963163204ac0a094d702921aec35b884b1592564ca39412b8002595a06bc0011155035602b8001031e06d40958175163a208c45c84f71f7a4bb4507409b810e026a058c4551e69026e04d8001163e2c64543800123e22b6c3cc895d12c2015c00e86a910d221ac436885510be412c42788b702be2b241bb9473221e1c147c7955a8137015c04d830d0162035446d88b91176217c825907101ae029454640d78002211a06ac001108e2a1a058c09b061a000402b8b2b163e460c9c540a5a306532204dc09b00eb0e0c03a409b80d2)) (q (ReplayFast.packedGroup 6 0x5aac602802f07a60b0c38b936d1e1a37f431e8f63063a1844762448b804a1bcc0a685a511fe1332215c0272712074220dc11f04e6030a203cfcf0787114479342198c060714a3a86a083cb122c5a741bd813220b41244025804a3cbc4a68d8708a63cd2031c10f1cad00964a68d871e6a00940318ea12826255a031c14d004a25346c38f3511ee16942158f330246121c47c86d10dde3cdc03182010109018e307866504a606f42f18063292e4eec22a882f107214c479387ed10ce16bc01c923111aa18e445e8f3911021c1c20383c30b85009647f88af129a361c69d80231e6a131c1fd80251b7a03d449184551e4e107479981e5040208547e48fd91e1a092c12c82f505be213c76f8dfd1dfa1fec096808c83cb178c07a80232cfa28543f982170ffa3b144278685275d00964578d3b029a16944808f3712ba3ccc0128215041a3c3476282191f9a23ca012c14d0b4a240479b895d1e66183c79a85e3098e0fec4578d3b129a361c2df88cd11a220ec3fb84551e4e1824022841b049607940f08217044a3b14786804d284e00941878dfd05d23bf220dc4c71e6a25346c3895d1e6605342d289011e6e1154793841b0da622bc24c8b511696096410b96fe89333ccc79a85e307f616fc46788c711aa4d6c24c8a91042e395c762921110ad12660a68299168628545a390df0931131e4a68d871e6a05342d284c7099925764a68d871e6a053437a893f083a255a457c94d1b0e3cd40a688af098e23fc49f48af929a361c79a88af12af1154793494d9e6a05344a6811f020e045c7978dbd12ba098c1358edf04fe3b1410b8fc912ad257675084210496093c76f8095018a00fc4abc44f1e4d25360a688a78b4a5caa401c46110051b9e37392ac8edf1dbc79b4327864e149a215c6f5085623e22e0c4a512990ace7508d3b19de33cc10094b5040a083c37a8ec51e1a132c266861b0566229c1f789570a4d16fe369942288433a8469d8cef19e6121c2278f27007e16fc10094b5040a083c2e0842108223b1478694bd0c36229c7f68957864e547a2dfc4871a76009c4a9883710721fdc43384a512ae17142fd86051e663ce420186d710e616fc0358ec51e1a01241ab81fa92af00fc69d929f07c20fec29c806b0092012c0268dbd1d8a403483a9138816f129405b47f59d42361c69d80230c020f1c1fd89510fea03ec7978473083a17a479949519d4234ec125824d0fce3b7c79b866f1f6a519c80f8dbd0da23ccca5a85e90c1e59f49d6863a8feb361c3f48ea1004602dc3ff88330fea074479989511b7a40348e68ec492a31bc4a338edf1d42361cb3e8287040208141078f371d8a3c347ee86150fce071c81290f5201d22be75082531a76008c1fd814d0b4a114c797841d1e6652d40e888371002213c6de89011e6e1b4c9dd488f8c0609b4a41433199de33cc1408ec5050a087c46c943f1e3e0cc4815484b920250ac425477588a23cba239c14d0b4a11cc79981d1106e20044278dbd12023ed472b8f371dbe484445744738de61fa40a685a519de33cc2fb94671dbe11cc05b87ff1066505c1008205041e3b1478690110c36229c3ba841488e703cc07a84cb1b7a11cc806888e821b0434040494d8946294a47cc1230999131e368814d0b4a114c79786f50dde3cdc4a68461098e0a6c14e84551e4e3f3c47c494d8cca3ccc30785e31a76053422a8f271f9e3a84a5a825312a620bc41c857b116a219c35a93510c711fa604580890fd23b7a4a0c8ff1e5d24fe2d284cd1273114c79749378c024a7a499c40307fe3ccc2e08f26925b048472b491f88a6114479a974f1e4d23fe0928e5691fb23dc2288f3524da3c9a47ccea104a652e247bc45308aa3cbc20f8f2691e73b7c457c2851e3d22b613694b49157054cb49488fadfa3cda430c2071e65217676f8227043e09ec76293d510b309fc6de485785163c7a427c08901ea02da425c6251b79210e1af8784907f30a40f48bee90070fec26347e99f6a36f23cbc4731f410fe69088e5683e731341e78c36829b05340f98a6d0cc60fe22f9c23b14bd0fe672b83f903423c7c2a9828929524004ba5855f0dde1bb488c8f2f1e6659d469d8403143617662478b7e87f336f41fc8dd70aa6210c2ec83bb10d641c440182990be6212c0618d87107e1fa43cb4803853e02144fa8d3b01a603d407c8d871e5e09ac25b86f5296a2d1a2ecc5d92b1e200a421c5531b7a44c47c58803077621a48438843143a288451187912821210e0698a6887f336f472b82891e3e067c1d694a910060eec435907110860fe414c80c31b0e17cc425879781a602bc5a743f9a95233bc67987970a7e1d5484685271d8a09fc1468edf1e6e1b3435d800d07f1210e1448f1f075a52a4401836f0a7a44c488c84bd0abe3cbc42182990186361c07b884b94424e1c50b484399de33cc3cb951f0eaa422c96193211d8a0d8435b86bb04fe428c0e48ede8bb32dcc50c8b6f0bb212841e782991e5e3c9c5a186f5209e3f3ca5a483f81ee03e46c392651a7507ce0a68a6d03e6198e0d78e568bb3030c2a68aac83e707cc53744e3851a3cda0f9ce5719de33cc15281f309c6176429e866302da4004ba5959f2611198e1448f1f0cc606846de466385123c7c40183bb10d621bc83888e70cc62874a51848d0d5e288436f858f0f3246aa331c66301a6) (q (ReplayFast.packedGroup 6 0x3cd401680c1022e089c0198fa51d423b7c127885d1559030676280c104d600f468a82a281833ccc7628ea10472030436986d71e6e3cbc131835792020fe2060c0c106ae3b7c131825d1e6e0a346de810705490d5e0128001049e09fc55683571b7a0a5c9eb969081830a7414c80c2809b3b1401280011e6a00b41008229046a3a8469d804d0182361c1299497155a20dc14c829704f61fdc14783011b7a21cc79786831e6e0a2c78f81118222395a439c0fb22c212a45244301a92e20dc3fb84530f2e3cba147c0ad0409030676280c10da20a8c083828f1dbe0974152428f9d8a0a3c151c3011b79030601688731b7a041c06088a7111903060838229004a000479a82990dea2ab4060949d007e0a8a439cec506030c042714797acfa0fec26646df92a64ee443946a184d64cd2341c6150f2d0a8e350844f0dbd081650f8001149504365278067187900b60868ec51b0e081445788d511b23cd40168ea1004a00045f882a304b23b7c13f8dbd022624e2151caad05461a0c5fa402d804a00040169497106e1fdc5f88bef11d634ec091893891d703cc026806b09522502457c205021a361c7628f3511aa22bc153802500022fc45f784551e4e3f2412c8edf04fe36f425181131e5d22be46a8205004a00040868d871d8a3cd47509497106e1fdc46c80f317e623ac4578473809a11ca475c02500020fecaee8ca891b30a9c46ac025000204346c3972b0536233e05a8aac919b0a6cb9548c9925a0a9a102cec5119a2324102820d1d423ccc2fe8e57054e043c6de828d1e6e0cc42c948cd9d8a23241068f330dda3cdc1468dbd271a395a464cd3b125a5caa457c92d1a7521e67ec873b257921667828ac08fff000453742a38f7a1cbc72a410d8ffe21641318ec51e6e043412e82a290b321e47628edf020e2162446cc5700022e8243cc7ff054d215e1028d3a8fff1ffc1318ec51e6e215c086c1070219215e12e80c28fff1ffc135803d1a2a212e1fc8ec48fff5bfc37686ef1e6a3b1476f8ea11e663cbc1278207089e2a4413f8f2705364f5c6de47fd80ba40523fdc54101091fa690597248e2f1c5c3f48f0704063a6236fc6df1e491fe63fc8f23080634ca3fcc3fd07fe34da3fac11701091fb63f68e85058e37623f6c2c505a2379a3f4c7e90e2d1a863508f2a86a70d4c5518aee8fd3082c1038e8a83a71fa40e947dda4421f723f4c7e9040e083468e47e99d3234dc1028ec08eeb134c84d449989321684a8887df0a26547a3b7d4bb09665a7a38bcec11cee084475c46df9d2a093c76b46a19db2093c74b466b89725c3a32dc00d000a020a31ec723206118e62e886150c3a210cb8242438496090a317cab70f09183e3ac835b211517d62d1973e8be348ec0d645c19e7e23222a6c6150bfa197a265c16f0675131e3be875906c1126628c856d0fb1122e8fc807c88e7008c035441da57a107490d4423834206e220bcceb19ca1374653440787f60f721fcc5931b790f0e1418f1e8663096433a93648603098c76f885904c63b7c147ce57242209f478f42638cea091a10dc10b054d08661fc8f1e83cb4034317414d851e3c7a086c28d1b7902de01b8055043601f2017c05102190096012802f111e009401782191b0e3a841318f2f060202dc0a6824d1dbe3ed46de80f708a23c9c30087e71e6e3e24231892d1439053605b82631e5e0c04012802f0432361c0a681e508a20fbc25288fd09463c9c50b83d516a2042c3f388f0816f098c79783011d42009401782191b0e00b43f4814d19de33cc125825f016e3b7c3ff883308a23c9c694803908463ccc2f494150402081c762942b1e6e0a1c6de810b11b235848154301804a00bc10c891f1b0d098e7508025005e08646c3814d0b4a121c379812311f2132c20b82630d3e0c0450f8a17049a3b7c7da94670bfe457c5039325117e239c7fe86a52c850c06012802f0432361c0578263005e05342d280250de623e421484170246132c243867b16a20c0435286df111a23aa180c69f1e6e0c04242968d0aba15bc063869c86033ed41988ede84c700bc0a685a5004a1bcc47c842904be3b7c4258f37066218ba10cc273060100be012802f0c0609b43f38f3704c6361c1e18f2f28f2101c3ba8f27257a3f2429c8229042e10dc76283f1050208643378ede87870094017860304da1bcca81869d0cd6103447f83c2881b4af4887921e87870094379802f0c0609b43f3814d0b4a122ca81914507863cdc9578513242a11cc24c840d143d1266012802f04c61532239c02f004a180c13687e71e6e2d443568b5287871e8c1148fe317f6196c0f08fc907f60b0c3b2872f00823c9c79c85f11bf9098e301826d0fce098c01e82791dbe345410b93ab1b7900be012814d005e3cbc2398d87098e3ccc24c87f50785131e69d802f1e5e11cc6c380fb004a1fa4750840308a210ac793860112a1126637885f71abe519c2e08ec51dbe0a0479b90b7052e3fa2239c02f004a09cc06181071b7a11cc24c8433007e180406287e7012a1dba24ccdbd1e5e00940a686f1216e3cdc7c4846309462e3a239c02504e6030c0178f2f1a76053449984a3170a1bc414e94b5168900be69d8ea1004e0094379841b1b0e122c1fd87f51e4e17d4239824b049a25442a28edf0bfe17dc7da8f391e6652d46de967d0fe61fe4418887910ce) (ReplayFast.packedGroup 6 0x284a312cbcb00022cd2311d61b1ecd112e2c58aef12b60ce426795a108964bca30dca7f0bd313dc57745e78e0a442447045c1a1ba2b4a281cb2f068e2cc2271cc5118760bb4623448b880a0f9457344298b8e484a14ac29518e90e7e3408af087330e7c1cc4421873e29fa1fcd071018d0fd660e874302a637ca06bd4f901ad0e661cc8bc287a70004aba8a6687970004531969914e10f0e3558a68864f00043ff8a2514e90bb6357901285cb41c428142c1a47e2e4a159c631055a3bc2154c001225a29d2142c00114e50a0e0008a5a84f3230c9344239a0c6031a10cc33b05ca08e20e8c14916e5031e2c1955480d700044fa4063949a128461d402d8806512c0e84025804a01ac03182a6804b01ac1508d3b004a3cbc10c8f33080636f4063804b00d600b4125826d1d4252d40e8944904f1086603582a1005a17dc6de8cf319de097c76f805d0c49009669d8dbd018e01ac0128001005a086447f82a9115a28b210ccd3b005a36f4063806b04323cdc47f8677055108660358025000200b416082a9145a09b4159406b80d603ccb9540c787a600b2035c025000200b40358fb51dbe031c10b8ea10506292c52484a31e5e432c79b82850431031e76280c71e5e01ac012800100c6292c2518a48850700940008297020e179c55640c7805a01ac7da8edf12020a0479b406b9a7600940008dbd07863b141108f3300d63cdc0638f2f0daa100c2318c391f123112063c06b07863b141108f33042e3a842f48dbd005a0f2c76f825f11fe031a035c3c31d8a088479982171d4217a469d8027043a3c346de804b040200b419383f51dbe0f2c797840300d61fcc41896ab180a0a0c16882c51e723c7c6fe8efd06520bb21fac25f0b810f2e01680250836361c1008d3b00020f2c12695de87a703e407a8f2f0836361a063c0c700590f2e016841b1b0e0934a0a88370fee1e5a13cc02d22c201ac6c3802704f23a821e4c4e31b79031e063869e878736f4016937f0b25093e3fc824e864f19a480c4325864a0c9a1c4c1772525030e7b880c286d7262c52c42658cde099430193648297052c7f043579b5a09346d3402980520f4a180c5110a4250220fbc1f713210b063348615277a3fa2151cc5f00022e92147c1032d3d09f609a82b8849f3ca469a84011e41087e04295190a8200e421741e3806e078a0fbc001138107c60b3969c83cb0f241e58974837f003499d404d806e01320a6c47d0fae0fd498a40c7a9ea05342ae856f018d056e3908654829b1a7433694f4818317fcb594057806a122a027c69702b500b6016804f1f9a3a8402b8f35009e05341318d8704a600b410f8d3b0402009400080c1155a0a5c9da83011b79053601682211e663cd479b86d30402013c01280010182315c0a68d8704a64eec55683fb052e24fa0a6cf370da60094000825d01863f14083811f1b7a3cbc2408463188903060128001053a0a64061805f1559015e016804f24e2015a02fc2531b0d015e79b802d009e3a8401280011e6a015c02f86d30d5a3ccc5fb9437289e0034b28405f9e6a00940008bf100be1bdc0608aad04ba0a6c6c38111815a28b2060c24b04a60a7c08f8d8680bf3cdc0128001201a50dc37a8dbd00be3cbc241846317d9015e0168ea1009e015c7868f37004a000479a8cf319de0304a5a943d2876409c3118325048e38b46c38253155a232437b829b08520212060d00d044605346de404f8222013c3688f3519e633bc016821701823ccc36b8f2f042e23fc15341119d42044476f8f35049e00940008aad052e5caa088cedf1e6a3a84127804f0da20094000802d155a09ec0df8bef02223cdca1582a7023e108479741bf9dbe00b40f28f37283a0e240df8dbc83cb3b7c79a804f005a044636981e51e6503062fe805d8182513a02bc20f0422015a027c02d009e085c0278f351dbe00940008ea1049e2ab414c8297114e315a02bcf33287234ea027c0571dbe00b40888621285650740fd81f91b7a017c02e804f1e1a06fe81283c2809f34ec012800119e633bc0f88bf1009e06fa0f8cd3b004a000437686ef1e663cbc10a80f9080628b45f5829b231104460888ede837f085479941119e6e395c14282870cf23c7a02bcf351dbe0094000802d1d42093c556827b00ae18840fd81f903ee0e2481281be80af00940008edf1e6a3a841278aad04f600b479b81111e1a07c4153828700ad0446012800102222fc4153820f022e34ea0fbcaad17e20a6cb3141f1804a000476f8f351d42093c556827b0536598c0fb8321037f0c741b54111804a0004016829b2cc650dc7998211114e2fba060c61b286e017c3fe404f8bfa4052026d41b0c5d00b679a804d1e66178c7628611037e0094000802d040203046c38111044e08c47508f0d04a6525c556882f106a20e414c829704f620ec477828f0da61b5c79b8f2f261636f402781f1061a0c3c77e86cd002a0ae416082c30df21bf479c877f23da270c33e871c822303046c38ec5009a3ccc79a802d1a760a8c08886d30dae3cdc79783571e663cd436b8f2f0da2096447f82a4822334ec012800102223b7c12c88ce822300940008251155a09fc14c82971b7a081413e80fb1e3e044479742a38182361c0268f33004a000479a802d04023a841298aad05320a5c13d83011b7a4ed479b86d3051d030602680250002)))) (q (q (ReplayFast.packedGroup 6 0x63607894db08ae06341e582a2831b06341be4457a9b628845d58b6b174e0e041a5874f076e21a44368891116e43ec5c4862d1c762e4a19bc389255603c4a5492a9066e2ce45a08b3f166e2cd43ca85810a5e1c3c21e848920da192c44f9545113a228c31486a51122220c445833525d2115c07a867b1426130c37b467f94e229cc5358a692cda299a19bca6501e2536c9558a71066e29ca2ccc7990b1e468c28992152b2e1aec35b973b0d890e2607f81af14b503fe07883890b1e1e641bb80ff08831c74962872f216e1eea07fc3890362299407887a306ee102c07f82a487c71e642c7859d09a614dc8d08c67255a1a74459819d1fad03fe8f894a922620a244fa85d901fd0ebe29b873b115903fe5388a6314d20d2c06983b5101603fa1c4ca65071203c438e8a73075e1d541f1855f0fb64b0c1bf86a50c520eec43788e712aa29ba1f1c6290a7e16d424383d3a57229ba1d7c0f10e3a14fca54836f12520bca1c4c38914c90e6644892c8871329cc1be81b114e20636078818d0abe1634800833794d60cdc531418d81e20e2453783cb07a656140c6438993ea03c4a549119071229a42ec8a6714c610f41f296c32a1221a21c4c67d01e10bce8ea905105e60b74863432793a62212178c68125ed0b963c8971c825729bc5348a67239e404a08eca5d00ce299a078c2e500022bcc17285a5028a04ac078949920b60f8c08e8389064e0b9400090e706ee0bc41d78399155a216405a8d89288a05d4ac188171f7a461c56943e3864e04acb6480f087130c9c078858f176d0c9e09580f105ca16941938145274e00041bb82f1155a280405a858900020e241d28ae887c320f461243a580022bb457286852b464a4422d4389a74e162400096f707c10c9e172812b01e21b5c2c7958522624e9ca4c848700020ddc1788aad0b120c9c6278a0718821a1421e8388864f166400084cf064e291c21e81770f264cdcb114327899e16640008ae7087a05dc3c993372b4503c6172800115e60b942d280f10289087e0008ae881e3110417280010256087c0788af114fe2b4c8778aec81e3000429f91a31c5e157433f84c3064e2bc453f8ad315ca2ba43c58175230e14b426783a5104a03c4352944707c611f4573467f800229fc56988af1401087e10f844105ca00045788ad327a22bb210fc44105ca1624000812b0a7e152c178821f15ca251c4a58ae914020f3c29680ad09420f84329929b06be1c14399878525ea2b9c25b876287c32b9450084a115d214b41e78085152e019c8eb8ae7096e34149678d40843f04ac178854b0a7e12f4994865106be0bcc93091630a4210bc21b803924da087c1f086f71f161b3a220c12b0eb214fc1ad87810e0a0b942c48001088219fc5788aed14fe210481e467f8eb214fc1ad878105ce1c143c28629109a00042ce91a30c1e5d8c2ad855d128e252c53f8ae915ca507c0ba946b113e22745738fbd0d7253ec7b9444182561d6429f835b0f020b9c172800108822bc42f38aec88831d641ad816d0a7e1e142ce97631ee6156c37a85b485cb29d4532812b05ca19fc9d384408a9f29841a18a62888314fc2c791a30e250b9653a82e514c90c9eb2293290ca20d7c930852102424e72172c2e508820c9c2a742e582560dec22082e514e6296cb028a6285cb14fc8d185770eb20d6c3c0870514e6296c172903c8e2729bc97d8a5a8a9f2e9c97d8b40888304ac29f867f0b3a529cb5381af0a9616e42ad856108821d640b6837b034a149c1ad80e10a9d1106a53871317262e245d3844116d51c4ea53871290b3566c95e897f1acd19fe53a867f14c91c2609d84ef1e0919fe33f8a6f08125d6a33fca7513ea2994095867f293212dc38440ff815e03fa33fca750cfe216453948cf8eb20eb242cca65144a29ba389ca69120e29ba33fc9f514ca29d40958713263e29cc2c381b1096e486c535891d2c9621ac53190710cfe40f438d8a608e271c2453a45d989421762384c4e114d10bc6178868d8e6a5d4a33fc60f06fa14fc2ce8759277e05b4426976306b642143c08785261e530439282e70d1a0ceca1b8e2d2cc610fe67f8c9b08aa33e2154c6f50efd04ae154800102562bba210c4db00022162098c687136104ae154800115e61694154814502560ddc3d18130825704ac16482a8826324f4205412b82620aa421f812b06120522095c78b0b121c3caaa812b121a2294000906d15ca5a9c210443f85520fa60008af082630aa4000813114010f9e1f28ff0855329c41548a64828718c429a80ad0b120f3c498918d28d6116c22c8143027e0f9c1f487130e1219fc21f48c9815a205c44281832ada5c7a457c175279504c609888af15dd230e18888852e3d22be0988af314ca05dc3a6934282630aa433b400789a6163c2ce8ed5200e1eec003868f026122b663391fc914f0004b04450b87ca14d42cd81630e9e142c7dc4873aaf62d6242eca71107700045774831ab562b023fec28316651fe65d5800118c51fce5c9800118911f5e6308001174d1e5e5eb800116811c763aa853f1d520bcc3c246f985e240d236bc5a50289179e3ac835b0bce1e0236ac74d13a10636ba58dd7031a0352341c6290ded19f6ba58dd701aa0a64a0e4679800229d233bc00114e119be3188b608cd312342c5879102ee494a32acbcf00022ce2317ca270002) (ReplayFast.packedGroup 6 0x1cb3f8ac1140259c456942a581a2070c1528175227a0bb2152c0f101a2070c000818b155a1d9453f84db02a61084005800120020d9431183f50b1e44c434a87bb25d637bc1e78ae48387062c07894a901a200045568377054a1c7437c81c30c5219444e289bb137a26fc1f283cf091214b40bb8791288e21fc20242a581a2000457780f12952034400082a503a2389c71790e915ce2b94500839911910a96068800103162ab41bb858901e252a426784db0a5e2bc457383390b2e10f43c882e5102e227448184df0f5a11549ae418b854a062a176c00115810a96068824b01e20004152837d22624a1457742a5849603c406880010eca0df43cc9131075e074412580d106fa03c4152818f08ad0a9605a8589000244c4a548a7f15ce2b948e983cf140255fc06983268547092c1be41c381e252a41b7853f05e61c72095d5851799040637792c481ff08c43c240d181fe04ac0e194990972034407893a702021d540058a6f14b629a40bc819883872994078810101fe04ac2c796a50d4e034400582ed06ca153c152831714c2070c1c5831310b60a8a18bc58f2d4a1a9c1b2854f054a002c2ce81af294e2fe444a850d0a2a424c223857502f60ae49f78a6085db163cb5286a7001623b489b837f14c20bb4537831394e2163cb5288a7077221b4189921b0a6e319c8fe84870e0a1dc4439431394ce535453542ed967e2cf43128703093e48fc7a984b9166d0a9656e8b6108722da20e1cb3f0a061c0c78b410181fe04ac2c796a501a203c400594a92206130c8d18e2f2932144c90a86a506f21a543dd8705020229c41528b8b2baa070a152ca672a8a29a2080cb3f0c4a2cdcaa2865481ff03c40688101025603fcb648a7081ff27d415282ed14ca29848f8858f001616741a18a710a7e1d549f592c303da416ca4c93e50e560dfc352819f090e0ed4434886b10de224431f88e701fe11c4258852714de135c854907b0e0a2624a35898c85db47c453142a5801629c410cd2c30dde5262095c0d106f504064fa8a6501e203441bd812b0b1e086448b848705da56a41e58101077e21a44368fbd116e0c4c1529585062e14d4318808714c50c5e59a92b316c10c4e1df88691122217c42a8313070a48a2189c43d16620e04156831706260db4283827f08cd04060808b3c87972cbc85f8b5485db245c243858f001644dca6b837f0d4a0bb41a883b510d221bc7de88e7270a0f2cac2846f07a606c42dc92ed02e6143a1e9c765167a1c0c37043cba6262cda176d4e9165d0866068837b114e03c48f8876506ca04ac2c78289076a21a444880ff2b0a1a9c53787111e2d03fe53480ff087a034c8e7846882571d9400594a9226204ac10c8b3316e22dbc0bc82ed0ec2497a10cc12b122e44c4a54821907a50a9659b8b5b10b62d8a10cc5d900161d8489b94d704320dfc3528351054a2cdc0bc8542854b10f406986728433002c5978b5b038705e4944412ba26252a453291f12b5229a48f882890bb210f4069907d1122496c53340ff894e123c5c740d181e204ac0c780ff255603443d1858f20b60ddc44a935f0b76102c22b86a5090e0a9425c81c30d0a08641e5838909ee2e6a1e5c4f717210e261e7858107cd086627b8b86838713dc5d240d181fe4aac0689397038603c410c871d0c5248bc25c8fa70abe4b0c35283890eaa14fc842938114de299c97c8a6a87132e745d38b89172614b41f292cd10fa463210cc12b01fe206406841c381fe03449cb92ab01e252a426182192b5e16ec289855f0fb21a9433f40d1838603fc955812b031e03c41c4898716ee2dcc5bd89851432133c2c084a702f21e441e58b791f4e1c74764855f20aa4b0c35280d10d824ddc1d540d18b3603445b8843d116211a21e5d2ab16e6160426795d91c160f2a1c4c1c3071108660788fa70e3a48bc2af86eb2585070e07894a901fe04ac0c7876d2af103fe07f8a6482ff18c424f8f451e9d03fe07881c301fe04ac0bf8125031e17ac940417f81fe04940e180f10256063c3cc94d70ec2163c2ce817f2502145427c86c10d8608643dd8e332bcd086607f81c32502144427c851506ee03c4095818f08ae1e64a6b86a5226e0dfc3b0858f2d4a4a1435383af0cf61ed495686030242043c150847f06b2086421d9443027629bc2858b9b170e127c4f8450b877621bc473954d14cd13e60e180f10f32535c1bb858f01fe5a94095818f08ae0ebcab987bb25d6046c6c744578b3a163c3cc817f2952468c2cc850d0a26005c00d9215088e4fea1e9c3ab0dde22ca0e1c1c314ca0e2653994f302550cde74387dc8387070c07f42ed81a22de450c8b5f16de2dc42ec850a8583063c0d8412b81e20e24095858f0b760b0426184b917f214343cc83770b3a225477a87a3081655cc46542c1871204ac07883770b1e22542dd86ef0549063691784b9272e03c438e87551f4e157c3ec86eb20aa0df436485c72e1504ae095838901e248bc38e87551f4e157c3ec86eb090e18a41e98a7282570e249558337031a4e5c0958b3916822cfc59e95d9166904ae9cb92ab294e0b040958b9b170e0a8c1768b908257529c160812b17162e6491f8b8085832eac5d382c11711063619b83892556063459c8b41167e2cf450995d9166a18b427c418da55606345bc8b7b14322dcc5bb95d919f60f2e5b7862d16e1)) (q (ReplayFast.packedGroup 6 0x2bb45788629073e528c251890a83072ba42958da282e713c41e383dd001245da078c0f1030606440b941998e6a14ec3c7419186b20df40eb8af114ca29fc1cd847b104a5c220c1c173031a060c1ac929905ce0d643bf418381e206440c6865702e60d641be81d715e2299453f81650736060a0c8c2ff02e5063600e8aee82e7001c575817306f9062e3aa835f20064a6c57284a915d905ce532801d15e2075c0b98aef06be2b4c57483951ed2060e23d88ba82e72bbc3aa835f0e6a400c29d8299052e56f43c1862902ee075c0b288bb117e11ec27688e706fe1f8435286e115d905969b3853115c9056600381428257001c536401d8256001c00e8143800229b2095c01d01e3001c57540a58696424200ec0a5003a0a12052caf1003b029400e8001229a296a052d5cd118a445c00e80072d860df401580a52d9502ae0008a6a814b5734462911700020a5c52e838322b500ae0008a62803b299400e95cd0056460c024d56b14fd00ae84a8a7e803b2994ae688b91176412c838885f23060074015837f032100ae00e8765230607442be95cd1176412c829870505462ab4569816d01aa012414b802b014a06b2024c0072d9500aea0e974a803b16542be95cd117204ac45d904b23c205dc0c4802b10be2154829870d0e0e1e44055918305462ab429982c3061a1d3c00e837f06ea5b441b982af0cce022c213880f1026170c3f188350c1a07bc1f6804902ca03c40ea81ff11522a5c0eb8cc882570f1426882e4803b1d3c8c195cd1176412c8f0857d02ee062401590530e1a1c1c45c85330b2a0b0c42f81770f2225244a28395003a5b441b982af084e08f440785c30fc618340f783ed0092059445481ff19a102962b980a481e31d3c1a681eb063103460c7973681575644ae640938c6a227a003c18b01a203c4055812b000e526404993a709721d5400581588127001c09580d101e202ac0c5905b0a7e002c3aa872b29324b0c9f5858f000216740d8900127ca06740cf81ed02a6024c258846f210a087c2ba842109ae32ac83d83cf1375024e00592c30d4a0004264809302863c74000870903da054c24393eb06fe1d540058183102e206c40e885f112221444458173055a43f496c867b0f761c14b3f82db194a0d0420a92c682e7309c0c694e08127000451c96611829001e09580d101e202ac0c58001000e024c90d92ab097206bc0b98ac115de0004569885b14fd05ce005876102b300045768a7f15ce05d40cc40938b1e5a944ad883b2742056417640078156062c0688001000e06c4955895b043220c441d400781a202ac1bc812b0b1e03c4005818b00021674800862306ca05cc29b8c670126001c35391fd2cfe0bb40bf8d7d015a081452682b3148905fe0008ad2800f14dc2ce858f0016024c80083650002188cac280072cfe05fc0e180011e3a35e20e1c00115ba28fc61388c9031a5a220bfc001183628e460a88c902fe5a220b9c0ab01a203c4005900106ca0004311812b0b1e062c4ad8153084205cc3538df105da070c429883a83872b746128631185505ce06880ab0316256c21081530b1203c4005900106ca0004311812b0b1e56149af8173201236740bf818d10a629340698c46831b309c0698a3e82ff30540698a3882e71084005900106ca0004311858f0b3a444445986ff263237940b981871036228456091710e8104ae1bd80ab81a20004055812b15de0ddc07887990b1e1102095c0d1000203c40bf812b01a202ac41d417f81a205fc0ba81c30b1202ac0c5800101e2136c41d853f0eaa1c749c0862915da0e7c0c6908515ca127c1e7852d1e8e12e48358ae6831b251c576894b0eaa14fc0c796a50c9a191cb1c855b162643d40c68ae723de4c041d583230e4a411a0c6c755033105fe0e180ab03160344078818d054a1be40bf8654854b00045ea877912b506360e180ab0316034400080f109b6063429f875527020a94842817f17a6511424d8f4c854b034400081c32d4e29fa0c6cc5f17aa1fe4b5394a709c505fe0d7818c82571be457440ab831603443b280ab12b64aac90d8125031603443b280ab12b64aac160812a815714bc26d80d10256063c3b2818b000203c405582a50f46163c1bb8bb708161a9c05a81430d0a2b9424f83cf0c62116c0bf88890972220424542a581a2161426d812b02ea1d940c5800107d21c3c576839f0f4e240c486881f114a112c0c440ab81a21614095818f031600040d880ab0f46163c1bb935f081602d41d28a0082571d940c580d1000204ac4ad8a7f2556062c07882a506ee0f8a152d2ab035e070e0c580d1015700042c483e915da00040558a0082570344000812b14fe5a9c07888ed035e529c0c580d10002070c3d1858f0f320ddc44a85bb081655cc24387bb0e0a02d40a1868525ee0f820e1c00102860fa4aec8ae482870004576412b81a216140c5800103862f4c4d0899d0c5e129c15287a30b1e0ddc20595a31036207444088a11116050cab48625087a04aa152c58501561e5a10cc00114fd070e06880011402070c3d18377081603c48f8818b01a200045768ad3094e20f20e1c0d10002280406885850316000457680ab15e1062e0c580d100022bbc07881c3001608641bd418b81a200040c58aad01e2070c00594a90b3a1d9415281d10a6e163471790e9012640041bd83650c46) (q (ReplayFast.packedGroup 6 0xb94572843b218505960008af1071600044a5832315e61d641ad879102ee15fc1ce81ff2e2a478c84581870e0a059409d88b90fd60c0a1c5c0010afe2bc43c88aed15e20e7c3d584a315510e260008aad013a4f8ca2a96b486470d6c1d4884d064648021c2d2c5232e1dfa1becaed152e2b4c7418aee86f747b47864379894a467a172c58b05c90a56368829486ef04643b74375800e3cca0f5c51903d50dce04e8d6e86df0274345436daa3633da0f2c0071e1905ae0f2816a869b00042a7434389120e2219cd6690c45008e011884e866f178c2df4327883a3f3a191c09d28990c6604e9418862f1d4c31e4315813a4502189c09d0d210c2e00389e0860f02748874305813a0c52181c09d060d0bce04e830a85df027418242ed813a0c0a173c09d06f10b7604e837a85b7027490c42c1813a37a2159c0072cd50abe04e8fda854b027467942618b2e0faa102c2c31c7107be1738e1a83d71434894418d85de4fa2009c0132575062e0038f1e831314ec35e409f89a65cec04f40f18cae1fa204ec007013a29b4003809d02bd035679f83ab066d027604e80f101aa19dc299818910e242e4af94189ad8600aa06ac0d5013a00040c5857b2c1605ce2958a6a81e3004c06a809d00020ddc00391f11e7e06d42f98e3481ab035404e801306ee00040b98a7081ab004c04e818d01aa0ddc00087a301e221a40c4908709b613bca5b8f650cf24bbc86e8980831b004c8df85290af616ac4629117146602720c4c86910e2421c85c8f69173e43745b240f180020eec1c38a7481ab004c04e800101e20a241bb80d5077621a442f8871217206240c586770a663ecc2a385490be60dca0c5c01306ee13bc7b2903483133da405540f181aa027407886770a665a1a078c013013a481c8df837f0a5215ec7d940d580260ddc04e800107060eec43480d5210e05cc078884d07060eec43490870cf21e4c86e8aa082e700041c183bb10d2217c29991eb1f6600745a940f1974a46f45d640d590d221c484390b91ed258945cc409d94ca03c40bb809d0afe004c1bb8aad016a062440b904b1f7a22ec53f818d02e6062c307884d01a906369598ad281e3062c04e8007036a29fc8dd8af31cb6186c009818b013a0ddc39796f701e207ba0c5c013031a0ddc0c58aac831b02740098377000e06d430d8007036a2ab40c687b908be06420c6caad14fe46ec57985a10f324b146628ef5238903562bf818d0b5253c424e8a44813b03541028177013a004c1bb8aad15e62bbc0b98f9d0a663e4457340d5840a02740098377155a1cbcb7b8af301aa4b1489d966f26421d7c3528a9b03d62b4a0b9c57f140205cc57742058f26004c1bb8aad073a15e204ec09d00260ddc5568aef11b622ec8259622831728042808190813b02740098af3240e0ea40c5409d80260ddc04e8aac8317004c1bb8aad15a6299439781910542062c41e409d8322584c5324013813a00040098a7282e714cc97295a2813b2bc4009c09d00260812095cc2900022d9a04ec12b00270274009867902e60276224809d14ca08f62e98a00813b0df414d809c83ff240c757890c813b07fc003809d0026316c6428c8283ff07fc0038013013a2c7a10fcbd100022cea102c00702bd07fe04e81ff000e2dd4512888c83ff001c0af809d802602740ff8c6500022eba0ffc09d0fae02741f4879313c62dea04ec09d03231ffc576409d813a07fc1ad87590322081400091bd0afa245448d9071217240f42d387052036299a102c09d03fe0644426820523862dca102c5e70a52368a0ffc1910f16278c0c896d915dd0646009867902e7004c579409d813a004c33c8001177e298a04ec01315da2bcc9e88ad2809306d472c401d8a92151caac40138026056402440138092000400e809d032229cc0008173109a004c078870520d229aa0b9c1730002296c531894f14d506460248001013a29cc000879114b60e14102409d8092064400e800114e6001c0dd94db0afa00040ff81730512027453541ff8afa00044fa8a63135a29ba0c8c0490002064453941738eaa4a340b94191803a01240c8835b25320b9c0ff8e5b01e107fe3c883830409064602480010512087c3e58a63003a01240008289043e396c2be8755125229a40ff819114ba299c1a4908f280d07fe1af929b23aa1c140ff421f8f2208162be800112b229ba00ec0490002007453841ff8a52427a0c6c52b18690126003804915d5060e2be88988093063400e837d00921d845778a6506b619f48458a7f15ca304414d8a0081e32134321404995e203c40c68a6515da060c2be830d09b60124b6e40f1831a03c406ac0d52e9650746eb418d800e063457541ef95a629fc1cb8a97155a0eac89d950f03d208eca208eb283d707a411d8eb483231944930418d831a03c40c88af115a6299453f817503d62bb40b993b715d107ae9598ce7104905ce3aa87350a76117481a932117fe0b740b94191832206343aa80f115e229942be879102ee07bc576926103d62b945748531099e081445c831104c207fa102d40711d207fe57387cb140107be5328af101e206440c68755030605dc57887910afa1cd429d878317fe43041cf855d0f56368c481890d09ea14c418890b915ca2b9c9ac90c3140107ae39a81d58a761df20c8c18d1296251c9aa81908387125c35789cc8323) (ReplayFast.packedGroup 6 0x1f0a196c0010da20ee443890b9065a15ec2d643bb8cea117a189c3bb06250bbe1dd82ee82530eec09440e9877603a206bc3bb01ad030e1dd80c2829b0eec0a6454987764f6a265c3bb0995151e1dd85f48a870eec2f8452b87762c4a04bc3bb012d013e1dd804e8a530eeca43450f87764362285c3bb20f5140e1dd91b080df0eec037424587760912280c3bb2e7913e61dd923a89eb0eec9aa436f87760dba278c3bb0f1913b61dd952280e70eec039416f877605ba271c3bb257d06a61dd81a889bb0eec90044db87764c02268c3bb1181133e1dd91d4894b0eec851448b87763f2a23dc3bb209911c61dd914688df0eec7e344698776446a0fac3bb03e9119e1dd8f7088bf0eec2ef401f8776007a0a0c14108be08441098d3088bf4614748414f829e054c02191d088bb3f0413d445b87f6197222cc811186e310c2498c568153116449780a888b3372c6e682c51b8d115eade964d14910b4e72582d31c2d112e75f8e5888933654755824d1dd108268188152840709ac10b945082cb080c4c9820902c9017e750805f1e691106b3f938e8877088402e436b94aa10ec2478a5506d510ee63984a5131510e600390b2884f0eec04f904c883b00d49e74415817a398a205c3bb07d65cb2202c755119d0fae1f5894687fb1a540b043f59c6a385c1268d6287db385c71f82cd1ce50fae0008928867f1d840e381cb075205b419f43e78de609ea05fc0bf04f50f8e4ca898e847b1d4411e43e18b8a4f321e9c3bb03924cca060c3bb0f7a03042c7853f2d710f2e124827a878f0dfc3ed87611e110f162c79584877f5b3c0b043bb9296000449543b387fa34fa13dc27b1aca05821b8c381055a0ee4434887110be42e41b885aa875f1e645da43a5a11e4d9a1ccd6951c2d0e1604e872f070905860b08a5e86e315242a38370872f36f40d08f1e8717587c7bf87d087130e443c5924a86fb2ec40008b2c86f3193c6a342d385a639ca0d5c09903550dce70b8e6f04a6358a1a2c53114cd0cb62518b4a86471d5c3ad4315819e034c59b43138b225522177c8c1278d0ae6531801515b509868798372847b0e8c0ae42039d7a34ac1078e7c83fb0ecc12441ed8c9258aa0c3cd0119f21374657413385e604cc1774185a67a4c4a04fc541013d05961018d2082833aac78b820f1a9104fe2bd916c82531a3c7b890d92c65033600a814481970bd47bb40b38a7a52f2054ce0d058e383a053cf7b1c7d027e3ab91fe802b0054000823c80db3de415f4015800203340658ad3027e2bbc4298ae90e9e14cc4a5894700da0ce4054857f1d6e2bc42c8801501ca3e7457693d9013e22f457288b70a72457caa78e3726021c149864015800203340658ad3027e2bbc4298ae91d6e2bc42c882ad09a601b41b283390152002c2d18ae7014e064477b82b92cfe00540bd9164814f000406680cb15a604fc577885315d23adc5788591055a05dc3a78533129225140368365067215fc9ec809f092e22e445d8ae511f645b444385390bca18ac382870b23a24f149e183cd19aa04a421e96b108b2029c0598260827f02a406580cd00da00044a3894b15a604fc0a081ed02ca2bc4576857f000205dc3c88395068a43f454b886323f642e4b164141815204fc07280cb019a01b40008f0515d2054c295800115a60ab4a468af1258a36846f582b92c9e00546f086cd04fe378a09fc0011296251c05480cb00da04fc0b2814115d9059629d81fc8283000403680cb015204fc0f68af10f2203345698ae7092e58dc6da88b8827f032c06680a900da0004574852b02a600045748f0515a60ab4a468af1258a37f46f582e7057617442eb829b0d910336000806d1581032e036896d015302a4036814081530004579806d158202a41ce879302ee15fc0008a312e2a2bbc384818681530004579879300da2b041868af1030a570a04fc4a90c6223ea036c32302ee027c04e85a50002251c4a58aef0a660cb43cc839903762804036873b0b22091418a8983072e4d240568d5d02763f84266406d8002027c57785a50732236c45e88b703760cb43d1816515a61d3c299894706460e241258149074a01b4a3983131cde1c1439486410ed245fc3f789111ce101b604f814900020e645008aef0a6605dc2bf838902ca236c45d88bd116e4d2409f904b015223144068ad30e9e25244a28aed06fa3a0c0eb838b10920de406680cb220e01b21d2c001073228042d281bb071219ec05690f687330e241cc829b03210e66000809f15de14cc0b28ad307124f6445e88b721420a5c54b43978146244c38f438ba48e190487c813b0e0a0d04179432d813a1694b95809f07120a6c0008af115de14cc6d18aec82cb05948f88323813e15fc0008aef1d1e2bca0b2c09d0b4a059419183890b4a0a6cb654323804a0c0ea6d8dd7021206ea0b2c001013e2bc4577853322f22bca04fc09f02ca0e24b67857f00022bb4b6e96cf15da22e445f908711ce170457992c52cce1a9433d8b5c813f027c0b242e58bf60cb204fc3892d9e0d6caca816d0eb253040b683890b4615fc000894b15da2bcc8de891b21724f642d3852b15ca027c57441ff86be0bca0b2c165071202742d288cc82cb0004576816515a62bc41c4839503fe28049ac88bb054e0d7c35841ff80022bc43c8857f0b2a0e7c3d58da30cd2240c27a853115ce))))) (q (q (q (ReplayFast.packedGroup 6 0x138422680010bda0e3c535892914ce29a4250850307ca0e24539438f89c211340008007071d17b6270844d0002001c312838f896e016c5358a67079e12841c78f490146566c2f646258b021384226800114ce1b545384581800229a2270c00109c2160453445eda57a09ea270c4e108991606954844d01e60e440d891190aba3e1c06492a9000e0e5a281c52d079e14fc9408503096e1c14a3588a3110616049748a688b0329a4451888b113a22441e785812afe03d419a444d800211344fa4497879e125a226c5ed0a961f1c003838308990e2e06c86b3071517b600385ed00d6198c14145ed80d619dc1c9818f0002130c90d8a6b0f8e001c2f691312a5e299c1e783b11e7917b60008a6b2df629ca281c53f000e10e43de91630f36140a2e9c28d1a4d15fe0a28b7c84f309e47dd8aee823b03cc3f88001023912565c4800118790f6e5798ae715ca1e2c3a687c880c3018400f425f824202120dec0071a7504360008a6080c7018c0de958f00b612dca54810d0a7e054c12f852107de42140e68f0507de380c1ed80cd14310f6e06684a116dd07360a98b571472305c60981cd08421284700425f837a043425b92590aba49ccb3b847e837b12dc338410dab1e016c0a981d10e8630740868f051c0d04365ab81058842381a031c10d00b606c498f84b7092a0414a54829900c624142de80eb8aba5292031c1b10d46280404c94d91a5a54d4a6783db01d6097c0318968821b12dc0d885b90cce14442de4105896e1bb42b18905013215742f6406380c612845b78625100e30fa075cc3d18a6293c5fa810d1e15016e2bf84b70c92026408280eb00b61c32082c5d3037a563c2bf8fb5096e45640828d8e8e1b49ccb3b45d38afe026425b829b0ba618f437b470986aa29c20dec1bd0afd04162bf8649013234b4082931f00021c322bfc57f0b7212dc94184808aff1c241f78649096e52a412e949107060ec424086cd243600141ed857e8e2312dc2b1470d9032296a384c4b7292211fa324c4b70c9219c6940851124e659dc23f856f0b720c2a324c649263e19c40d08383031519c614284b70c9249642ae85612952120423f86a50a4606b41bf800113ce29d2324c00114e20a1475194a90cf116b600096068aff3d0479e84511b19158e24184810a224cba27dc0151685086e11a821a89572de400a8c58877718541dd449789123d221a3c351068e0aee614801516bd07be000835114e1060e00381ba82d3158c0038aeb14fe0a640c88a6502d21c2413886111cd639bc99f86d315d239c4391872d03de001c575870507d618442bf819114fe2bc499f8ae90e62136c573849701b216b47ad88b909f64adc0c141ef95e646e457841698cae194c14b84ab000e19247f187090eee18440b484cd1c2505a611081ef0eee1dcc1f586fd09c604dc37e809d05ba0aec0b487b70f6619c41d840a7814e392a338c5a10ce24b0a385c5631e0a374a2b1c0010dae296a0f7c7770e12184404e855b09a6158c2b5856d03de054c65b8cb3058e3282384c00703691c1e7728d7508aa3b8a13ec16d04f9166e2d1859a8e0736cc30842bd857a1bf409b8d03034d12ae00384570dae12ac10f444b889638d237fc03528e23b6a257c32106c10f8e1f18e89095e3c0a37cc6110dd73c6c70b44af85ae37aa255c6eb095e12ac5ed46eb945212a451544fd8b2e13f235cc45900021ae2373c3990c211b8e4b8826e8daf05640bc857b0e791b3e31a8eca8c23184404e8ac08c77027417e85eb0efd1846000809d14c10d361a690908bc7178c308820d0c751b1627c947d003d1af61a68a648d731ae45c6849317051ae6254849716fd1ac637194050b5d1a7e27c81a489cb0a5400084e48d3b143c3ba469b80021a5e00a8aea89d735ec6a882cf1b31058627581608497092c70a469584964cb222ec24b08b91a4e125869a8d23092c9f841ab849606aa189c31302c10e16125838481ab092c06a468f849644ea0adc24b02b51a2e12590b6881b092c206467f849626aa33ec24b24f919d612586e6809f013c0b0424184960902339c24b1ffd199e12594768cab092c8a2464f849651520c6c24b0319190e80781608c7b092c7e841dd8496077217dc24b05f518ae12597468c47092c956460d849634522fac24b0fcd17ce12594828bc3092c2f045f18496487a2f5c24b17f5179e12592208bcb092c9be430b861605822efd54b02c1176612588d28a8b092c2a245cd84961732276c4ed02c1175e12593028ba7092c93345d184963f022e2c24b27d1170e125949c8b83092c81645bf84963f222dcc24b1f89119e23381608b571a3c0b0426d84da05820edc1db02c109c6138816084d309a40b0427584ea0582135c26b02c109be137816084e709cc0b0425984b2058212fc25f02c1097612e816084b7096c0b041d783ae05820f0c24b03c10a7e125829e8543092c150429b8536058214cc29902c1169e125869e818b092c06245998d2e05822cac69302c10b9e12582e6852f0a5c0b040b98172058205dc0bb02c113ae3cd87b10b2904a62c68537000e13bc396940b28c2166421c87bd00861e7497f812909d5166e0b6959e85df0bbc0b04599800e4fcc39b94888b2b1a5c094457986aa30220aec48f02ba1414925417d82fa007a2b9c50f0f05153e4ad8b99173618c45c043b98b1e) (ReplayFast.packedGroup 6 0x17415380bf258635541f0903f063e01843aa80070b4203b40d8803b033e027c2ad858d011a149c31c87471b6e3e840eb966304f503b629f92ab0b7a1d1c264835f260d02fe3aa879f0f42002c2718842807714fc05f806107d6005c3aa80070b4240fc961819f033a0f846aa9611004207acabe96590eee0eec26a82ed007609ea04fc05d0362005c153806107d61d5429f85a10cae1e141af93eb0016024c0ce92c307c235540f58747013e163423740d5846a03fa05fc75505fe5d7a049c09327d502f60038822812f14fc3aa940900c20fac00b93810e42142a049c19f0361023600b855f01da4b0a035ce8d0eee4b143908467257a132430f843480bb14fc00b805d2eca4e0202ec007104601841f580170eaa14fc00385a100d6486c91785b50242043c08d81af0ab615742af8561207e4b0c046925d1aaa0f843a390a50f0a03c402e83bb0542028413d82eb03b6132c1d5408d8a7e01ac917811b24361d548428d8e80d7005c3aa853f000e047c09284bf09723e9c2af92c31aaa0f84035878506460eec7f1827a80d7018400b84b9024a3e9c2af92c31aaa4aac1f08747097e048c243835f00c2005c6aa83e10e8e0bdc3bb86a50e0a01ac0c88001012602345354093800212545a28681137102361e7946b113a228c45088911116242496687a50fe501ae00b80610e0a06440558a9715ca024c5734061802e14fc754949b00d608cc046855f2586415403085bd272e19aa030c08d0abe4b0c75490550b1a001c035853f002e0acc9c081250236025c030827b257a363a04cc89708d9025e8ac8d8e811b01ac29f924f1f4d01aea4d8ea9002e08cc15340619f421b3404c902e807b335c66582cb194d005e00b853f007a53bc003854b2c8a0184bb0806b0dda1ba414d811b1d524b1c125827a80d7035414d4017802e00a2032c7e500021db201ec3eb002e14fc01e802900c31d54261854b2bc2496201ec35b099d005e03580010eaa005c29f803d210a52a4003806502022e243f98b9d00c24c72032c06500d50186030965280d7005c01e8007011a005c4a3853f01e6133c1af811d010a06f200bc0f30eaa001c99091192116389c2af92c30d761adc03580970dd2005a04bc007011b1aa425d406ba2620a14032c00700ca44648f3855f0aee4b0c35b86bb01e640fc1bf875521160d0499087050f2206c480086e9076a21ac83887ad002e0d843438298802f0bdc25280170012072405f4065aca614fc00094a9000e018492c855f207e4b0c1bf86a50dda4b1c1a083b510d22244a548a6908d6299a030c75501e61bbc37a94ef0fbe4b1c1ad835f2a3a0474042908d1a72174c685403d8eaa163477c91fd07d6025a014c06b140100862f5803d0042089c08b877b0d41008601e80210236060c01e89d90052134c2f5881519ca3224674840115ed008601e826b004233fc03080bc807b00842f584d3102a10fa010c02119dd00c611482a080430084308827705b6338465782d51a0100a6677802900620b6c26985eb102a061a018c02904ee33ba014c4d309b200a401884d30bd6205401e855b082e15b401487c105d500f6014809d25bd00c602082e902ad00a667f80290062085c7e68cd319de184413482fb05fa0944167403189a613640188041007a02740ab403d89a617ac40a80290ccd00c6014803104d23244014803104d2134c2f588150cc500c601085190a360cec26985eb102a00c4308803d19be1154647403d807a02340328c8c811b0b1c1878ca280cb134c2f5881508aa336201ec4d30bd6205401e8065058e172c66c406589a617ac40a8455195500f626985eb102a172c64a40318a32146c19d8ccf19ae337418784d30bd6205453185cb016a3252014c03b04d600f426985eb102a00c45a6862b005100c6018802880c309ac01e81c51f9a025412385c30b8e17cc0304031800e4914371402993b2008426985eb102a146428d8cdd082e339466b8ce90c0e54dc1018c890676333c200830f15a90086010826b007a1834010826b044a00f40f085c7055e1a4416f869519a60774a8689d909a617ac40a841719ae329c6748c9d025a339401487f5191100a61e080310052023443b4021844a0084032814704d20bf433f861109ae136415f81df0c920b3c1288cd2828f089401085f100cb17141364021844a0d0404e82f505be0bdc2f8826d04ca334c01080b51921008630181e10042134c2f588150382339420b8c9119ae329c0c683c117022d24045812d00ca051a2f8c4d30bd6205433645eb99de02742f585f104d118f60d89399036917ae31e85ea8cdb33fc333cc910cc7115467242cf991632641678c8c8c9332b467e82cf19b517ae28b850d0c9210d421886f50bd608a41348cb9024a0a9a324c5170a1a4f2411382c1085e048c65c81bb097a0a9a31ec09d19dd02ae0558ae88c4b08a43c24005800a18f21e1c3c314e9188e1798dfb097507d6b9d81f480c3146c28b84d900c10d5e1ab8d4c86d70dac65d45ed8bfe188a2dcc05f0c9e5ada2b9c5a70cda58c42ff887a8a9316e42f390172d5d140e0868b5689770434560414d924215bc35f84bb1d8e1c64180814c89c315ecb6e406fa12607c4037444d87d615ca1ddc1c907750ee600383b8875f16441d741cb83961bf422f438f8b12230a080c101293105360a685488713)) (q (ReplayFast.packedGroup 6 0x114c73340578ff6015a09bc22b03c5047658c801516ed0386173825a819b08dc04140a9813a4fac02040618c2235ec6b482cb1aa1015e04e81dc80a700d404e807d010a015c02993910eaa010604e83eb005a168c020853b05ce0b74138851f09de1cb42c887bb02ce1e6c030875906ba0754245813680c300b404e80410a760b74277872d029e01847bc837f0b220b9c13887bb0f361e743c4851f0682502c05480010c22077c20583d50e9605641a2908106e22db2030c04105ba13bc04e80cd0a761cb40a7802d00c24ecca05859102ce0b9c13884d3075a1014b4580e123de3f3a066c09d008214ec16e84ef0e5a053c0168061276616440b38e4d0a3e134c2d180e5075a10141ae84c1026d0186003938c808300b404e8007019a02a4030804106820d745368a6b14ea209c15c404180c2001c04e8153008200b40668df50d7a5d045368a6b248e299a030c0a90082027401680cd02a6184403094bf1be9018604e806106c102a60d4802c8083001c04e802d019a29b45358f69118a445c53a8611123a3c12016c611013a001c0da802d02a61c2a016c02d0152010427782dc8153001c0da8611015213bc0ec86ea8153001c0da853b0c2202740f68e5f28160a8c13881691cde0fb422a8ff91ac5010604e8041015217940b4402d800e06d416e853b0c220274396859128164f147ec83ec804f009c0164031806209b2057c00706ba02bc998811c83d7144c96e40af86ba02ba0efc3eb0a1e102a0eec4c70efd069e2ec8e9a833b001c18483eb048a0c7a094c1290c4505963378adc82ab0ef43de40a9845239b2049c09d04ae0b72036c3790242387a030c06d05ce0b74138826900c20384277870b0c21018603082e704d2069c14d82dd00da1d64308809d0b4605b44b68137019a154c1cc831b1cb101b60308341034e1d64308809d000e043c09081b50b4605b417382dd04e20a6c134819103520e0c0ac806d015212bc09b832d07c6354c0494137813a054c269853b28161cb43be804305c902a6308809d033a37fa036c16d013a0c6c03681ad0e420772030c1a70c22027400381eb0152043c09081b505ba147c0d4815302aa4e3c1c181591b6604dc37e817300c20c147d98165233902a60ef81eb0c22027405481530a3e0b720efc1eb0eb2184404e81df04124e3a0efc1eb037b1844805940c834f18440c182e705ba09c413480e1281a0b9c13882dd030606f40b681df06360af40ee81a683bf060c16e82e704e209a437380e18eb202741f5861102a63bec269853b28161cb42c880430efa4f1407087bb1c7a05bc9b884d0837b0b9c13482dd0306184404e81bd02a614ec396859103bd07b627484e703bf4f141f641bd8306184404e81df0732385c0de8d53063a39ac1038e2483d718ec13441e18b2e55dc21e88b0812718440498d2303c20b2c1038e0483c3348c1658ddf042634320efc611000e06dc37541dd8ac227220ecc2a302d1073623f830109b507260e48d3d08063cea0e4c3ff07650706393873708bd03860708cb0837b0df436b8a96811b347c108808c8353001c0a3419d8aae054a0c6c01516e5038666082cd196903760c681d901c206740d080dc833b071408781a8831b0a5c04e9283002e063408b8e9a831b0a7401240e1842e075c941809d109503761af8755002e168c07080dd276a03940c681c503b2075c00f81a9070a13640bd87d5251a11e20c6c35f013a0a7414b810707c20e14349827a828f1a5c53241358c22001c09a8147201606341378007013a184409a81472016067400080cd002a12ac94c812b068e4fba0cec271026a051c0ce87871e2906760ab8610828f0b7409a82710c2202746b895250e0250c43dd4095812a20fc00a814682f305dc0bc8b32831b06d405341358c224e3c308809d000e17e438186fd1f861d1409a818d033a0a5c0dd940c833b027481083530cc2186430b8ce31fd9063614c829b06a60b8a0c3c38315d5059e0b38f8482c3128c10f415783de29920aac09d019a0ea490382dc828f07a45af412d808249bc0ea815482534e3c308411f8f7a05843df411d8b1e14fc00381ed01821c8417740f18cba431407841018eb25c0c2ad958481ff0e9c1c540f7a6e61f3a078c5c7079503b625e80d5823a00a2035c06b05da12ea05fcda501ee358a057c7590a7e1e1204fc4690fb1025e2a0877d29fa129204ac4fb17dd024e7558e7d041a3482046c20b042a3462030c27d0359017620088d10fee02bc239403d812a031201dc11f2e91005e02e806107d6005c29f82a7007602fc96186c10d861294046803d0975023603083eb0eaa163477c872309b500f63aa803b0a7e017400b82a700c202341ae803d07d602fc96186c10d861294003967f1155023629f875500ba005c153803d07d600ec05f92c30d82018436184a5000e3b443c284db0396195c18b90850126023408681cc81271d5429f83eb00ba005c15380bf258600ec76884db062e1e1432b80610d821b0c2528097017a072c01e8705090e024c086850314722b2c6098c1f182e02b41784093800e02360a9806b8fda3bba01ec2250c4900ee02e806107d6005c3aa853f000e168418f82a701aa02fc96183e11aaa00ec2c7905b0252526439780bd0b560bbc280806b0992138cb4793790976024c213909d007900ee00b853f07d6) (q (ReplayFast.packedGroup 6 0x95e0038d8284a3001c998424b800e35aa123c007199908b60038c928457001c6484223800e1efa10ac0071afd084e0038f268423001c76b420f800e1f0a105c0070f8108260038f2c840f001c6c24203800e36ea0f7c007199507b60038e7e83cf001c74a41e3800e09ea0efc0071bd907660038dfc83ab001c6fc41bd800e33b20dbc0071ab106ae0038da88353001c70e41a7800e369a0cdc0071a99060e0038edc8303001c6d64169800e361a0b3c0071e6505660038f3882af001c6de414f800e3c3209bc001002a310a097c00719e504460038e9a81a3034444a410d94ca000438440ed800e3c7a058c0072dfd02760038f368123140c086801518310096003802480bf001c0d3402f851200041ca82ba804f001c04e802f00be03847508dbd1a760a7c0138f37016252d41078f0d01223b1411184988163001c14f85ef282e20dc40082871dbe09746c380ed0045009e0038d3b00963a8437686ef296a3ccc79780f9004d027604e805f000e3b14a15943b00aa490c24c86f706420ca437f806a813b001c0f3802f01c236f408886ef1e5e114c6c382630b2502460038091005e02741038da7051a3a7204ec0071b720a347984091800e00bc37683c8805f00bc04e80b10f8e1b440708057026e04bc230800703ce3a8479b96e50bde081c33280912dc23ccc46f88dd1bfa20cc46396ad10ea1a2479c82c32d261e8c2fc87771fa504de00388571d4104be003814e8163001c37688611d410276003805f025e017c058402f80be027402b802f0163001c762943f00b25d2ca9491d904f500be003809d00ca1f1c36880e1005e02c437a8ea11e6e34ec7998953105e20e445a88670122200c2f140b1813a03840038f371e5e0a042298edf04ba361a048c665026d00be0038ea1000e014402f809106ee09ec97184b3016200e40174091800e01440f3809d0f8e1b4407081571e5a1994309809104f63604971949708c220bc45a86b482af02740ab409181224ea20abc00701c2114c6c3825d2dfd0276003805f01c21afc37686ef283a3a8404e8f331e5e3b1436f8d3b029f0a3c02892e304f504de30986b4826b001c762412fa83a3b12088c0070459017e02f82990c9e001cb5b829880bf001c02f829881db00040884065a9521684032812f000e33bc5588d87005203b409a92e300a234ec07d8e571e5e0a642d8819b035504d600394af053103b60038ab11b0e03b437d8d3a81db001c07d80ed1e5d04be0038065002e36f46eb809b025e00a204dc00704f2026a097c00705325d246c3805f01ea089c69d4065800e52a40778dbd0fca019400083150c5d04b6377942081c3001c79a40d1800e163c21c91250bda5402066c1bb00c102a60038f2e814f001c9f1409d800e5adc2e0805e8127001ca95408d800e393a045c0071a25020600387bc80c3001c72b4057800e16e2026c0072d6d01260038d3a8083001c02f402d800e52ba007c08d1a3e003c6928d1a801f084c4cb400785ce09a4003813b005a184404e800f008225b402484411b650126016809d05ce003c020896d009a0122003c02d05ce012404e8007001e01044b682dd0d7a0adc0a98df5009b0a5c026400f800e0b9c024809d0c22055c007829706d1003e173804901e6003c0708d311da609bc1348d7d026a3a44045842b1e2d001e0008007028e00b601680810ffa020403080568103000453f883b00c3001c068804880af2cfc36b8b7880a70494465404983060b740248d63001e345c17380531b4a03d401440538f4609a41388e6f001e345c0708e351c2e014c73880491ac6001c480814e80a70a04712900d1cd6084c36988d68093038404e80070376014c024827526d6232a024c0e11c6a184404e80070dd650341cc86fd057a340c02480a902ce0d92029c09d1df619f4137400f85ce09bc1608053001e35f4308809d1ad20b441628d5127ea35ea026c09d06c1003e026811700c2027400786fd1a0602a4ba8400f809a060c02b800f0dcd018603081830c22003c02680570dd501860268057001e045437c4057813a5702026c00f00a6184404e8231009a04dc74685c909d6340c0548368809b014c00780611aa218446b482d71b3208c437e8d031b1a03846bb809d06c20c740c0400f813a5d44049901d006a027402b800f1fee39340a98041025e14ec3aa877d0a4e1064066400f80a6024c308809d04620d843ac80811e3235a49e4804d001e04b2040c09d27e9015e2d0804080a702740ac80810462015c0c19751198e014a02bc0a701c20b04040823100ae0564308809d000e06dc71a83990dfa340c0548e5906c6059e18e8ebe814f02041188159013a3fcc0408057000e05640dd82bd05821b9a040c159058218440408183014d02060ac80070376015c16081bc80af02040ac809d02ce08c402b836882cf0564160861103060b4a040c159010208d414f408182b208d404086ed054d020611a815902ce01440b48039084a02020b4c0a304e205a437a8d8e82d308d40ac82a682cf03840b39243035205a4776828d1d6906a60708daf1b8a0a046d54169846a056415386f508a60a1c7ab416784e203847758f5f050e370a0acc1670582056412681211c2d05660b3815904e2042c6e182871ebe50ac13f8ecc82cf056416080a301c23bac138812107e905660918121029f) (ReplayFast.packedGroup 6 0x5c007821d029200bc5e68177008d00be0ba802f008f011c210894700ca0dbc578406582620a6a023c3cf0a5a3db405a829a805f52a45734027a952299400b800f043a009c89295af0986052428985bb0abe1f64352802f002e17a2017cbd5179a249caa24027a952299400b800f043a009c4cf8bd506662f345e782eb0c962f5a013c0292952299410e8027188202b41e78e5f259e358a013c21d14ca00a42c480ab015a21941e788852afd003e0138a65001e009c5788047004e00bc00b821d00ca2bbc00b895b2bb20642032c02f255606bc014804720de0642023c027005e005c10e94a9008e1624037809121d20192048cae70f2205dc0a481bd09120c441e780a9113a0e3c261906d149901be013800f15e1011e5328027804e000453183a9070603b2013c027001e0a12013c027069608743a7806f10da22dc87d88f5005e011c0d781910156019603286f32435011e013834b0e9e00bc47a804680df5b0c0134047a55602aa017c21d108e01bc0ec8147004e14d431b802f008e04aa017c00f028e0004013821d0a6a01bc0ec8355108e02445b5802f074902460a3802700de076410e86370a6a0d541c08fb1235901be048806f033e0182037c06f05320a7411d81bb04810246423802f01d901be0128303028e009c3b28025043a01bc1a5814f2dda059c31887fe80df1d94000816502ce08d43304047810e3ebcb61400f827e003c3cc821d2002011c15b8591060e01bc04882b9012a0004013816702aa05c204ac2bb023a12ac15686311e01011e09f800f0f460294111804708ae087412e84cd012a3d22052c799200204fc007821d0eca034400080f10c6205942a78b1907020292078c76500de059a068c13f0eca01bc007821d023a18c410e825d1e9602560f983cf031901be3cc82512b19011e3cc813f001e1e8c11184ab07d64b0c352804701ca1b04361827100de09b43cc87a30446003c25592c3027e1a9402386c107d61b0c13880e500de11ec13b937f05fa025405d84f92dd10256007813f023a1e64800821d052e07643af809501e21b3a037c79925861b04361847b04fa09c4347815b10f60734301803b0221011e09b811d043a097426286db092e3132007c01702862bbc0c38143056602f42ff813f002e163c35391f10f32168410e819d035e529c06895f5209222542d592eb0a1a144428a85db1aaa1b2484987450c42111c2ba817b0346003c037836704f25774723400fa1261b1405d81db008e0a5c17c800f03b106760a18017030e074409f8947033a02f433d821d09924a0428992150d4a0b920ced1f1063e005c0e882b3017a17fc02784db0e520d940a9833914ca10840ef4187856602f42ff813f2556486c13a83eb035e06741744155855a05920a1c13f002e009c2c786a7043a059c3188190827f04fc1f582ea827f1e8c09f822305f612aa09fd1f1030e097410e8143002a084c1e78b73131a2d943a7834b093a04fc3828154830f0fac1224143843a07dc122825d028607cc109414383ee09140008187172d04de09b8b7081bb019c0ec40278002087433b802705fe050c00582a90d7603740fc858109221bbc05441f983b2005c0fb82f503f2090c5b342a98cee050c17f801704460004536821d0b0215f496187892a1e0dfc2489407015222ec4629071222e1ea438283b706820aa20a1c677002e0bfc16e8223043a0b440a1867685ff009c33b821d002e1f2c17f80a9093e1ffa17fc12300490bf607280b9088a3e62168c53113e5009e0138676844700041118a710287005c0a142238cee00041118a73000256545314223861a0874298800105fa0a1411183410d7a064439782d109521dfc33d86290d61088e3cc838100020dc4281872f044615dc69742fd800229cc17dc00b077e029e34780a685eb002c1d4835b09b90bc638283b885df562425d40c18e5e0fac060421d843a2b92176c72f06be0302175c58f077a09ba174c04f09b61322173c29d03b1090e0f48134843b000453341d994ba000454b4187879e084a0a6c067009102c6109804907fe02a2013c0170199002e005801712da0b5a005c00b0eaa0fac27a878506c20a6414e8225043a009c37485d90161002e1f5800b0f8a0552005c00b03b2000400b8ba3002e076425d800b0a76053438d8583030e57120a6c017161d002e288801707d6002c0a689210d7e15bca87848508460182005c53b03b20b9c0059001258640fc1bf8061057a0d3435b8b0301a6281c14d8243014d0b9e00b82d683b312ec29d81531e0a0762172c34315cd07fe0eb81fe85c74c8435d86b709490b7e08d806085bb116435c8001170a2e3c2488b1885b71344111424fae920102003c007049d0556003815485b3001c1f342d7800e1f4a169c00706ad0b46003948a83a7001c0e9406b800e01aa167c00728050b3600395ee81e3001c078411f800e047a165c0070e2d0b1e0038572858b001c41542c3800e177a160c00708b9030600380c0857f001c1d742bd800e0e5a15cc00727610abe00383128547001c1774261800e09820b8c00702e10a3e003837a84fb001cb18415b800e056a13dc007081909de00382d88483001c1204205800e081213ac00728c109c6003852884df001ca804269800e190a132c007241d0916003824484c7001c278425d800e54ba12dc00727e5)))) (q (q (ReplayFast.packedGroup 6 0x174045c5d90061017601e8049007e009416980f500520934002821108a2095c026c1251c9100fe0188fb5007a00b4012831f021e392201ec03d033600b418f810f036d00f6016803d01e60c7a01ec029007a0014018802d00d617dc115822d0876092c345828d040d00c6002802501c200c401f844f127500fe012802d01860c7a01ec125036d00c610a825303cd00b60128041000a00c2012c005004a00b4018c6f30de201aa016c169007a00940168031000a01ac301831f022606aca33867503020a04101402d80920094301803d000a03d4014802d007e01ac092867503520a3413f8182807f00c4012402d8bb2009601f8025007e0014016806b009a087425f831e809b00fc016831f000a01ac092808a807f0014016806b0dde038401e804901ba0324109816702d204d404e805d066d00b6016803d0bfa08a414f8331026a027414680b102ad00f610b8fcd053e00f402980050bae01aa01ec217000a0a842eb86f300d50016002829f01d608040624005800a03ac14e85bf01e200fc01e804c81e303ac14e85bf000a0102075c00501c21a140c840c3824a0dca002c11d0c02001443d80fb0bb203c4061819101d6010c1eb84ef043a10a442e8631089103ae00280eb01f6042408192fe823b03ec30080050b9a1954268827a81f700142d340f18c020f6400285a70212040c18f40eb863e001606186f30de2321c0758005257a0442075c6f30de203ac0b38169025e02a4024840301f6087401481eb0a720a740788436818724dc08e80c30de61bc44d940c38b4e19542a285cd0212040c061411da8b6134c49b803f0c0214741f983f108220fbc207811d0b4e173408484d10ce5047689c80eb03f6055c0548049053a03e4014411789461234621800117190456b52821c8213163c0124103ad4a0092045c9ef0115032e17b80ca81d7037406240dfa4364af206ec1670092083409a4005800a5162064c3fb1f9e0b12062c2e703b20a64059d7492e9a05a2053c0a7026902c60878060814f1bb404e828d02ae0184908828b01d9025e1cf8190811f126c5e9406b886601aa042c1f102f9020e000906f15e1018e12481e280b70fbc10e40598ed219ec17840578a7a0872006d2250439000e0e38003001a01642a1403787060e54607401d801e06449e9801d028d00ce32893210eaa150484682e30e66025c2e7852a803b00ac019819105360dfc14e803703b20d2400083b710d221c4422885f2172029c42e8533047607a400e8291052616a40648463128629a201bc00127a629b2019c037000200ca01bc03703224f4c5754037802a00ce14480ec80432e540008c4a800f001c01480210535001e02b821d000e1bb4ba140078066001c01b958f00ae087429e83ef096e10bc9ab860500c5015e1fd80f3006e021414c80070066093a028c1d110ba2bcc57885870e1e1d3402b4037806e01441f7853d23d10146028805b043a20b4b3b915680b70144041808f2b1e12dc92c805b03a2217401994a915e61d3457885870e1e1a0c02b408f8066082c1e88710810715747ea821d096e563c01986f722b202c202bc3cf2245014625b921b000e00cc0f184b700a24b3c01f83ef01650146ab78037843a0124010829b053203740144021800e00cc02b4007896e00842c692bd018a087401b8051000e0a64014814d03b1001e14f8229000d0146010855d006e031410e858d257a12dc041810f00a21202041c037018a0874010858d257a12dc04780518dda001a01bc0210aba12dc028847f07ee00da028c051006f00dc062822701050316010858d257a157425b83ef0a7a3f54376842e80d7001c10e402180d612dc88c821d1f9e00841359749022e001a010d1191f9e0874010806b096e00cca54859d018a152416785bb01be0a7c113800681bf529c09083b1285a0722062d1191f9e01ac25b829b05320874042800680d712dc92c911900d608a42fe865f0a9a1864241406b80d6446425b82290b76097c06a804880d712dc08785ba8067037c019806b0dca12dc062406b80661b9425b855d08fa0fdc2c7808f2e86158c90d810901d649ac117823700d604a2075c4b700661b942b1808f02125d0c042406b8ca608dc1178fb700d5037e25b80330dca023cba185630bee16d4288927301be01440848085085a49ac322822f0252072c03540df896e00cc37280c5ae86087490d959b016100ce25b8033299e087490d959b000d023e2de85bb0a22365a019c0eb011e00cc25b85952e9204542de80c50a22037a075c4b701d6040c2ca921b26ae04aa081c88f0dd212dc2b18fb5022103ae25b86e90216158a047c4b7011e040c08a85bd01d616ea047c4b724364d5cb944063896e486c37b80630c164d5c08e81e3022e5d2414c808e823b047402b812b8532021208ec29b053a196c2e84063896e486c82780390c5a3e2c08493d500a2078c1e98ead0266018a07fc73b010103c62918e2c81af134c2f5881481a30b6412b40b583ae0d6417940a58866087204cc55d0ade082a04ac76102da47ba048d36928d60b541db406f81fe155406c80ff09fe0ac42a888290a0a0262032c4b507de01943b080d680cb14e403b9276808f0fbc258853d1f0e3e24817856b08861b1c30e86150a8e503c20e8cbc805f003c88c855f2001009e0078e2f001e009c0d894a914ca) (ReplayFast.packedGroup 6 0xe435784610da21b2c2468208807300e402ec01d000200a406980ad091e4ff40c8976300a612f4307921b0976054c78281d480a700a424780d5043a03f44028334807b12f410e40218f121e2c01f80410615007601081910042014c01e805d003a00a4000800700de003c25e8ae701a6123c0568d9315623702037c03d05910076000801d15e500f60298001028e000401e80210322001c573403d8042064402980010d662b4c0a3875107461f3c48a8919047a225c014803d0a9643a401f885d02921e2c1fc406d84721a62031c39d02b900f68e99131007a00a202fc6b300dd014e02e80530a7e008400b81912346163c01f8e2f000e00045698a7f15e62b9c05583a102ea1e2c6cd405d804200ce019819080ab0a640c840538042064402981b10002015400380ef0fca369202ac00115a6014c0148219019e2174000816324ae2baa029c021007300940c8402180420eac0108f09031600e2010c17f007200840148053007e0154000805d15e602f41e2867b14ae2b9a02ec03902fe00840148053007e01548d7891910121f1c01486d10002251c6e48ae7008e129c60540558b4a000410e800f095a01548d786ad07464dec48c885d11ce5b7c0ec894705da051202ac00f0591014e010906f0051008601c96a70072529c0d785a502fe000410e800f052a014c42e905b0a7e00fc2c480550c6a076401083e5092601742bf868120263fc462a83cd0b1a42aa02ec3a31d75008601f817f004246bc48a907100ea0a5a02ac03f00020a5402a80210ea20e8c24f868101ed015602a973311c5015636880010926025c36c40538072529c10e800f000205fc02988e30c6224d4a538ae680a70a544489087235e4b3462540398d3605fc10c815f238e3ef445c84e0805b011430492bd27ee00b406582251fb100b695e8609038a098c020826d00a6010413692bd1f9e011430493f701ae00440168787010100b60208297053208a410b81d704b209ac13681c5005900de2728190805b14e40208265041609bc04c82af0ace00b4acf81cf06720eb409c8205006e3c4a016c5391ff60fc42928627025a1b2c05094cf02de06ec1d6844a802300e4166801100aa017c0168d29004a04840c8808103b21cb41b4885d06a6549a02ac05f03b200b402e8d29240a015472684ef06d20b2a02fc04100be0a64031841f0052064425380a880c7004402e803907ba5ca40df85c700c5017e0208296809b07f40f1402d80720b3407f801180ba34a401c80410b320ff4936974f27ee14e420f841300be022c008802d0b6e260c733402da43606ea008c01100820ff403d819106ce0764a4c802d038e07dc251806c805b01ec1b3873b0a72010408f40119fc214e439d82a509a601041fe878f2e760d64192885d03b2004403881910c6600b423384710b3601c4756804d1cc100b61ac81d910ba064431980710baa3ab404e8fab05c200b470f409d832201c413996e11d5a09a47d58f531f12045a008c0410f5e01f400884ec811749b4ba7853900be1cec0a582a50826107c2698039008216649fb83fd0b56017469483eb0632022c42e809d09da0cac7f681f502da0cbc02680a30362399473087671c89028e03d81211c120762026c0a3032204847d5804c814706c42db8982813b1cec130405fae9e104c20f8039008216649fb926d0b56017469483eb00be1cb40e080a3013a0ce40a7409d8a72134c2cd80a70139028e396975080bf14e4058805f00f607741b4405f87d60104051853921820fac02083fd0b3216ac1b2836100f6017c11f869c816314e49e28d710975029e03d8353029d028e27683fd00be3fb4279816e813b02740d886a2813b06e4030408b8e5a113202fc59d0aca159c2b4859f03660daa02ec04104da089c029c8790101013602e94f9022d01060298025053e0134029802500be010404585e70139022eba480d080a70c7c05380a300be014c04582ce80a7029c0518052814f029c4478004814f028c02f8111083602a2051c5e7008202762ec820a80bf017c10e809d094200a204ec02500be087424f819080bf02cc02096a5004a0644020811700be043c92e82c70131017e012805f0542064408b925d0ae215bc2b583ef0b3e121c03d91fb024e21742f0802d04ce10c202fc0250322045c07282a1005a47ec42e40418aba163c020848700be00940c8811700ba497486183ef021e042c01682a12e4a217202fc59100be4af402084870052128410e829f044e08a4219405f8082163c2ae80a3013a017c08d81111f6a00940c8811724ba017202fd74900bd028e02084870b1e157404e80a3004a064408b805d25b649742fa868b0216096c21940a380525d240888fb5017d0276020858f0aba093c24380250322045c02e92db24ba53e408382c080bb127c10e404180ba028c04e8041015200140918227053d027605480050de6048c18f408b8236105202ec1692e92001408c80a8809b089c002403f87d229ca01ec475043900ee258821c80670094066400b801600cc00740318c321854241402d832213dc0b04025853600140908060800b0094002802d007601aa016c02d053e0884053831e805b0b7c012c025007e01740d3808b03da51fc012800500ba00f4018806b0bee07bc123802d087500f602e8025011600f4024803f034e03d4026802880bb)) (q (ReplayFast.packedGroup 6 0x101c193800d032218cc78b402780c202c495e8609008a101c01390ec80c3075c03080c903b10096012819080c3018495e804503ae541c304952d200e0d9c2038027054a035c0da816d004a21740ec81911dce18cc0b340c9809e053a04ac09500c1031e02b81b4818b00f40c8400180020f0a061c0010d7902fe00081728047000401140bb8002102205cc001239d02de00091dc816b000453640b380022992058c08d00c102be355805880ff01e42db855d00e611fc291807e815b1cec02e408f8da2023a017c02f0321029e2ae856f041d028e30a845a809f0004086404d80020a22006c03d001900460268011009d027602b809c8143016c0238482813b01542db409980b611fa04bc0f324a1025607981b8811f03cc153408d81e606ea014c1270051011e0238028807300e4014408b897200a2041c11b00510206087802880fb0484014407b898600a203cc1af005101de14b802880eb038c014407381ca00a2038c0b9005101b605d8028804b0094014406b808201d202ec05d010101a602085a680cb01042d5405d80820ff2029c0410b3101461fd83d8809f10dc10e404d885e0872023c4b5043900e603b821c806f194410e40358c8e0872015c64d0439009e29c821c803b150410e401b80562b4a00cc28314fd00562c08ae6802719e4579400f80820a8a004c041009e09ba000c00100120b5a000c00f00120ec40008bd901d9003e013800115ce003c003c0070321003e013800115ce005c42e800f007e1e442c586d1001200040098629002a256c387852f018e29fc6ed8903073601a200ac00f007e00543828018802b002400d81b1002618a400b885d001e00fc00a801c8037005c007803f0036052435184b9010600a200dc85d0012000401a4013802e003c01f8013003500d63878a7f0c360614014401b90ba056438781490033401c09d91e11042243ca514013802e2174007803f0b161b4400480010e0a478c48688a50026256c29784df14fe0f340c280290972186c090806a8027005c42e80090b1a004c319863103b208741f7863d2955004e00b885d001e00fc004801d002600561f5801500ca087200ad1e312063ef43c8858b0012000429a8ddb0a12330c53f401383620232007c0170012163c5db821d0da21a9c00e8761242a010405e85ab0cf60acc1f580370d8607044ad801710ba18c4382849f17762ef40144009804e00240008ae680130074004869b002a001c29b819102da53442c6800f10ba561402e821c801f1634007818880131a6c00380090322529c014801d002a439c041400f82da0402004c01d0d3600540a4858510ba529c014800702da0004009800f0322006401c8041294e001c0b6853d0962533cab7862d29ee18a41e680090086011c0d082a7201a08cc05a833d0e0a1d2c8914019800e0644002804d043a14f4a67956f2b0a3e2cba1832727ae1564134400f82da1d8419f800f0a7a0fbca67956f012a48e42fd84d709b64a52009c01d0d360054a53800700260d64153401380a6005400e801b056a1a6ca53816d07d600d400c8761001e0ea40cb853d07de06b405b923901ce004c03987148033001c0c8804d043a3e2cba180e90032503c03c8fdc809b2174000863100a100d600e869b10ba529c0148007000247c40c88035007300e410e40358022001c29e83ef0962011c10d842e8037007434d801500a60524a53816d0b4604eca0093ff2e423d8401a807d0a7a0fbc0a8801b09b2151c1ef875d00da01042c7846703ae0132036c85d226600fa02ec6590c62059a029c69b000e01740c894a70052014c041405d8ae2158415594aa80a7003c10e869b294e00a400a801d0002439c42e803984aa2bca00ac69b003a00dc00a816d0002051400b876123e2003c42e94ff0292531c0a98743020900de0008ae7004f009c0af8027002a0b5a013c03900a6009c01f885d08c2000402e80370052034c1ed40378072014c0138025006d017601c8053004e00dc25e921b007e21740a482c9004201b201bc03f10ba11840c880370d96123423b8cfb1eae015610e84bf0051009e029803f003a009c01788ed005233ec0c8402780a600fc01c885d0002015410e802708ee064202ac0550052123c23080ef00021f940298dc1097a39440478a5717a50156029803f087a162400e800100aa5a9410c81790abe0f1ca6b81950d4a1e4427e405581b20862029c03910ba118400e80010b1e01540ec8053017a47c4037867b0d5e123431986dd11c62244a7092cd022a1f92029c0410b121184000805300ba44c4185942d02f20ec410e8789004a0f9401487e501de327c0f0405d80a601540ec803910ba11840008191006e18cc64b80d914fd014e02a81d90b1e00e442e846100a6064401b848d0c661b8464b88e301a6224401492cd27f20872029c0552262474c01480d3015a014a02ac04100ba0152037c58f00820b0c0c8405d8b1e00e400e86d10d5e017405e91f10cf604f44ad8343176e087202ec00122e62bca02cc74d07ca18c429a873f253a490445b878900b100e621e8589003a017401c86af091a01bc25f821d259a224c448888711c6559cb6f81d900e2434c01f807587d602ba038c01d00ba00e4246806f097e087400b86af259a224447196df03b2162421e8893110e559c00089c7015e19a401f406f802e) (q (ReplayFast.packedGroup 6 0x19c00d800b00122172005c027000a02d400680070006005403a85dd0052019c00e82bf0eaa02fc05585af016e22e4314885511221df495a872f0a0e002c25d40098af6377446291170045001e00280b500d222e400380370025001e013800f000e217400280b500d222fc47388c5222e22ec31f8067258a0afc00486a5015602ec9238641004a076409d87050079001e00280b500d222fc47388bd116e14c400080190042007c00d800700265d2c35280a8800f00140338010800b009c0008019001a163c0028079013a004c0158035005e00b2001c04700050006000818f05ad000600b800d0062022c0138017005e00140098001002a001c21e809b2926016400d88931136217487381930c7e445c25d8025015500c6013802f000a000ca4c885d002600b600a843d015d005e002802d0026017c00a4005804e0034002805700aa4a02002c0270b1e0fac05e80650f32014c04f86a50cf6005c42e82b30e0a00bc026806f0156239429b873b000a12ea016c03b000500ae019802a805302e40594027806600fa012c0910165008eb6180b2803f021c0594011812602ca005cf6f016500261c180b2800f0e4c0594003816600240014005816600bc1a8805c8007000c03980810052009c0628e66800700cc007807703b200fc00f807d000a016c00380a1013215c401180a50022002c00180c6804700c48118061014d0016019801f010601f4007807703b200fc0138461005e0094002802304a2028a011cd911a8a36fc02580230112036a002c033001e01dc0ec8025005e007c041807d007e167c02184830a22148c2908e2d000a00b47a840058902120c021859f008a00142fc80a6805b00940178dbf06f209b412c800b050e1c1a00fc029005a007a014c0330e9200fa00fc01f0052009c10f81f7010a010401c401f804e00b400c800f00da01c401a81f103ee007c027869e800b148c28885f70009009e006800f00ee0764024802f004a3d4c0198049001a003c03b803f004e094402240278092003401780268093063c02482d6800f00cc01f805b003a004404c855d07d6001a024c03300ae4a0401f404580620232021c5171ea900ce01980b2805b00b47334041805e399a01ec1ff097500d603980350ae2022ca52807e806b022c039826700fd00ae01f905b10b9003600480b2800f001c015803505b500260478041007e00f400983eb0162002442e806b05da006c06190ce8013010401f803d001218a40588021001a0112020c03d002602b4021917b012900f6058801710ba00243148021007a00cc01f403d817a003433d80488067541401e400d80ae00ec0284009801a0104058803307d6004c04b803f0b1e0acc05e80090e521ce433d84db0093012400a4041816200cc02081d900f6217425d835103ca08cc1ba4041806602c4020807b802e004a019c0b1006601ec0ec80c906820d3c25d8097018200fa064c3870f261f1c064407b80660e1c3c987c7016201ec064c0ad0f9901ee1f58097007e0bb403580c280670e1c019885c808321742bc885d070602c48ad886d116e01ec0098705012e0acc01f400f8082003c01f405180b6004201bd087006d001602880048147028c0024045808a001202cc059000902360468004815f02bc002408f811e0012062c16100090006000800481775b7c00240b783860012056c0bb000902a68a7800481375a8c002407580ea0012033c067000901860308004812f4ae40024095924a0012049d757000901ee3b5800480df580c002406993ca0012031d5f1000901763b88004809b4874002404994ae0012021d233000900f6a518004806f46f40024033a2fa0012017c49f000900b62518004804b18d400240218c620012007c00500d2024a006c4a70009001e1288721006a003a002c025000a02c40038ae7005a2bcc0108062800b00bc05a802d002600cc01f807b2556163490d800d000a00dca444005804a00f40028043012d00ce03d805d015a1cb4177885c805f1694019402d806600b40128017005e217403780c5019202dc026814f057a02a404d80f904620122037c02d005e006c00b885d005a00bc05b806f007e1d3c04a9149015502560168025005e001c955804d002a034c15e402d804a0254003802c812b0254012408582d602140d2804f8ae2013a042c16b0109032602b85bc8173119400940b78b5a02ca001c1d302825104a14832100050146368805081471b44051402180420642056c0ad03210236368845a801b00340c8405d80ba064203dc389032101a6368806880eb1b4405c40678da202da030c6d1204101469b8845a809f0fdc03a847e808b005400980d3072252ca01ec03d032201ec14c81d900ce025c024403d807a02ca021c5b30b6234a41b682310c0a0a3c027403d807e023401f8601080e01440219007006f1c142c38dd4805b3e6ca12815680171824022840700c2002c016803d032200dc01f408d8d020382030c0df0017002c7ec80b100ed013e3bf885c8017002c05940278102399a005c1d7004e076400592bd0692213400d400b805a009c3048045257a101c027803f038a075c0058191006f1a0413680e0801700dc16b81990016004c01f80b500360e34770915c809f009c95e858d01961a32013d2bd03ae01840ec885d009e009c046858d01964af42c68609008a) (ReplayFast.packedGroup 1 0x27001e00040068019000a02d4033857b000e000c00a802900ea0024aca885d1bba22fc473806300ee0762004c005016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35070 : (runProg 6 (evenMask 217) (s35070,get4 s35070 0) p35070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6293 := (m.poolC false [17, 18] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h38 h64 h76 h78 h87 h88 h93 h96 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u102 := (R u38 Z1943 38)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35070 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R (R Z4741 u12 12) u76 76) u96 96),Z989,Z989⟩,⟨Z1853,Z5490,Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z7272,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,Z3654,Z190,Z190⟩,⟨(R u23 Z1161 23),(R (R Z4928 u12 12) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2046,Z5862,Z2046,Z2046⟩,⟨(R u38 Z2748 38),Z7415,(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3868,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1353,(R (R Z5028 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u43 Z2218 43),(R (R Z6710 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z676,(R Z4142 u78 78),Z676,Z676⟩,⟨(R u29 Z1573 29),(R Z5159 u78 78),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7003 u30 30),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨Z35,Z3458,Z35,Z35⟩,⟨(R u88 Z1022 88),(R Z4766 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1877,Z5638,Z1877,Z1877⟩,⟨(R u113 Z2614 113),(R Z7315 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z3710,Z244,Z244⟩,⟨(R (R u88 (R Z1249 u87 87) 88) u96 96),(R (R Z4948 u12 12) u76 76),(R (R u88 (R Z1249 u87 87) 88) u96 96),(R (R u88 (R Z1249 u87 87) 88) u96 96)⟩,⟨(R u38 Z2062 38),(R Z6170 u16 16),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R Z2785 u102 102),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z3976 u12 12) u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1391,(R (R Z5051 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u107 Z2238 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2973,(R Z7776 u30 30),Z2973,Z2973⟩⟩,⟨⟨Z758,(R Z4215 u96 96),Z758,Z758⟩,⟨(R u23 Z1589 23),(R Z5183 u78 78),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4840,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u45 Z1904 45),(R Z5768 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2654,(R (R Z7353 u16 16) u30 30),Z2654,Z2654⟩⟩,⟨⟨(R Z296 u102 102),Z3762,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1306 u93 93),(R (R (R Z4981 u12 12) u76 76) u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2094,(R Z6288 u16 16),Z2094,Z2094⟩,⟨Z2827,(R Z7534 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z476,(R (R Z4075 u12 12) u76 76),Z476,Z476⟩,⟨Z1413,(R Z5071 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2276 107),Z6863,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2994,(R (R Z7807 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4570 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5242,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z139,Z3591,Z139,Z139⟩,⟨Z1126,(R (R (R Z4908 u12 12) u76 76) u78 78),Z1126,Z1126⟩,⟨Z1996,(R Z5784 u96 96),Z1996,Z1996⟩,⟨Z2679,(R Z7383 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z331,Z3823,Z331,Z331⟩,⟨Z1336,(R (R Z5000 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2177,(R (R Z6566 u64 64) u128 128),Z2177,Z2177⟩,⟨(R (R Z2865 u24 24) u64 64),Z7608,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4103 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5129 u78 78),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2317 109),(R Z6928 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3044 107)⟩,⟨⟨Z932,Z4684,Z932,Z932⟩,⟨(R Z1782 u102 102),Z5301,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2522,(R (R Z7214 u64 64) u128 128),Z2522,Z2522⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,(R (R Z4746 u12 12) u76 76),Z997,Z997⟩,⟨Z1861,Z5502,Z1861,Z1861⟩,⟨(R u113 Z2558 113),(R Z7293 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3674,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1165 23),(R (R Z4933 u12 12) u76 76),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u38 Z2050 38),(R Z5994 u30 30),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2756,(R (R Z7443 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z384,Z3876,Z384,Z384⟩,⟨Z1357,(R (R Z5039 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u43 Z2224 43),Z6734,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,(R Z7738 u30 30),Z2949,Z2949⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4154 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u23 Z1577 23),(R Z5163 u78 78),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z7009,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1028 88),Z4775,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1881,(R Z5667 u96 96),Z1881,Z1881⟩,⟨Z2628,(R Z7322 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z258,Z3716,Z258,Z258⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z4953 u12 12) u76 76),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2066,(R Z6199 u30 30),Z2066,Z2066⟩,⟨(R u23 Z2794 23),(R (R Z7478 u64 64) u128 128),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨Z406,(R (R (R Z4050 u12 12) u76 76) u78 78),Z406,Z406⟩,⟨Z1397,(R (R Z5055 u12 12) u76 76),Z1397,Z1397⟩,⟨Z2242,Z6801,Z2242,Z2242⟩,⟨Z2979,(R Z7782 u30 30),Z2979,Z2979⟩⟩,⟨⟨Z774,Z4234,Z774,Z774⟩,⟨Z1617,(R Z5189 u78 78),Z1617,Z1617⟩,⟨(R Z2457 u16 16),(R Z7086 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨Z88,Z3553,Z88,Z88⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4863 u96 96),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u38 Z1947 38),(R Z5772 u96 96),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2663,(R Z7358 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨Z1311,(R (R Z4986 u12 12) u76 76),Z1311,Z1311⟩,⟨(R Z2098 u102 102),Z6293,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2836 u87 87),Z7554,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4083 u12 12) u76 76) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1418,(R Z5082 u78 78),Z1418,Z1418⟩,⟨(R u45 Z2301 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2998,(R (R Z7822 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4596,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5257,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7175 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3614,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1132 88),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2020,Z5802,Z2020,Z2020⟩,⟨(R u113 Z2708 113),(R Z7388 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,Z3830,Z344,Z344⟩,⟨Z1341,(R (R (R Z5015 u12 12) u76 76) u96 96),Z1341,Z1341⟩,⟨Z2201,(R Z6582 u30 30),Z2201,Z2201⟩,⟨(R u88 Z2870 88),(R (R Z7626 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4108 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z5135 u78 78),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u109 Z2321 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u23 Z941 23),Z4700,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u43 Z1793 43),Z5311,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2526 49),Z7246,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z4750 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1866,Z5595,Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u23 Z1169 23) u24 24),(R (R Z4937 u12 12) u76 76),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨Z2054,(R Z6066 u30 30),Z2054,Z2054⟩,⟨Z2771,(R (R Z7452 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z388,Z3880,Z388,Z388⟩,⟨Z1371,(R (R Z5043 u12 12) u76 76),Z1371,Z1371⟩,⟨(R u107 Z2228 107),(R Z6766 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2959,Z7742,Z2959,Z2959⟩⟩,⟨⟨(R Z746 u16 16),(R Z4170 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1581 23),(R Z5175 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2361 109),Z7022,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1032 88),Z4809,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1885,Z5706,Z1885,Z1885⟩,⟨Z2645,(R Z7328 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z264,Z3738,Z264,Z264⟩,⟨(R u29 Z1267 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2080,(R Z6236 u16 16),Z2080,Z2080⟩,⟨(R u23 Z2806 23),(R Z7492 u30 30),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4058 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R Z5061 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2247 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2986,(R Z7788 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),Z4480,(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R Z5198 u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨Z2476,Z7118,Z2476,Z2476⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z4869,Z1105,Z1105⟩,⟨(R u38 Z1956 38),(R Z5776 u96 96),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2671,(R (R Z7366 u16 16) u30 30),Z2671,Z2671⟩⟩,⟨⟨Z309,Z3799,Z309,Z309⟩,⟨Z1321,(R (R Z4990 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6369,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2840,(R Z7579 u30 30),Z2840,Z2840⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4094 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1426,(R Z5098 u78 78),Z1426,Z1426⟩,⟨(R u45 Z2309 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3018 43),Z7834,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z906,Z4612,Z906,Z906⟩,⟨Z1745,(R Z5272 u96 96),Z1745,Z1745⟩,⟨(R u113 Z2512 113),(R Z7184 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3237⟩⟩,⟨⟨⟨Z174,Z3618,Z174,Z174⟩,⟨(R u88 Z1136 88),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2028,Z5842,Z2028,Z2028⟩,⟨(R u113 Z2718 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3854,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1345,(R (R (R Z5019 u12 12) u76 76) u96 96),Z1345,Z1345⟩,⟨Z2205,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2205,Z2205⟩,⟨(R u88 Z2879 88),Z7692,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4114 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5150 u78 78) u96 96),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 Z2326 109),Z6963,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z960,Z4712,Z960,Z960⟩,⟨(R u107 Z1818 107),(R Z5378 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z7252,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3452,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,(R (R Z4758 u78 78) u96 96),Z1017,Z1017⟩,⟨Z1873,(R Z5612 u96 96),Z1873,Z1873⟩,⟨(R u113 Z2604 113),(R Z7307 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1240 88),(R (R Z4943 u12 12) u76 76),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2058,Z6094,Z2058,Z2058⟩,⟨(R Z2781 u102 102),(R Z7456 u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z392,Z3884,Z392,Z392⟩,⟨Z1385,(R (R Z5047 u12 12) u76 76),Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z6779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2964,(R (R Z7765 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z750,Z4190,Z750,Z750⟩,⟨(R u29 Z1585 29),(R Z5179 u78 78),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1039,(R Z4828 u96 96),Z1039,Z1039⟩,⟨Z1889,(R Z5757 u96 96),Z1889,Z1889⟩,⟨Z2650,(R (R Z7344 u16 16) u30 30),Z2650,Z2650⟩⟩,⟨⟨Z276,Z3758,Z276,Z276⟩,⟨(R Z1301 u93 93),(R (R Z4963 u12 12) u76 76),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2084,(R (R Z6258 u16 16) u30 30),Z2084,Z2084⟩,⟨Z2816,(R Z7522 u30 30),Z2816,Z2816⟩⟩,⟨⟨Z455,(R (R Z4070 u12 12) u76 76),Z455,Z455⟩,⟨Z1409,(R Z5067 u78 78),Z1409,Z1409⟩,⟨(R u107 Z2270 107),(R Z6853 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2990,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),Z4512,(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5217,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2484 u128 128),(R Z7140 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1122 88),Z4894,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u38 Z1965 38),(R Z5780 u96 96),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2675,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u23 Z320 23),Z3817,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1328 u30 30),(R (R Z4996 u12 12) u76 76),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6506,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),(R Z7599 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4099 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1441,(R Z5118 u78 78),Z1441,Z1441⟩,⟨(R u109 Z2313 109),(R (R Z6923 u16 16) u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3035 107),(R (R Z7845 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z923,Z4656,Z923,Z923⟩,⟨(R Z1778 u102 102),(R Z5276 u96 96),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2516 113),(R Z7193 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z183,Z3633,Z183,Z183⟩,⟨Z1140,(R (R Z4922 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2038,Z5855,Z2038,Z2038⟩,⟨(R u113 Z2726 113),Z7405,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,Z3861,Z360,Z360⟩,⟨Z1349,(R (R Z5024 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u43 Z2213 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2893,(R Z7697 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4118 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R Z5154 u78 78) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2330 45),Z6982,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3094⟩,⟨⟨(R Z984 u87 87),(R (R Z4735 u12 12) u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1833,Z5451,Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R Z7259 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z4742 u12 12) u76 76),Z991,Z991⟩,⟨Z1856,Z5491,Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3656,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1162 23),(R (R Z4930 u12 12) u76 76),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2047,Z5864,Z2047,Z2047⟩,⟨Z2749,Z7434,Z2749,Z2749⟩⟩,⟨⟨Z380,Z3873,Z380,Z380⟩,⟨Z1354,(R (R Z5036 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u43 Z2221 43),(R Z6715 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2942,(R (R Z7732 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4144 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R Z5160 u78 78),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u45 Z2335 45),(R Z7005 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3102⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1024,(R Z4767 u78 78),Z1024,Z1024⟩,⟨Z1878,Z5646,Z1878,Z1878⟩,⟨(R u113 Z2616 113),(R Z7316 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3712,Z247,Z247⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (R Z4949 u12 12) u76 76),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨(R u38 Z2063 38),Z6178,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨(R Z2786 u102 102),Z7464,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u88 Z398 88),(R Z3979 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1392,(R (R Z5052 u12 12) u76 76),Z1392,Z1392⟩,⟨(R u107 Z2239 107),Z6795,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2975,(R Z7777 u30 30),Z2975,Z2975⟩⟩,⟨⟨Z764,Z4220,Z764,Z764⟩,⟨(R u23 Z1590 23),(R Z5185 u78 78),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7059 u16 16) u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4842,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 Z1930 109),(R Z5769 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,(R Z7354 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3763,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1307,(R (R Z4982 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2095,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2095,Z2095⟩,⟨Z2830,(R Z7536 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z477,(R (R Z4076 u12 12) u76 76),Z477,Z477⟩,⟨Z1414,(R (R Z5078 u78 78) u96 96),Z1414,Z1414⟩,⟨(R Z2294 u76 76),(R (R Z6868 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2995,(R (R Z7811 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4579 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5248 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3209⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z1127,(R (R (R Z4909 u12 12) u76 76) u78 78),Z1127,Z1127⟩,⟨Z2006,(R Z5786 u96 96),Z2006,Z2006⟩,⟨Z2680,(R Z7384 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z333,Z3826,Z333,Z333⟩,⟨Z1337,(R (R Z5001 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2178,(R (R Z6568 u64 64) u128 128),Z2178,Z2178⟩,⟨(R (R Z2866 u24 24) u64 64),Z7612,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4104 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1461 u96 96),(R Z5131 u78 78),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u109 Z2318 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z933,Z4688,Z933,Z933⟩,⟨Z1784,Z5302,Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R (R Z4747 u12 12) u76 76),Z998,Z998⟩,⟨Z1862,Z5505,Z1862,Z1862⟩,⟨Z2574,(R Z7294 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z200 1),Z3675,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1166 23),(R (R Z4934 u12 12) u76 76),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u38 Z2051 38),Z6034,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2762,(R Z7444 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u88 Z385 88),Z3877,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1359,(R (R Z5040 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u43 Z2225 43),(R Z6739 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2950,(R Z7739 u30 30),Z2950,Z2950⟩⟩,⟨⟨(R Z696 u30 30),(R Z4156 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1578,(R Z5172 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2339 45),Z7012,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1029,Z4780,Z1029,Z1029⟩,⟨Z1882,(R Z5669 u96 96),Z1882,Z1882⟩,⟨Z2633,(R (R Z7323 u16 16) u30 30),Z2633,Z2633⟩⟩,⟨⟨Z261,Z3719,Z261,Z261⟩,⟨Z1254,(R (R Z4954 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2067,Z6206,Z2067,Z2067⟩,⟨Z2795,(R (R Z7482 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1398,(R (R Z5056 u12 12) u76 76),Z1398,Z1398⟩,⟨(R u43 Z2243 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2983,(R Z7783 u30 30),Z2983,Z2983⟩⟩,⟨⟨Z775,Z4318,Z775,Z775⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z5190 u78 78),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R Z4864 u96 96),Z1095,Z1095⟩,⟨(R u38 Z1950 38),(R Z5773 u96 96),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2665,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u23 Z303 23),Z3774,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1315,(R (R Z4987 u12 12) u76 76),Z1315,Z1315⟩,⟨(R Z2099 u102 102),(R Z6314 u30 30),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2837 u87 87),(R (R Z7560 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z495,(R (R (R Z4084 u12 12) u76 76) u96 96),Z495,Z495⟩,⟨Z1420,(R Z5084 u78 78),Z1420,Z1420⟩,⟨(R u45 Z2306 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,(R (R Z7826 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4600,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5268 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7177 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z164,Z3615,Z164,Z164⟩,⟨(R u88 Z1133 88),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2021,Z5803,Z2021,Z2021⟩,⟨(R u113 Z2712 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3831,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1342,(R (R (R Z5016 u12 12) u76 76) u96 96),Z1342,Z1342⟩,⟨Z2202,(R Z6594 u30 30),Z2202,Z2202⟩,⟨Z2872,(R (R Z7629 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4110 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1477 29),(R Z5136 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6950 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z944,Z4702,Z944,Z944⟩,⟨(R u43 Z1802 43),(R Z5373 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2527 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R Z4751 u78 78),Z1005,Z1005⟩,⟨Z1867,(R Z5608 u96 96),Z1867,Z1867⟩,⟨(R u49 Z2588 49),(R Z7301 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3682,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z4939 u12 12) u76 76),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2055,(R Z6068 u30 30),Z2055,Z2055⟩,⟨Z2773,(R Z7453 u30 30),Z2773,Z2773⟩⟩,⟨⟨(R u88 Z389 88),Z3881,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1381,(R (R Z5044 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u107 Z2229 107),(R (R Z6770 u16 16) u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2960,(R (R Z7747 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R Z747 u16 16),(R Z4176 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,(R Z5176 u78 78),Z1582,Z1582⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7026 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1033 88),Z4810,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1886,(R Z5754 u96 96),Z1886,Z1886⟩,⟨Z2646,(R Z7330 u16 16),Z2646,Z2646⟩⟩,⟨⟨(R u38 Z265 38),Z3739,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1278,(R (R Z4960 u12 12) u76 76),Z1278,Z1278⟩,⟨Z2081,(R Z6250 u16 16),Z2081,Z2081⟩,⟨(R u23 Z2807 23),Z7493,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4060 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z5063 u78 78) u96 96),Z1404,Z1404⟩,⟨(R u43 Z2248 43),(R Z6849 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2987,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4492,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5206,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2479,(R Z7119 u30 30),Z2479,Z2479⟩,Z3191⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z4872,Z1114,Z1114⟩,⟨(R u38 Z1959 38),(R Z5777 u96 96),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2672,(R (R Z7367 u16 16) u30 30),Z2672,Z2672⟩⟩,⟨⟨(R u23 Z310 23),Z3800,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1322,(R (R (R Z4992 u12 12) u76 76) u96 96),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,(R (R Z7596 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4096 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1428,(R Z5101 u78 78),Z1428,Z1428⟩,⟨(R u45 Z2310 45),(R Z6918 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3028 107),(R (R Z7836 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z907,Z4616,Z907,Z907⟩,⟨Z1755,(R Z5273 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3248⟩⟩,⟨⟨⟨Z177,Z3619,Z177,Z177⟩,⟨(R u88 Z1137 88),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2032,Z5843,Z2032,Z2032⟩,⟨(R u113 Z2719 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z353,Z3858,Z353,Z353⟩,⟨Z1346,(R (R (R Z5020 u12 12) u76 76) u96 96),Z1346,Z1346⟩,⟨Z2206,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2206,Z2206⟩,⟨(R u88 Z2882 88),Z7694,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z618,(R (R Z4115 u12 12) u76 76),Z618,Z618⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5151 u78 78) u96 96),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2327 109),Z6964,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3080⟩,⟨⟨Z972,Z4724,Z972,Z972⟩,⟨(R u107 Z1819 107),(R Z5379 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),Z7255,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R Z4759 u78 78),Z1018,Z1018⟩,⟨Z1874,(R Z5613 u96 96),Z1874,Z1874⟩,⟨(R u113 Z2605 113),(R Z7310 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3688,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1243 88),(R (R Z4945 u12 12) u76 76),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2059,(R (R Z6098 u64 64) u128 128),Z2059,Z2059⟩,⟨Z2782,(R Z7457 u30 30),Z2782,Z2782⟩⟩,⟨⟨(R u88 Z393 88),Z3885,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1387,(R (R Z5048 u12 12) u76 76),Z1387,Z1387⟩,⟨(R u107 Z2234 107),Z6783,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2965,(R (R Z7768 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z752,Z4194,Z752,Z752⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z5180 u78 78),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7037 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z4829,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1890,(R Z5758 u96 96),Z1890,Z1890⟩,⟨Z2651,(R Z7347 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z285,Z3759,Z285,Z285⟩,⟨(R Z1302 u93 93),(R (R Z4964 u12 12) u76 76),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2085,(R Z6270 u16 16),Z2085,Z2085⟩,⟨Z2818,Z7526,Z2818,Z2818⟩⟩,⟨⟨Z459,(R (R Z4072 u12 12) u76 76),Z459,Z459⟩,⟨Z1410,(R Z5068 u78 78),Z1410,Z1410⟩,⟨(R u107 Z2271 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2991,Z7798,Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z4554 u96 96),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5218,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2485 u128 128),(R Z7142 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1123 88),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u38 Z1966 38),(R Z5781 u96 96),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2676,(R Z7377 u16 16),Z2676,Z2676⟩⟩,⟨⟨Z322,Z3818,Z322,Z322⟩,⟨(R Z1330 u30 30),(R (R Z4997 u12 12) u76 76),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2155,Z6518,Z2155,Z2155⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7601 u30 30),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4100 u12 12) u76 76),Z512,Z512⟩,⟨Z1443,(R Z5120 u78 78),Z1443,Z1443⟩,⟨(R u109 Z2314 109),(R Z6925 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),(R (R Z7847 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z926,Z4674,Z926,Z926⟩,⟨(R Z1779 u102 102),Z5281,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2517 113),Z7200,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z186,Z3637,Z186,Z186⟩,⟨Z1146,(R (R Z4924 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2041,Z5856,Z2041,Z2041⟩,⟨Z2734,Z7406,Z2734,Z2734⟩⟩,⟨⟨Z366,Z3863,Z366,Z366⟩,⟨Z1350,(R (R Z5025 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u43 Z2214 43),(R (R Z6669 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),(R Z7702 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4119 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R Z5155 u78 78) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z6991 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3098⟩,⟨⟨(R Z985 u87 87),(R (R Z4736 u12 12) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1837,Z5476,Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z7263 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z4744 u12 12) u76 76),Z992,Z992⟩,⟨Z1858,Z5494,Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3671,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1163 23),(R (R Z4931 u12 12) u76 76),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2048,Z5868,Z2048,Z2048⟩,⟨(R u38 Z2750 38),(R Z7435 u30 30),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z381,Z3874,Z381,Z381⟩,⟨Z1355,(R (R Z5037 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u43 Z2222 43),Z6725,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R Z7733 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4150 u78 78) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1575 29),(R Z5161 u78 78),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2336 45),(R Z7006 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1026 88),Z4771,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1879,(R Z5663 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z255,Z3713,Z255,Z255⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u96 96),(R (R Z4950 u12 12) u76 76),(R (R u88 (R Z1251 u87 87) 88) u96 96),(R (R u88 (R Z1251 u87 87) 88) u96 96)⟩,⟨(R u38 Z2064 38),Z6190,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨Z2787,(R (R Z7467 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u88 Z399 88),(R Z3980 u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1394,(R (R Z5053 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u107 Z2240 107),Z6796,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2976,(R Z7778 u30 30),Z2976,Z2976⟩⟩,⟨⟨Z772,Z4226,Z772,Z772⟩,⟨Z1591,(R Z5187 u78 78),Z1591,Z1591⟩,⟨Z2435,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2435,Z2435⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1091 u87 87),(R Z4859 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),(R Z5770 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2661,(R Z7356 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3764,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1309,(R (R Z4984 u12 12) u76 76),Z1309,Z1309⟩,⟨(R Z2096 u102 102),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2834,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z478,(R (R (R Z4081 u12 12) u76 76) u96 96),Z478,Z478⟩,⟨Z1415,(R Z5079 u78 78),Z1415,Z1415⟩,⟨(R u45 Z2299 45),Z6869,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2996,Z7818,Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4582 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5252,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨Z151,Z3596,Z151,Z151⟩,⟨Z1128,(R (R (R (R Z4911 u12 12) u76 76) u78 78) u96 96),Z1128,Z1128⟩,⟨Z2017,(R Z5788 u96 96),Z2017,Z2017⟩,⟨(R u49 Z2682 49),(R Z7386 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z335,Z3828,Z335,Z335⟩,⟨Z1338,(R (R (R Z5012 u12 12) u76 76) u96 96),Z1338,Z1338⟩,⟨Z2180,(R Z6574 u30 30),Z2180,Z2180⟩,⟨Z2867,Z7619,Z2867,Z2867⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4105 u12 12) u76 76),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5132 u78 78),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2319 109),(R Z6937 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3052⟩,⟨⟨Z934,Z4692,Z934,Z934⟩,⟨(R u43 Z1789 43),Z5303,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z7238,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R (R Z4748 u12 12) u76 76),Z999,Z999⟩,⟨Z1863,Z5507,Z1863,Z1863⟩,⟨Z2575,(R Z7296 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z3677,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1167 23),(R (R Z4935 u12 12) u76 76),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u38 Z2052 38),Z6058,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2764,Z7448,Z2764,Z2764⟩⟩,⟨⟨Z386,Z3878,Z386,Z386⟩,⟨Z1360,(R (R Z5041 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z6750,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2957,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4166 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1579,(R Z5173 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2356 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,(R Z4789 u96 96),Z1030,Z1030⟩,⟨Z1883,Z5696,Z1883,Z1883⟩,⟨Z2636,(R Z7325 u16 16),Z2636,Z2636⟩⟩,⟨⟨(R u38 Z262 38),Z3733,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u29 Z1255 29),(R (R (R Z4956 u12 12) u76 76) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,Z6218,Z2068,Z2068⟩,⟨(R u23 Z2796 23),(R (R Z7485 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4054 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R Z5057 u78 78),Z1399,Z1399⟩,⟨(R u43 Z2244 43),Z6834,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2984,(R Z7784 u30 30),Z2984,Z2984⟩⟩,⟨⟨Z776,Z4320,Z776,Z776⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R Z5191 u78 78),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7098 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R Z4865 u96 96),Z1101,Z1101⟩,⟨(R u38 Z1953 38),(R Z5774 u96 96),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨Z2668,(R (R Z7362 u16 16) u30 30),Z2668,Z2668⟩⟩,⟨⟨(R u23 Z306 23),Z3793,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1316,(R (R Z4988 u12 12) u76 76),Z1316,Z1316⟩,⟨(R Z2101 u102 102),(R Z6316 u30 30),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2838 u87 87),(R (R Z7563 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z505,(R (R Z4086 u12 12) u76 76),Z505,Z505⟩,⟨Z1422,(R Z5090 u78 78),Z1422,Z1422⟩,⟨(R u45 Z2307 45),(R Z6892 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3005 43),(R (R Z7829 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z883,Z4604,Z883,Z883⟩,⟨Z1731,(R Z5270 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R Z7178 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3616,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1134 88),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2022,Z5838,Z2022,Z2022⟩,⟨(R u113 Z2713 113),(R Z7393 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3832,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1343,(R (R (R Z5017 u12 12) u76 76) u96 96),Z1343,Z1343⟩,⟨Z2203,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2203,Z2203⟩,⟨(R u88 Z2873 88),(R (R Z7631 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4112 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z5137 u78 78),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 Z2323 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u23 Z953 23),Z4704,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u43 Z1804 43),(R Z5375 u96 96),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2528 49),(R Z7248 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R Z4752 u78 78),Z1009,Z1009⟩,⟨Z1869,(R Z5610 u96 96),Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R Z7302 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3683,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z4940 u12 12) u76 76),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2056,Z6074,Z2056,Z2056⟩,⟨Z2775,(R Z7454 u30 30),Z2775,Z2775⟩⟩,⟨⟨Z390,Z3882,Z390,Z390⟩,⟨Z1382,(R (R Z5045 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u107 Z2230 107),(R Z6775 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2961,(R (R Z7753 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R Z748 u16 16),(R Z4184 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z5177 u78 78),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1034 88),Z4812,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1887,(R Z5755 u96 96),Z1887,Z1887⟩,⟨Z2647,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u38 Z267 38),Z3741,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1283,(R (R Z4961 u12 12) u76 76),Z1283,Z1283⟩,⟨Z2082,(R Z6252 u16 16),Z2082,Z2082⟩,⟨Z2808,(R (R Z7500 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4062 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R Z5064 u78 78),Z1407,Z1407⟩,⟨(R u43 Z2250 43),(R Z6850 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2988,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z4506,(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5213,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R Z2482 u128 128),(R Z7128 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z4884,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u38 Z1962 38),(R Z5778 u96 96),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2673,(R (R Z7368 u16 16) u30 30),Z2673,Z2673⟩⟩,⟨⟨(R u23 Z314 23),Z3811,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1323,(R (R Z4993 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6493,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,(R Z7597 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4097 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1431,(R Z5115 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2311 45),(R Z6919 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3031 107),(R (R Z7839 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z908,Z4620,Z908,Z908⟩,⟨Z1771,(R Z5274 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z7191,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3252⟩⟩,⟨⟨⟨Z179,Z3620,Z179,Z179⟩,⟨Z1138,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1138,Z1138⟩,⟨Z2034,Z5851,Z2034,Z2034⟩,⟨(R u113 Z2720 113),Z7401,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,Z3859,Z354,Z354⟩,⟨Z1347,(R (R Z5022 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u43 Z2210 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u88 Z2885 88),Z7695,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4116 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u29 Z1492 29),(R (R Z5152 u78 78) u96 96),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2328 109),Z6965,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3087⟩,⟨⟨Z982,(R (R (R Z4733 u12 12) u76 76) u78 78),Z982,Z982⟩,⟨(R u107 Z1827 107),(R Z5380 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3455,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1020 88),(R Z4761 u78 78),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1875,(R Z5614 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2612 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3707,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1246 88),(R (R Z4946 u12 12) u76 76),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u38 Z2060 38),(R Z6134 u30 30),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R Z2783 u102 102),(R Z7458 u30 30),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z394,Z3886,Z394,Z394⟩,⟨Z1388,(R (R Z5049 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R Z6784 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2968,(R Z7773 u30 30),Z2968,Z2968⟩⟩,⟨⟨Z753,(R Z4213 u96 96),Z753,Z753⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z5181 u78 78),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7043,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),Z4831,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z5759 u96 96),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2652,(R Z7349 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R Z294 u78 78),Z3760,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1304,(R (R Z4965 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2092,(R Z6272 u16 16),Z2092,Z2092⟩,⟨Z2819,(R (R Z7530 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z465,(R (R Z4073 u12 12) u76 76),Z465,Z465⟩,⟨Z1411,(R Z5069 u78 78),Z1411,Z1411⟩,⟨(R u107 Z2273 107),Z6856,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2992,(R (R Z7802 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4562 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5219,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2486 u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3581,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u38 Z1967 38),(R Z5782 u96 96),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2677,(R Z7379 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z328,Z3820,Z328,Z328⟩,⟨Z1334,(R (R Z4998 u12 12) u76 76),Z1334,Z1334⟩,⟨Z2175,(R Z6534 u30 30),Z2175,Z2175⟩,⟨(R Z2863 u24 24),(R Z7602 u30 30),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4101 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1448,(R Z5124 u78 78),Z1448,Z1448⟩,⟨(R u109 Z2315 109),(R Z6926 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),(R (R Z7848 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z930,Z4676,Z930,Z930⟩,⟨(R Z1780 u102 102),Z5295,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2518 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3652,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1159 23),(R (R Z4925 u12 12) u76 76),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2043,Z5858,Z2043,Z2043⟩,⟨Z2736,(R (R Z7410 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R Z376 u24 24),Z3864,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1351,(R (R Z5026 u12 12) u76 76),Z1351,Z1351⟩,⟨(R u43 Z2216 43),Z6694,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4120 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R Z5156 u78 78) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2332 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z986,(R (R Z4738 u12 12) u76 76),Z986,Z986⟩,⟨Z1849,Z5478,Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R (R Z4745 u12 12) u76 76),Z993,Z993⟩,⟨Z1859,Z5500,Z1859,Z1859⟩,⟨(R u113 Z2557 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3672,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1164 23),(R (R Z4932 u12 12) u76 76),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2049,Z5990,Z2049,Z2049⟩,⟨(R u38 Z2754 38),Z7442,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u88 Z382 88),Z3875,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1356,(R (R Z5038 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u43 Z2223 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2947,(R Z7736 u30 30),Z2947,Z2947⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4152 u78 78) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u29 Z1576 29),(R Z5162 u78 78),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1027 88),(R Z4774 u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1880,(R Z5665 u96 96),Z1880,Z1880⟩,⟨Z2626,(R Z7321 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u38 Z256 38),Z3715,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R u88 (R Z1252 u87 87) 88) u96 96),(R (R Z4951 u12 12) u76 76),(R (R u88 (R Z1252 u87 87) 88) u96 96),(R (R u88 (R Z1252 u87 87) 88) u96 96)⟩,⟨(R u38 Z2065 38),(R Z6198 u30 30),(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨(R u23 Z2791 23),Z7474,(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨Z401,Z4032,Z401,Z401⟩,⟨Z1395,(R (R Z5054 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u107 Z2241 107),(R Z6797 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2978,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z773,Z4232,Z773,Z773⟩,⟨(R u23 Z1592 23),(R Z5188 u78 78),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2456 u64 64),(R Z7073 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨Z87,Z3540,Z87,Z87⟩,⟨(R Z1093 u93 93),(R Z4861 u96 96),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1939 u102 102),(R Z5771 u96 96),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2662,(R Z7357 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3765,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1310,(R (R Z4985 u12 12) u76 76),Z1310,Z1310⟩,⟨(R Z2097 u102 102),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2835 u87 87),Z7552,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4082 u12 12) u76 76) u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1417,(R Z5081 u78 78),Z1417,Z1417⟩,⟨(R u45 Z2300 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2997,Z7819,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4586 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5253,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7173 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3211⟩⟩,⟨⟨⟨Z160,Z3613,Z160,Z160⟩,⟨Z1130,(R (R (R Z4912 u12 12) u76 76) u78 78),Z1130,Z1130⟩,⟨Z2018,Z5798,Z2018,Z2018⟩,⟨(R u49 Z2688 49),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,Z3829,Z341,Z341⟩,⟨Z1340,(R (R (R Z5014 u12 12) u76 76) u96 96),Z1340,Z1340⟩,⟨Z2199,(R Z6581 u30 30),Z2199,Z2199⟩,⟨Z2869,Z7620,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4107 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5133 u78 78),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 Z2320 109),Z6938,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3067⟩,⟨⟨Z936,Z4696,Z936,Z936⟩,⟨(R u43 Z1792 43),Z5306,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),(R Z7239 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R (R Z4749 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1864,(R Z5588 u96 96),Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R Z7297 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3679,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1168 23),(R (R Z4936 u12 12) u76 76),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u38 Z2053 38),Z6062,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨Z2769,Z7451,Z2769,Z2769⟩⟩,⟨⟨(R u88 Z387 88),Z3879,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1362,(R (R Z5042 u12 12) u76 76),Z1362,Z1362⟩,⟨(R u107 Z2227 107),(R Z6755 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2958,Z7741,Z2958,Z2958⟩⟩,⟨⟨Z724,(R Z4168 u78 78),Z724,Z724⟩,⟨(R u23 Z1580 23),(R Z5174 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2358 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,Z4801,Z1031,Z1031⟩,⟨Z1884,Z5701,Z1884,Z1884⟩,⟨Z2642,(R Z7327 u16 16),Z2642,Z2642⟩⟩,⟨⟨(R u38 Z263 38),Z3735,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u29 Z1266 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2069,(R (R Z6230 u64 64) u128 128),Z2069,Z2069⟩,⟨(R u23 Z2797 23),(R (R Z7488 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4056 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R Z5060 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2245 43),Z6843,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2985,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z812,Z4478,Z812,Z812⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5192 u78 78),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7106 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,(R Z4866 u96 96),Z1102,Z1102⟩,⟨(R u38 Z1955 38),(R Z5775 u96 96),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2669,(R (R Z7365 u16 16) u30 30),Z2669,Z2669⟩⟩,⟨⟨(R u23 Z308 23),Z3794,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1317,(R (R Z4989 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6366 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2839 u87 87),Z7578,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4088 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1424,(R Z5095 u78 78),Z1424,Z1424⟩,⟨(R u45 Z2308 45),(R Z6908 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3009 43),Z7833,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z904,Z4608,Z904,Z904⟩,⟨(R u38 Z1742 38),(R Z5271 u96 96),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2511 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z173,Z3617,Z173,Z173⟩,⟨(R u88 Z1135 88),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2025,Z5839,Z2025,Z2025⟩,⟨(R u113 Z2714 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3847,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1344,(R (R (R Z5018 u12 12) u76 76) u96 96),Z1344,Z1344⟩,⟨Z2204,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2204,Z2204⟩,⟨(R u88 Z2876 88),(R Z7688 u30 30),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4113 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z5148 u78 78) u96 96),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u109 Z2325 109),(R Z6962 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u23 Z954 23),Z4708,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u107 Z1815 107),(R Z5377 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z7250,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1016 88),(R Z4753 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1870,(R Z5611 u96 96),Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1239 88),(R (R (R Z4942 u12 12) u76 76) u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2057,Z6085,Z2057,Z2057⟩,⟨Z2778,(R Z7455 u30 30),Z2778,Z2778⟩⟩,⟨⟨(R u88 Z391 88),Z3883,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1383,(R (R Z5046 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u107 Z2232 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2962,(R (R Z7762 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z749 u16 16),(R Z4188 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 Z1584 29),(R Z5178 u78 78),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,Z4826,Z1035,Z1035⟩,⟨Z1888,(R Z5756 u96 96),Z1888,Z1888⟩,⟨Z2648,(R Z7343 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z268,Z3756,Z268,Z268⟩,⟨Z1284,(R (R Z4962 u12 12) u76 76),Z1284,Z1284⟩,⟨Z2083,(R Z6254 u16 16),Z2083,Z2083⟩,⟨Z2815,Z7517,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4064 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,(R Z5066 u78 78),Z1408,Z1408⟩,⟨(R u107 Z2269 107),(R Z6851 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4508,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5215,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨Z2483,(R Z7137 u30 30),Z2483,Z2483⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z4885,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u38 Z1964 38),(R Z5779 u96 96),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2674,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u23 Z317 23),Z3813,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1327,(R (R Z4995 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6498 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R Z7598 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4098 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1437 u12 12),(R (R Z5117 u78 78) u96 96),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2312 45),(R Z6922 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3033 107),(R (R Z7841 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z920,Z4650,Z920,Z920⟩,⟨Z1772,(R Z5275 u96 96),Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z7192,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3255⟩⟩,⟨⟨⟨Z180,Z3632,Z180,Z180⟩,⟨Z1139,(R (R Z4921 u12 12) u76 76),Z1139,Z1139⟩,⟨Z2035,Z5853,Z2035,Z2035⟩,⟨(R u113 Z2725 113),(R Z7402 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z357,Z3860,Z357,Z357⟩,⟨Z1348,(R (R Z5023 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u43 Z2212 43),Z6638,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2887 u128 128),(R (R Z7696 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4117 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1563,(R (R Z5153 u78 78) u96 96),Z1563,Z1563⟩,⟨Z2329,(R (R Z6970 u64 64) u128 128),Z2329,Z2329⟩,Z3093⟩,⟨⟨(R Z983 u87 87),(R (R Z4734 u12 12) u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1828 107),(R Z5381 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R Z7257 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3456,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1021 88),(R Z4764 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1876,(R Z5615 u96 96),Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R Z7314 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R Z4947 u12 12) u76 76),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨(R u38 Z2061 38),Z6137,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨(R Z2784 u102 102),(R Z7459 u30 30),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z3974 u12 12) u76 76),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1389,(R (R Z5050 u12 12) u76 76),Z1389,Z1389⟩,⟨(R u107 Z2236 107),Z6788,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2972,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨Z756,(R Z4214 u96 96),Z756,Z756⟩,⟨(R u29 Z1588 29),(R Z5182 u78 78),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7044 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z4839 u96 96),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u45 (R u38 Z1899 38) 45),(R Z5760 u96 96),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨Z2653,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3761,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1305 u93 93),(R (R Z4979 u12 12) u76 76),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2093,(R Z6281 u16 16),Z2093,Z2093⟩,⟨Z2821,(R Z7531 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z466,(R (R Z4074 u12 12) u76 76),Z466,Z466⟩,⟨Z1412,(R Z5070 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2274 107),Z6858,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2993,Z7805,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4566 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5221,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),Z7158,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1125 88),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u38 Z1969 38),(R Z5783 u96 96),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2678,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z330,Z3821,Z330,Z330⟩,⟨Z1335,(R (R Z4999 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2176,Z6542,Z2176,Z2176⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4102 u12 12) u76 76),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1454,(R (R Z5128 u78 78) u96 96),Z1454,Z1454⟩,⟨(R u109 Z2316 109),(R Z6927 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),(R (R Z7850 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z931,Z4680,Z931,Z931⟩,⟨Z1781,Z5299,Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z7210,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3653,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1160 23),(R (R (R Z4927 u12 12) u76 76) u96 96),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2044,Z5859,Z2044,Z2044⟩,⟨(R u38 Z2737 38),(R Z7414 u30 30),(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3866,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1352,(R (R Z5027 u12 12) u76 76),Z1352,Z1352⟩,⟨(R u43 Z2217 43),(R (R Z6698 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2934 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4124 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1572,(R Z5158 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2333 45),(R Z7002 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z988 u87 87),(R (R Z4739 u12 12) u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1850,Z5489,Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35070 ok35070)
